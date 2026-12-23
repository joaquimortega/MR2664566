/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Partition
public import TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints
public import TauCeti.Analysis.Complex.Conformal.LengthArea
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Short crosscuts at points of the circle

The length-area tools of the continuity of the welding at the cut points (Theorem 2.3 of the
paper). For a point `ζ` of the unit circle:

* the half rings `halfRing ζ r ρ`, the points of the closed disc at distance between `r` and `ρ`
  from `ζ`, are compact and connected;
* the image of the crosscut of radius `ρ` has diameter at most its length (`dist_le_crosscut`);
* for finitely many points and a function of finite Dirichlet integral near the circle, there are
  arbitrarily small radii at which the total length of the images of the crosscuts is small
  (`exists_radius`).

The description of the crosscuts as arcs of angles and the chord bound are from Tau Ceti.

See `blueprint/M04_Vertices.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The part of the closed unit disc at distance between `r` and `ρ` from `ζ`. -/
def halfRing (ζ : ℂ) (r ρ : ℝ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ r ≤ ‖z - ζ‖ ∧ ‖z - ζ‖ ≤ ρ}

/-- The half rings are compact. -/
lemma isCompact_halfRing (ζ : ℂ) (r ρ : ℝ) : IsCompact (halfRing ζ r ρ) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun z hz ↦ mem_closedBall_zero_iff.2 hz.1
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))

/-- A half ring of radii `s` to `s` is the arc of the circle of radius `s` in the closed disc. -/
private lemma mem_halfRing_self_iff {ζ z : ℂ} {s : ℝ} :
    z ∈ halfRing ζ s s ↔ z ∈ closedBall (0 : ℂ) 1 ∩ sphere ζ s := by
  simp only [halfRing, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff, mem_sphere_iff_norm]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The arc of the circle of radius `ρ < 2`, centred at a point `ζ` of the unit circle, which is in
the closed disc. -/
private lemma halfRing_self_eq_image {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 2) :
    halfRing ζ ρ ρ = circleMap ζ ρ '' Icc ((0 - ζ).arg - Real.arccos (ρ / 2))
      ((0 - ζ).arg + Real.arccos (ρ / 2)) := by
  have h := TauCeti.closedBall_inter_sphere_eq_circleMap_image_Icc (c := 0) (ζ := ζ) (r := 1)
    (by rwa [dist_zero_right]) hρ0 (by linarith)
  rw [mul_one] at h
  rw [← h]
  ext z
  exact mem_halfRing_self_iff

/-- The open arc is in the open disc. -/
private lemma circleMap_mem_ball_of_mem_arc {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 2) {t : ℝ} (ht : t ∈ Ioo ((0 - ζ).arg - Real.arccos (ρ / 2))
      ((0 - ζ).arg + Real.arccos (ρ / 2))) : circleMap ζ ρ t ∈ ball (0 : ℂ) 1 := by
  have h := TauCeti.ball_inter_sphere_eq_circleMap_image_Ioo (c := 0) (ζ := ζ) (r := 1)
    (by rwa [dist_zero_right]) hρ0 (by linarith)
  rw [mul_one] at h
  exact (h.symm.subset (mem_image_of_mem _ ht)).1

/-- A half ring centred at a point of the circle is connected. -/
lemma isPreconnected_halfRing {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 2) :
    IsPreconnected (halfRing ζ r ρ) := by
  set f : ℝ × ℝ → ℂ := fun p ↦
    circleMap ζ p.1 ((0 - ζ).arg + p.2 * Real.arccos (p.1 / 2))
  have hfc : Continuous f := by
    have : Continuous Real.arccos := Real.continuous_arccos
    unfold f circleMap
    fun_prop
  -- on each circle the parameter `u ∈ [-1, 1]` runs through the arc
  have hfib : ∀ s ∈ Icc r ρ, halfRing ζ s s = (fun u ↦ f (s, u)) '' Icc (-1) 1 := by
    intro s hs
    have hs0 : 0 < s := hr.trans_le hs.1
    have hs2 : s < 2 := hs.2.trans_lt hρ
    have hA : 0 < Real.arccos (s / 2) := Real.arccos_pos.2 (by linarith)
    have h : (fun u ↦ (0 - ζ).arg + u * Real.arccos (s / 2)) '' Icc (-1) 1
        = Icc ((0 - ζ).arg - Real.arccos (s / 2)) ((0 - ζ).arg + Real.arccos (s / 2)) := by
      rw [← image_image (fun x ↦ (0 - ζ).arg + x) (fun u ↦ u * Real.arccos (s / 2)),
        image_mul_right_Icc (by norm_num) hA.le, image_const_add_Icc]
      ring_nf
    rw [halfRing_self_eq_image hζ hs0 hs2, ← h, image_image]
  have h : halfRing ζ r ρ = f '' (Icc r ρ ×ˢ Icc (-1) 1) := by
    ext z
    constructor
    · rintro ⟨hz1, hz2, hz3⟩
      have hs : ‖z - ζ‖ ∈ Icc r ρ := ⟨hz2, hz3⟩
      obtain ⟨u, hu, he⟩ := (hfib _ hs).subset
        (show z ∈ halfRing ζ ‖z - ζ‖ ‖z - ζ‖ from ⟨hz1, le_rfl, le_rfl⟩)
      exact ⟨(‖z - ζ‖, u), ⟨hs, hu⟩, he⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hfib s hs).symm.subset (mem_image_of_mem _ hu)
      exact ⟨h1, hs.1.trans h2, h3.trans hs.2⟩
  rw [h]
  exact ((convex_Icc r ρ).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _ hfc.continuousOn

/-- The diameter of the image of the circular crosscut of radius `ρ` centred at a point `ζ` of the
circle is at most its length. -/
lemma dist_le_crosscut {F F₀ : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (heq : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = F₀ z)
    (hd : DifferentiableOn ℂ F₀ (ball 0 1 \ {0}))
    (hcont : ContinuousOn F (halfRing ζ ρ ρ)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlen : ENNReal.ofReal ρ * ∫⁻ t in Ioo ((0 - ζ).arg - Real.arccos (ρ / 2))
      ((0 - ζ).arg + Real.arccos (ρ / 2)), ‖deriv F₀ (circleMap ζ ρ t)‖ₑ ≤ L)
    {x y : ℂ} (hx : x ∈ halfRing ζ ρ ρ) (hy : y ∈ halfRing ζ ρ ρ) :
    dist (F x) (F y) ≤ L.toReal := by
  have hρ2 : ρ < 2 := by linarith
  set A := Real.arccos (ρ / 2)
  set m := (0 - ζ).arg
  have hA0 : 0 < A := Real.arccos_pos.2 (by linarith)
  have himg : halfRing ζ ρ ρ = circleMap ζ ρ '' Icc (m - A) (m + A) :=
    halfRing_self_eq_image hζ hρ0 hρ2
  have hmem : MapsTo (circleMap ζ ρ) (Icc (m - A) (m + A)) (halfRing ζ ρ ρ) := fun t ht ↦
    himg ▸ mem_image_of_mem _ ht
  have hin : ∀ t ∈ Ioo (m - A) (m + A), circleMap ζ ρ t ∈ ball (0 : ℂ) 1 \ {0} := by
    intro t ht
    refine ⟨circleMap_mem_ball_of_mem_arc hζ hρ0 hρ2 ht, fun h0 ↦ ?_⟩
    have h1 := (hmem (Ioo_subset_Icc_self ht)).2.2
    rw [mem_singleton_iff.1 h0, zero_sub, norm_neg, hζ] at h1
    linarith
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  -- two points of the arc in the open disc
  have hstep : ∀ s ∈ Ioo (m - A) (m + A), ∀ t ∈ Ioo (m - A) (m + A), s ≤ t →
      dist (F (circleMap ζ ρ s)) (F (circleMap ζ ρ t)) ≤ L.toReal := by
    intro s hs t ht hst
    have hsub : Icc s t ⊆ Ioo (m - A) (m + A) := Icc_subset_Ioo hs.1 ht.2
    rw [heq _ (hin s hs), heq _ (hin t ht)]
    refine ENNReal.ofReal_le_iff_le_toReal hL |>.1 (le_trans ?_ hlen)
    refine (TauCeti.ofReal_dist_le_mul_lintegral_Ioc hopen hd ζ hst
      fun u hu ↦ hin u (hsub hu)).trans ?_
    rw [abs_of_pos hρ0]
    exact mul_le_mul_right (lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)) _
  have hinterior : ∀ p ∈ Ioo (m - A) (m + A) ×ˢ Ioo (m - A) (m + A),
      dist (F (circleMap ζ ρ p.1)) (F (circleMap ζ ρ p.2)) ≤ L.toReal := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases le_total s t with h | h
    · exact hstep s hs t ht h
    · rw [dist_comm]
      exact hstep t ht s hs h
  have hclos : ∀ p ∈ Icc (m - A) (m + A) ×ˢ Icc (m - A) (m + A),
      dist (F (circleMap ζ ρ p.1)) (F (circleMap ζ ρ p.2)) ≤ L.toReal := by
    intro p hp
    have hFc : ContinuousOn (fun t ↦ F (circleMap ζ ρ t)) (Icc (m - A) (m + A)) :=
      hcont.comp (continuous_circleMap ζ ρ).continuousOn hmem
    have hcl : closure (Ioo (m - A) (m + A) ×ˢ Ioo (m - A) (m + A))
        = Icc (m - A) (m + A) ×ˢ Icc (m - A) (m + A) := by
      rw [closure_prod_eq, closure_Ioo (by linarith : m - A < m + A).ne]
    refine le_on_closure hinterior ?_ continuousOn_const (hcl ▸ hp)
    rw [hcl]
    exact continuous_dist.comp_continuousOn ((hFc.comp continuousOn_fst mapsTo_fst_prod).prodMk
      (hFc.comp continuousOn_snd mapsTo_snd_prod))
  rw [himg] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact hclos (s, t) ⟨hs, ht⟩

/-- A finite sum of translates of a square integrable function is square integrable. -/
private lemma lintegral_sq_sum_translate_ne_top {ι : Type*} [Fintype ι] (ζ : ι → ℂ)
    {W : ℂ → ℝ≥0∞} (hWm : Measurable W) (hW2 : ∫⁻ z, W z ^ 2 ≠ ∞) :
    ∫⁻ u, (∑ j, W (ζ j + u)) ^ 2 ≠ ∞ := by
  set N : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  have hle : ∀ u, (∑ j, W (ζ j + u)) ^ 2 ≤ N ^ 2 * ∑ j, W (ζ j + u) ^ 2 := by
    intro u
    set M := Finset.univ.sup fun j ↦ W (ζ j + u) with hM
    have h1 : ∑ j, W (ζ j + u) ≤ N * M := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j ↦ W (ζ j + u)) M
        fun j hj ↦ Finset.le_sup (f := fun j ↦ W (ζ j + u)) hj
      rwa [Finset.card_univ, nsmul_eq_mul] at this
    have h2 : M ^ 2 ≤ ∑ j, W (ζ j + u) ^ 2 := by
      rcases isEmpty_or_nonempty ι with h | h
      · simp [hM]
      obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun j ↦ W (ζ j + u)
      rw [hM, hjM]
      exact Finset.single_le_sum (f := fun j ↦ W (ζ j + u) ^ 2) (fun _ _ ↦ zero_le) hj
    refine (pow_le_pow_left h1 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_right h2 _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    lintegral_finsetSum]
  · refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.sum_ne_top.2 fun j _ ↦ ?_)
    rwa [lintegral_add_left_eq_self (fun z ↦ W z ^ 2)]
  · exact fun j _ ↦ (hWm.comp (measurable_const_add _)).pow_const 2

/-- There are arbitrarily small radii at which the total length of the images of the crosscuts
centred at finitely many points of the circle is small. -/
lemma exists_radius {ι : Type*} [Fintype ι] {ζ : ι → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) {G : ℂ → ℂ}
    (hG : ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 (1 / 2), ‖G z‖ₑ ^ 2 ≠ ∞) (hGm : Measurable G)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ4 : ρ₀ < 1 / 4) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < ρ₀ ∧ ∑ j, ENNReal.ofReal ρ *
      ∫⁻ t in Ioo ((0 - ζ j).arg - Real.arccos (ρ / 2)) ((0 - ζ j).arg + Real.arccos (ρ / 2)),
        ‖G (circleMap (ζ j) ρ t)‖ₑ < δ := by
  set ann : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 (1 / 2)
  have hannm : MeasurableSet ann := measurableSet_ball.diff measurableSet_closedBall
  set W : ℂ → ℝ≥0∞ := ann.indicator fun z ↦ ‖G z‖ₑ with hW
  have hWm : Measurable W := hGm.eNorm.indicator hannm
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) ρ₀).indicator fun u ↦ ∑ j, W (ζ j + u) with hg
  have hgm : Measurable g := (Finset.measurable_fun_sum _ fun j _ ↦
    hWm.comp (measurable_const_add _)).indicator measurableSet_ball
  have hW2 : ∫⁻ z, W z ^ 2 ≠ ∞ := by
    have : (fun z ↦ W z ^ 2) = ann.indicator fun z ↦ ‖G z‖ₑ ^ 2 := by
      funext z
      by_cases hz : z ∈ ann
      · simp only [hW, indicator_of_mem hz]
      · simp only [hW, indicator_of_notMem hz, zero_pow two_ne_zero]
    rw [this, lintegral_indicator hannm]
    exact hG
  have hfin : ∫⁻ z, g z ^ 2 ≠ ∞ := ne_top_of_le_ne_top (lintegral_sq_sum_translate_ne_top ζ hWm hW2)
    (lintegral_mono fun u ↦ pow_le_pow_left (indicator_le_self _ _ u) 2)
  obtain ⟨ρ, hρ, hlt⟩ := TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top hgm hfin 0 hδ
    (lt_min hR hρ₀)
  have hρ0 : 0 < ρ := hρ.1
  have hρρ : ρ < ρ₀ := hρ.2.trans_le (min_le_right _ _)
  refine ⟨ρ, hρ0, hρ.2.trans_le (min_le_left _ _), hρρ, lt_of_le_of_lt ?_ hlt⟩
  have hgc : ∀ u : ℝ, g (circleMap 0 ρ u) = ∑ j, W (circleMap (ζ j) ρ u) := by
    intro u
    have : circleMap 0 ρ u ∈ ball (0 : ℂ) ρ₀ := by
      rwa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]
    rw [hg, indicator_of_mem this]
    simp only [circleMap, zero_add]
  have hA : Real.arccos (ρ / 2) ≤ π := Real.arccos_le_pi _
  rw [← Finset.mul_sum, TauCeti.circleLIntegral_def]
  refine mul_le_mul_right ?_ _
  have hWc : ∀ j, Measurable fun u ↦ W (circleMap (ζ j) ρ u) := fun j ↦
    hWm.comp (continuous_circleMap _ _).measurable
  simp_rw [hgc]
  rw [lintegral_finsetSum _ fun j _ ↦ hWc j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set A := Real.arccos (ρ / 2)
  set m := (0 - ζ j).arg
  -- on the arc the weight is the modulus of `G`
  have h1 : ∫⁻ t in Ioo (m - A) (m + A), ‖G (circleMap (ζ j) ρ t)‖ₑ
      ≤ ∫⁻ t in Ioo (m - A) (m + A), W (circleMap (ζ j) ρ t) := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ le_of_eq ?_
    have hmem : circleMap (ζ j) ρ t ∈ ann := by
      refine ⟨circleMap_mem_ball_of_mem_arc (hζ j) hρ0 (by linarith) ht, ?_⟩
      rw [mem_closedBall_zero_iff, not_le]
      have h2 := norm_sub_norm_le (ζ j) (ζ j - circleMap (ζ j) ρ t)
      rw [sub_sub_cancel, norm_sub_rev, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hρ0, hζ] at h2
      linarith
    rw [hW, indicator_of_mem hmem]
  refine h1.trans ?_
  have h2 := TauCeti.circleLIntegral_eq_lintegral_Ioc W (ζ j) ρ (m - π)
  rw [TauCeti.circleLIntegral_def] at h2
  have h3 := (ENNReal.mul_right_inj (by simpa using hρ0) ENNReal.ofReal_ne_top).1 h2
  rw [h3]
  refine lintegral_mono_set fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

end PolyaTchebotarev
