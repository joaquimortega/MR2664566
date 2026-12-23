/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev
public import PolyaTchebotarev.Extremal.LocalModel

/-!
# The systems of equations of Section 4

The identity `fb = fb ∘ τ` on the closed intervals, the symmetry of the boundary values, and the
fact that the point `1` is the only point of the circle sent to infinity when `1` is a leaf
between the last interval and the first. See `blueprint/M28_Main.md`.
-/

open Complex Metric Set Filter MeasureTheory Polynomial
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}

private lemma cis_mem_closedBall (θ : ℝ) : cis θ ∈ closedBall (0 : ℂ) 1 := by
  simp [norm_cis]

/-- The gluing identity holds on the closed intervals: two arguments of an interval `k` and of
its partner that add to `cut k + cut (pair k + 1)` give the same boundary value. -/
lemma IsWelding.glue_of_add (h : IsWelding P f fb) (k : Fin (2 * n)) {θ φ : ℝ}
    (hθ : θ ∈ Icc (P.cut k.castSucc) (P.cut k.succ))
    (hφ : θ + φ = P.cut k.castSucc + P.cut (P.pair k).succ) :
    fb (cis θ) = fb (cis φ) := by
  have hcont : Continuous fun t ↦ fb (cis t) :=
    h.continuousOn.comp_continuous continuous_cis cis_mem_closedBall
  have hr : Continuous (P.refl k) := by
    unfold NestedPartition.refl
    fun_prop
  have hlt : P.cut k.castSucc < P.cut k.succ := P.strictMono_cut Fin.castSucc_lt_succ
  have heq : EqOn (fun t ↦ fb (cis (P.refl k t))) (fun t ↦ fb (cis t)) (closure (P.arc k)) :=
    EqOn.closure (h.glue k) (hcont.comp hr) hcont
  rw [NestedPartition.arc, closure_Ioo hlt.ne] at heq
  have hφ' : P.refl k θ = φ := by
    unfold NestedPartition.refl
    linarith
  rw [← hφ']
  exact (heq hθ).symm

/-- The boundary function of a symmetric welding map is symmetric. -/
lemma IsWelding.apply_conj (h : IsWelding P f fb)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    fb (starRingEnd ℂ ζ) = OnePoint.map (starRingEnd ℂ) (fb ζ) := by
  have hmaps : MapsTo (starRingEnd ℂ) (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
    intro z hz
    simpa using hz
  have hc : Continuous (OnePoint.map (starRingEnd ℂ : ℂ → ℂ)) :=
    (Complex.conjCLE.toHomeomorph.onePointCongr).continuous
  have h1 : ContinuousOn (fun z ↦ fb (starRingEnd ℂ z)) (closedBall 0 1) :=
    h.continuousOn.comp Complex.continuous_conj.continuousOn hmaps
  have h2 : ContinuousOn (fun z ↦ OnePoint.map (starRingEnd ℂ) (fb z)) (closedBall 0 1) :=
    hc.comp_continuousOn h.continuousOn
  have heq : EqOn (fun z ↦ fb (starRingEnd ℂ z))
      (fun z ↦ OnePoint.map (starRingEnd ℂ) (fb z)) (ball 0 1) := by
    intro z hz
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa using hz
    change fb (starRingEnd ℂ z) = OnePoint.map (starRingEnd ℂ) (fb z)
    rw [h.eq_coe _ hz', h.eq_coe z hz, hsymm z hz, OnePoint.map_some]
  exact heq.of_subset_closure h1 h2 ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero]) hζ

/-- If `cut j = 2 π - cut i`, the boundary values of a symmetric welding map there are
conjugate. -/
lemma IsWelding.apply_cis_of_add (h : IsWelding P f fb)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {θ φ : ℝ}
    (hφ : φ = 2 * π - θ) :
    fb (cis φ) = OnePoint.map (starRingEnd ℂ) (fb (cis θ)) := by
  rw [← h.apply_conj hsymm (cis_mem_closedBall θ)]
  congr 1
  rw [hφ, show 2 * π - θ = -θ + 2 * π by ring, cis_add_two_pi]
  unfold cis
  rw [← Complex.exp_conj]
  simp

/-- A boundary value which is finite and equal to its conjugate is real. -/
lemma exists_eq_real_of_map_conj {x : OnePoint ℂ} (hx : x ≠ OnePoint.infty)
    (h : x = OnePoint.map (starRingEnd ℂ) x) : ∃ r : ℝ, x = ((r : ℂ) : OnePoint ℂ) := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rw [OnePoint.map_some, OnePoint.coe_eq_coe] at h
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 h.symm
  exact ⟨r, rfl⟩

/-- Subtracting a constant from a welding map. -/
lemma IsWelding.sub_const (h : IsWelding P f fb) (a : ℂ) :
    IsWelding P (fun z ↦ f z - a) (fun z ↦ OnePoint.map (fun w ↦ w - a) (fb z)) where
  differentiableOn := h.differentiableOn.sub_const a
  injOn _ hz _ hw he := h.injOn hz hw (sub_left_injective he)
  continuousOn :=
    ((Homeomorph.subRight a).onePointCongr.continuous).comp_continuousOn h.continuousOn
  eq_coe z hz := by rw [h.eq_coe z hz, OnePoint.map_some]
  glue k θ hθ := by rw [h.glue k θ hθ]

/-- An exterior welding, finite on the circle, with `F 1 = 0`, for a partition in which `1` is a
leaf between the last interval and the first one, vanishes on the circle only at `1`. -/
private lemma eq_one_of_apply_eq_zero {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorWelding P F c)
    (h0 : P.cut 0 = 0) (k : Fin (2 * n)) (hk : k.castSucc = 0)
    (hlast : (P.pair k).succ = Fin.last (2 * n)) (hF1 : F 1 = 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ0 : F ζ = 0) : ζ = 1 := by
  classical
  have hG := hF.isGluedMap
  have himg := hG.image_sphere
  have hleafsub : F '' P.leafPoints ⊆ omitted F := by
    rw [← himg]
    refine image_mono fun z hz ↦ ?_
    obtain ⟨⟨j, hj⟩, -⟩ := P.exists_of_mem_leafPoints hz
    rw [mem_sphere_zero_iff_norm, hj, NestedPartition.node, norm_cis]
  set E : Finset ℂ := (P.leafPoints_finite.image F).toFinset
  have hcoe : (E : Set ℂ) = F '' P.leafPoints :=
    (P.leafPoints_finite.image F).coe_toFinset
  have hext : IsExtremalContinuum (E : Set ℂ) (omitted F) := by
    rw [hcoe]
    exact hF.isExtremalContinuum hleafsub fun z hz ↦ mem_image_of_mem F hz
  have hE2 : 2 ≤ E.card := by
    by_contra hlt
    have hne : (E : Set ℂ).Nonempty := by
      rw [hcoe]; exact P.leafPoints_nonempty.image F
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) (Finset.card_pos.2 (Finset.coe_nonempty.1 hne)))
    have hle := hext.logCapacity_le {a} ⟨isCompact_singleton, isConnected_singleton⟩
      (by simp [ha])
    rw [logCapacity_singleton] at hle
    exact hle.not_gt (logCapacity_pos hF.toIsExteriorMap.isContinuum_omitted
      hF.toIsExteriorMap.nontrivial_omitted)
  obtain ⟨Q, hQ, -⟩ := hext.exists_isGoluzinMap hE2 hF.toIsExteriorMap
    hF.toIsExteriorMap.filledHull_omitted.symm
  have heven : ∀ᶠ t in 𝓝 (0 : ℝ), F (1 * cis t) = F (1 * cis (-t)) := by
    have hlt : P.cut k.castSucc < P.cut k.succ := P.strictMono_cut Fin.castSucc_lt_succ
    rw [hk, h0] at hlt
    have hsum : P.cut k.castSucc + P.cut (P.pair k).succ = 2 * π := by
      rw [hk, hlast, P.cut_last, h0]; ring
    have key : ∀ t ∈ Icc 0 (P.cut k.succ), F (cis t) = F (cis (-t)) := by
      intro t ht
      have h := hG.glue_closed k (θ := t) (by rwa [hk, h0])
      unfold NestedPartition.refl at h
      rw [hsum, show 2 * π - t = -t + 2 * π by ring, cis_add_two_pi] at h
      exact h.symm
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hlt) hlt] with t ht
    simp only [one_mul]
    rcases le_total 0 t with h | h
    · exact key t ⟨h, ht.2.le⟩
    · have := key (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [neg_neg] at this
      exact this.symm
  have hone := hQ.localOrder_eq_one_of_even hF.continuousOn (ζ₀ := 1) (by simp) heven
  have h1mem : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have h0om : (0 : ℂ) ∈ omitted F := by
    rw [← himg]
    exact ⟨1, h1mem, hF1⟩
  rw [hF1] at hone
  rw [← hQ.ncard_preimage hF.continuousOn h0om, ncard_eq_one] at hone
  obtain ⟨z, hz⟩ := hone
  have h1 : (1 : ℂ) ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = 0} := ⟨h1mem, hF1⟩
  have h2 : ζ ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = 0} := ⟨by simpa using hζ, hζ0⟩
  rw [hz, mem_singleton_iff] at h1 h2
  rw [h2, h1]

/-- If `1` is sent to infinity and is a leaf between the last interval and the first one, then no
other point of the circle is sent to infinity. -/
lemma IsWelding.ne_infty (h : IsWelding P f fb) (h0 : P.cut 0 = 0) (hinf : fb 1 = OnePoint.infty)
    (k : Fin (2 * n)) (hk : k.castSucc = 0) (hlast : (P.pair k).succ = Fin.last (2 * n)) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * π)) : fb (cis θ) ≠ OnePoint.infty := by
  intro hθinf
  have h' := h.sub_const (f 0)
  obtain ⟨F, hF, -, hFb⟩ := h'.exists_isExteriorWelding (sub_self _)
  have hzero : ∀ ζ ∈ sphere (0 : ℂ) 1, fb ζ = OnePoint.infty → F ζ = 0 := by
    intro ζ hζ hinfζ
    refine (hFb ζ hζ).1.1 ?_
    rw [hinfζ, OnePoint.map_infty]
  have h1 := eq_one_of_apply_eq_zero hF h0 k hk hlast (hzero 1 (by simp) hinf)
    (norm_cis θ) (hzero _ (by simp [norm_cis]) hθinf)
  obtain ⟨m, hm⟩ := cis_eq_cis_iff.1 (h1.trans (show (1 : ℂ) = cis 0 by simp [cis]))
  rw [zero_add] at hm
  have hπ := Real.two_pi_pos
  have h2 : (0 : ℝ) < m := by
    refine pos_of_mul_pos_left ?_ hπ.le
    rw [← hm]; exact hθ.1
  have h3 : (m : ℝ) < 1 := by
    refine lt_of_mul_lt_mul_right ?_ hπ.le
    rw [one_mul, ← hm]; exact hθ.2
  have h4 : (0 : ℤ) < m := by exact_mod_cast h2
  have h5 : m < (1 : ℤ) := by exact_mod_cast h3
  omega

/-- `IsWelding.glue_of_add` with the end points of the intervals given by their indices, as it
is used for concrete partitions. -/
lemma IsWelding.glue_index (h : IsWelding P f fb) (k j : Fin (2 * n)) (hj : P.pair k = j)
    (a b d : Fin (2 * n + 1)) (ha : k.castSucc = a) (hb : k.succ = b) (hd : j.succ = d) {θ φ : ℝ}
    (hθ : θ ∈ Icc (P.cut a) (P.cut b)) (hφ : θ + φ = P.cut a + P.cut d) :
    fb (cis θ) = fb (cis φ) := by
  subst hj ha hb hd
  exact h.glue_of_add k hθ hφ

/-- The lengths of two paired intervals, with the end points given by their indices. -/
lemma NestedPartition.length_index (P : NestedPartition n) (k j : Fin (2 * n))
    (hj : P.pair k = j) (a b c d : Fin (2 * n + 1)) (ha : k.castSucc = a) (hb : k.succ = b)
    (hc : j.castSucc = c) (hd : j.succ = d) : P.cut d - P.cut c = P.cut b - P.cut a := by
  subst hj ha hb hc hd
  exact P.length_eq k

/-- A finite boundary value of a symmetric welding map, taken also at the conjugate point, is
real. -/
lemma IsWelding.exists_eq_real (h : IsWelding P f fb)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {θ : ℝ}
    (hfin : fb (cis θ) ≠ OnePoint.infty) (he : fb (cis θ) = fb (cis (2 * π - θ))) :
    ∃ r : ℝ, fb (cis θ) = ((r : ℂ) : OnePoint ℂ) :=
  exists_eq_real_of_map_conj hfin (he.trans (h.apply_cis_of_add hsymm rfl))

end PolyaTchebotarev
