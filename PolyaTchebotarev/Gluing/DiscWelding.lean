/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.BoundaryValues
public import PolyaTchebotarev.Gluing.DiscWeldingExistence
public import TauCeti.Analysis.Complex.Conformal.Removability.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Lemma 3.1 for bi-Lipschitz identifications

Two adjacent arcs `{cis (α + x) | 0 ≤ x ≤ ℓ}` and `{cis (α - y) | 0 ≤ y ≤ m}` with `ℓ + m < 2π`
and a bi-Lipschitz identification `cis (α + x) ~ cis (α - s x)`.

The solution is built in `PolyaTchebotarev.Gluing.DiscWeldingExistence`. For the uniqueness, two
solutions, transported to the half disc, are reflected across the diameter; their reflections have
a simple pole at the same point, and a multiple of one minus the other is a holomorphic function
that is invariant under the fold, hence constant.

* `exists_isDiscWelding`, `IsDiscWelding.eqOn`: existence and uniqueness of the conformal map;
* `IsDiscWelding.injOn_arc`, `IsDiscWelding.norm_lt_one`, `IsDiscWelding.image_ball`: the image of
  the two arcs is a simple arc `γ` in the disc with one end point at `1`, and the map is onto the
  complement of `γ` in the disc.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {α ℓ m : ℝ} {s : ℝ → ℝ} {σ : ℝ → ℝ} {L : ℝ≥0} {μ T : ℝ}

/-! ### Uniqueness -/

/-- The reflection of `G` in the unit circle across the diameter. -/
private def reflectMap (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then G z else ((starRingEnd ℂ) (G ((starRingEnd ℂ) z)))⁻¹

/-- The properties of a solution transported to the half disc: `G = f ∘ halfDiscMap μ T`. -/
private structure IsHalfSol (G : ℂ → ℂ) (z₀ : ℂ) : Prop where
  /-- The zero is in the open half disc. -/
  mem : z₀ ∈ openHalfDisc
  /-- `G` vanishes at `z₀`. -/
  zero : G z₀ = 0
  /-- `z₀` is the only zero. -/
  eq_zero : ∀ ζ ∈ closedHalfDisc, G ζ = 0 → ζ = z₀
  /-- `G` is continuous on the closed half disc. -/
  cont : ContinuousOn G closedHalfDisc
  /-- `G` is holomorphic in the open half disc. -/
  diff : ∀ ζ ∈ openHalfDisc, DifferentiableAt ℂ G ζ
  /-- `G` is injective in the open half disc. -/
  inj : InjOn G openHalfDisc
  /-- `G` sends the diameter to the circle. -/
  real : ∀ ζ ∈ closedHalfDisc, ζ.im = 0 → ‖G ζ‖ = 1

/-- The open half disc is open. -/
private lemma isOpen_openHalfDisc : IsOpen openHalfDisc :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_im)

/-- A solution in the disc, composed with the half disc map, is a solution in the half disc. -/
private lemma isHalfSol (H : IsHalfFold α ℓ m s σ L μ T) {E : ℂ → ℂ} (hE : IsHalfInv μ T E)
    {f : ℂ → ℂ} (hf : IsDiscWelding α ℓ m s f) :
    IsHalfSol (fun ζ ↦ f (halfDiscMap μ T ζ)) (E 0) := by
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : MapsTo (halfDiscMap μ T) closedHalfDisc (closedBall 0 1) := fun ζ hζ ↦
    (hE.left ζ hζ).1
  have hsub : openHalfDisc ⊆ closedHalfDisc := fun ζ hζ ↦ ⟨hζ.1.le, hζ.2.le⟩
  have hLc : ContinuousOn (halfDiscMap μ T) closedHalfDisc := by
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ ↦ ?_)
    exact halfDiscMap_den_ne_zero H.pos hζ
  refine ⟨hE.ball h0ball, ?_, fun ζ hζ h0 ↦ ?_, hf.continuousOn.comp hLc hmaps,
    fun ζ hζ ↦ ?_, fun a ha b hb hab ↦ ?_, fun ζ hζ hi ↦ ?_⟩
  · simp only [hE.right 0 (ball_subset_closedBall h0ball), hf.map_zero]
  · rcases (mem_closedBall_zero_iff.1 (hmaps hζ)).lt_or_eq with hlt | heq
    · have h1 : halfDiscMap μ T ζ = 0 :=
        hf.injOn (mem_ball_zero_iff.2 hlt) h0ball (h0.trans hf.map_zero.symm)
      rw [← h1, (hE.left ζ hζ).2]
    · refine absurd ?_ (not_tendsto_nhds_zero_of_injOn hf.differentiableOn hf.injOn hf.map_zero
        heq)
      have h1 := (hf.continuousOn _ (hmaps hζ)).mono ball_subset_closedBall
      have h2 : f (halfDiscMap μ T ζ) = 0 := h0
      rw [ContinuousWithinAt, h2] at h1
      exact h1
  · have h1 : DifferentiableAt ℂ (halfDiscMap μ T) ζ := by
      refine (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_).const_mul _
      exact halfDiscMap_den_ne_zero H.pos (hsub hζ)
    exact (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hE.opens ζ hζ))).comp ζ h1
  · have h1 := hf.injOn (hE.opens a ha) (hE.opens b hb) hab
    rw [← (hE.left a (hsub ha)).2, ← (hE.left b (hsub hb)).2, h1]
  · have h1 : (ζ.re : ℂ) = ζ := Complex.ext (by simp) (by simp [hi])
    have h2 : ζ.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ.1)
    obtain ⟨θ, hθ, h3⟩ := hE.ofReal H h2
    rw [h1] at h3
    simp only [h3, hf.norm_eq θ hθ]

namespace IsHalfSol

variable {G : ℂ → ℂ} {z₀ : ℂ}

/-- The reflected map is `G` in the upper half plane. -/
private lemma upper {z : ℂ} (hz : 0 ≤ z.im) : reflectMap G z = G z := ite_eq_left hz

/-- In the closed lower half disc the reflected map is the reflection of `G`. -/
private lemma lower (S : IsHalfSol G z₀) {z : ℂ} (hz : z.im ≤ 0) (hn : ‖z‖ ≤ 1) :
    reflectMap G z = ((starRingEnd ℂ) (G ((starRingEnd ℂ) z)))⁻¹ := by
  rcases hz.lt_or_eq with h1 | h1
  · exact ite_eq_right (not_le.2 h1)
  have h2 : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.2 h1
  have h3 : ‖G z‖ = 1 := S.real z ⟨hn, h1.ge⟩ h1
  rw [upper h1.ge, h2, ← Complex.inv_eq_conj h3, inv_inv]

/-- The conjugation maps the lower half disc to the upper one. -/
private lemma conj_mem {z : ℂ} (hn : ‖z‖ ≤ 1) (hz : z.im ≤ 0) :
    (starRingEnd ℂ) z ∈ closedHalfDisc :=
  ⟨by rwa [RCLike.norm_conj], by simpa using hz⟩

/-- The reflection of `G` has no pole off `conj z₀`. -/
private lemma conj_ne (S : IsHalfSol G z₀) {z : ℂ} (hn : ‖z‖ ≤ 1) (hz : z.im ≤ 0)
    (hne : z ≠ (starRingEnd ℂ) z₀) : (starRingEnd ℂ) (G ((starRingEnd ℂ) z)) ≠ 0 := by
  rw [Ne, map_eq_zero]
  intro h0
  refine hne ?_
  rw [← S.eq_zero _ (conj_mem hn hz) h0, Complex.conj_conj]

/-- The reflected map is continuous off `conj z₀`. -/
private lemma continuousOn_reflect (S : IsHalfSol G z₀) :
    ContinuousOn (reflectMap G) (closedBall 0 1 \ {(starRingEnd ℂ) z₀}) := by
  set K := closedBall (0 : ℂ) 1 \ {(starRingEnd ℂ) z₀}
  unfold reflectMap
  refine ContinuousOn.if (fun z hz ↦ ?_) ?_ ?_
  · rw [Complex.frontier_setOfPred_le_im] at hz
    have h1 : z.im = 0 := hz.2
    have h2 : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.2 h1
    have h3 : ‖G z‖ = 1 := S.real z ⟨mem_closedBall_zero_iff.1 hz.1.1, h1.ge⟩ h1
    rw [h2, ← Complex.inv_eq_conj h3, inv_inv]
  · rw [(isClosed_le continuous_const continuous_im).closure_eq]
    exact S.cont.mono fun z hz ↦ ⟨mem_closedBall_zero_iff.1 hz.1.1, hz.2⟩
  · have hcl : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
      closure_minimal (fun z (hz : ¬0 ≤ z.im) ↦ (not_le.1 hz).le)
        (isClosed_le continuous_im continuous_const)
    refine ContinuousOn.inv₀ (continuous_conj.comp_continuousOn
      (S.cont.comp continuous_conj.continuousOn fun z hz ↦ ?_)) fun z hz ↦ ?_
    · exact conj_mem (mem_closedBall_zero_iff.1 hz.1.1) (hcl hz.2)
    · exact S.conj_ne (mem_closedBall_zero_iff.1 hz.1.1) (hcl hz.2) hz.1.2

/-- The reflected map near a point of the upper half plane. -/
private lemma eventuallyEq_upper {z : ℂ} (hz : 0 < z.im) : reflectMap G =ᶠ[𝓝 z] G := by
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with y hy
  exact upper (le_of_lt hy)

/-- The reflected map near a point of the lower half plane. -/
private lemma eventuallyEq_lower {z : ℂ} (hz : z.im < 0) :
    reflectMap G =ᶠ[𝓝 z] (starRingEnd ℂ) ∘ (fun y ↦ (G y)⁻¹) ∘ (starRingEnd ℂ) := by
  filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz] with y hy
  have h1 : y.im < 0 := hy
  rw [reflectMap, ite_eq_right (not_le.2 h1), Function.comp_apply, Function.comp_apply, map_inv₀]

/-- The conjugation maps the open lower half disc to the open upper one. -/
private lemma conj_mem_open {z : ℂ} (hn : ‖z‖ < 1) (hz : z.im < 0) :
    (starRingEnd ℂ) z ∈ openHalfDisc :=
  ⟨by rwa [RCLike.norm_conj], by simpa using hz⟩

/-- The reflected map is holomorphic in the disc off `conj z₀`. -/
private lemma differentiableOn_reflect (S : IsHalfSol G z₀) :
    DifferentiableOn ℂ (reflectMap G) (ball 0 1 \ {(starRingEnd ℂ) z₀}) := by
  refine TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero
    (isOpen_ball.sdiff isClosed_singleton)
    (S.continuousOn_reflect.mono (sdiff_subset_sdiff_left ball_subset_closedBall))
    fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1.1
  rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz.2) with h1 | h1
  · have h2 := S.diff _ (conj_mem_open hn h1)
    have h3 := S.conj_ne hn.le h1.le hz.1.2
    rw [Ne, map_eq_zero] at h3
    have h4 := (h2.inv h3).conj_conj
    rw [Complex.conj_conj] at h4
    exact h4.congr_of_eventuallyEq (eventuallyEq_lower h1)
  · exact (S.diff z ⟨hn, h1⟩).congr_of_eventuallyEq (eventuallyEq_upper h1)

/-- The Dirichlet integral of the reflected map is finite near the circle. -/
private lemma energy (S : IsHalfSol G z₀) {r : ℝ} (hr : ‖z₀‖ < r) :
    ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 r, ‖deriv (reflectMap G) z‖ₑ ^ 2 ≠ ∞ := by
  set A := ball (0 : ℂ) 1 \ closedBall 0 r with hA
  set U := A ∩ {z : ℂ | 0 < z.im} with hU
  set V := A ∩ {z : ℂ | z.im < 0} with hV
  have hUm : MeasurableSet U :=
    (MeasurableSet.diff measurableSet_ball measurableSet_closedBall).inter
    (isOpen_lt continuous_const continuous_im).measurableSet
  have hUsub : U ⊆ openHalfDisc := fun z hz ↦ ⟨mem_ball_zero_iff.1 hz.1.1, hz.2⟩
  have hopen : openHalfDisc ⊆ closedHalfDisc := fun ζ hζ ↦ ⟨hζ.1.le, hζ.2.le⟩
  have hK : IsCompact (closedHalfDisc ∩ {z : ℂ | r ≤ ‖z‖}) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
      fun z hz ↦ mem_closedBall_zero_iff.2 hz.1.1
    exact ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_im)).inter
      (isClosed_le continuous_const continuous_norm)
  have hHc : IsCompact closedHalfDisc := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
      fun z hz ↦ mem_closedBall_zero_iff.2 hz.1
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const continuous_im)
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuousOn S.cont
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ z ∈ closedHalfDisc ∩ {z : ℂ | r ≤ ‖z‖}, δ ≤ ‖G z‖ := by
    rcases (closedHalfDisc ∩ {z : ℂ | r ≤ ‖z‖}).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun z hz ↦ by simp [h0] at hz⟩
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (S.cont.mono inter_subset_left).norm
    refine ⟨‖G x‖, norm_pos_iff.2 fun h0 ↦ ?_, fun z hz ↦ hmin hz⟩
    have h1 : r ≤ ‖x‖ := hx.2
    rw [S.eq_zero x hx.1 h0] at h1
    exact (h1.trans_lt hr).false
  have E1 : ∫⁻ z in U, ‖deriv G z‖ₑ ^ 2 ≠ ∞ :=
    lintegral_sq_deriv_ne_top_of_injOn hUm (fun z hz ↦ S.diff z (hUsub hz)) (S.inj.mono hUsub)
      fun z hz ↦ hM z (hopen (hUsub hz))
  have E2 := lintegral_sq_deriv_inv_ne_top hUm (fun z hz ↦ S.diff z (hUsub hz)) E1 hδ
    fun z hz ↦ hδG z ⟨hopen (hUsub hz), (not_le.1 fun h1 ↦
      hz.1.2 (mem_closedBall_zero_iff.2 h1)).le⟩
  have E3 : ∫⁻ z in U, ‖deriv (reflectMap G) z‖ₑ ^ 2 ≠ ∞ := by
    refine ne_of_eq_of_ne (setLIntegral_congr_fun hUm fun z hz ↦ ?_) E1
    simp only [(eventuallyEq_upper (G := G) hz.2).deriv_eq]
  have E4 : ∫⁻ z in V, ‖deriv (reflectMap G) z‖ₑ ^ 2 ≠ ∞ := by
    have hVm : MeasurableSet V :=
      (MeasurableSet.diff measurableSet_ball measurableSet_closedBall).inter
      (isOpen_lt continuous_im continuous_const).measurableSet
    have hpre : (starRingEnd ℂ) ⁻¹' U = V := by
      ext z
      simp [hU, hV, hA]
    have h1 := lintegral_comp_conj U fun z ↦ ‖deriv (fun y ↦ (G y)⁻¹) z‖ₑ ^ 2
    rw [hpre] at h1
    refine ne_of_eq_of_ne ((setLIntegral_congr_fun hVm fun z hz ↦ ?_).trans h1) E2
    simp only [(eventuallyEq_lower (G := G) hz.2).deriv_eq, deriv_conj_conj, Function.comp_apply,
      RCLike.eNorm_conj]
  have hcover : A ⊆ U ∪ V ∪ {z : ℂ | z.im = 0} := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨hz, h1⟩)
    · exact Or.inr h1
    · exact Or.inl (Or.inl ⟨hz, h1⟩)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨E3, E4⟩, ?_⟩)
    ((lintegral_mono_set hcover).trans ((lintegral_union_le _ _ _).trans
      (add_le_add (lintegral_union_le _ _ _) le_rfl)))
  rw [setLIntegral_measure_zero _ _ (Complex.volume_setOf_im_eq 0)]
  exact ENNReal.zero_ne_top

/-- The pole of the reflected map at `conj z₀` is simple. -/
private lemma exists_pole (S : IsHalfSol G z₀) :
    ∃ h : ℂ → ℂ, DifferentiableAt ℂ h ((starRingEnd ℂ) z₀) ∧ h ((starRingEnd ℂ) z₀) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (starRingEnd ℂ) z₀,
        DifferentiableAt ℂ h z ∧ reflectMap G z = h z / (z - (starRingEnd ℂ) z₀) := by
  have hz₀ := S.mem
  have hnhds : openHalfDisc ∈ 𝓝 z₀ := isOpen_openHalfDisc.mem_nhds hz₀
  have hd : DifferentiableOn ℂ G openHalfDisc := fun z hz ↦ (S.diff z hz).differentiableWithinAt
  set q := dslope G z₀ with hq
  have hqd : DifferentiableOn ℂ q openHalfDisc := (differentiableOn_dslope hnhds).2 hd
  have hq0 : q z₀ ≠ 0 := by
    rw [hq, dslope_same]
    exact TauCeti.deriv_ne_zero_of_injOn hd isOpen_openHalfDisc S.inj hz₀
  have hW : ∀ᶠ y in 𝓝 z₀, y ∈ openHalfDisc ∧ q y ≠ 0 := by
    have h1 : ContinuousAt q z₀ := (hqd.differentiableAt hnhds).continuousAt
    filter_upwards [hnhds, h1.eventually_ne hq0] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  set p := (starRingEnd ℂ) z₀ with hp
  have hW' : ∀ᶠ z in 𝓝 p, (starRingEnd ℂ) z ∈ openHalfDisc ∧ q ((starRingEnd ℂ) z) ≠ 0 := by
    have h1 : Tendsto (starRingEnd ℂ) (𝓝 p) (𝓝 z₀) := by
      have h2 := continuous_conj.tendsto p
      rwa [hp, Complex.conj_conj] at h2
    exact h1.eventually hW
  have hdiff : ∀ z, (starRingEnd ℂ) z ∈ openHalfDisc → q ((starRingEnd ℂ) z) ≠ 0 →
      DifferentiableAt ℂ ((starRingEnd ℂ) ∘ (fun y ↦ (q y)⁻¹) ∘ (starRingEnd ℂ)) z := by
    intro z h1 h2
    have h3 := ((hqd.differentiableAt (isOpen_openHalfDisc.mem_nhds h1)).inv h2).conj_conj
    rwa [Complex.conj_conj] at h3
  have hp0 := hW'.self_of_nhds
  have hne : (starRingEnd ℂ) (q ((starRingEnd ℂ) p))⁻¹ ≠ 0 := by
    rw [Ne, map_eq_zero, inv_eq_zero]
    exact hp0.2
  refine ⟨_, hdiff p hp0.1 hp0.2, hne, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW'] with z hz
  refine ⟨hdiff z hz.1 hz.2, ?_⟩
  have h1 : z.im < 0 := by simpa using hz.1.2
  have h3 : G ((starRingEnd ℂ) z) = ((starRingEnd ℂ) z - z₀) * q ((starRingEnd ℂ) z) := by
    have h4 := sub_smul_dslope G z₀ ((starRingEnd ℂ) z)
    rw [smul_eq_mul, S.zero, sub_zero] at h4
    exact h4.symm
  rw [reflectMap, ite_eq_right (not_le.2 h1), h3, map_mul, map_sub, Complex.conj_conj, ← hp,
    mul_inv, Function.comp_apply, Function.comp_apply, map_inv₀, div_eq_inv_mul]

end IsHalfSol

/-- The reflected map is invariant under the fold. -/
private lemma reflect_fold (H : IsHalfFold α ℓ m s σ L μ T) {G : ℂ → ℂ} {z₀ : ℂ}
    (S : IsHalfSol G z₀) (hG : ∀ φ ∈ Icc 0 π, G (cis (σ φ)) = G (cis φ)) :
    (∀ φ ∈ Icc 0 π, reflectMap G (cis (σ φ)) = reflectMap G (cis φ)) ∧
      ∀ φ ∈ Icc 0 π, reflectMap G (cis (-σ φ)) = reflectMap G (cis (-φ)) := by
  have hup : ∀ φ ∈ Icc 0 π, reflectMap G (cis φ) = G (cis φ) := fun φ hφ ↦
    IsHalfSol.upper (cis_mem_halfDisc hφ).2
  have hlow : ∀ φ ∈ Icc 0 π, reflectMap G (cis (-φ)) = ((starRingEnd ℂ) (G (cis φ)))⁻¹ := by
    intro φ hφ
    rw [S.lower _ (norm_cis _).le, conj_cis, neg_neg]
    rw [cis_im, Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_mem_Icc hφ
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [hup _ (H.mapsTo hφ), hup _ hφ, hG φ hφ]
  · rw [hlow _ (H.mapsTo hφ), hlow _ hφ, hG φ hφ]

/-- The difference of two reflected maps, with the right coefficient, has no pole. -/
private lemma exists_regular_diff {G₁ G₂ : ℂ → ℂ} {z₀ : ℂ} (S₁ : IsHalfSol G₁ z₀)
    (S₂ : IsHalfSol G₂ z₀) :
    ∃ (c : ℂ) (P : ℂ → ℂ), ContinuousOn P (closedBall 0 1) ∧
      DifferentiableOn ℂ P (ball 0 1) ∧
      ∀ z, z ≠ (starRingEnd ℂ) z₀ → P z = reflectMap G₁ z - c * reflectMap G₂ z := by
  set p := (starRingEnd ℂ) z₀ with hp
  obtain ⟨k₁, hk₁, -, he₁⟩ := S₁.exists_pole
  obtain ⟨k₂, hk₂, hk20, he₂⟩ := S₂.exists_pole
  rw [← hp] at hk₁ hk₂ hk20 he₁ he₂
  set c := k₁ p / k₂ p with hc
  set k : ℂ → ℂ := fun z ↦ k₁ z - c * k₂ z with hk
  have hkp : k p = 0 := by
    simp only [hk, hc, div_mul_cancel₀ _ hk20, sub_self]
  set D : ℂ → ℂ := fun z ↦ reflectMap G₁ z - c * reflectMap G₂ z with hD
  set P := Function.update D p (deriv k p) with hP
  have hPD : ∀ z, z ≠ p → P z = D z := fun z hz ↦ Function.update_of_ne hz _ _
  have hPk : P =ᶠ[𝓝 p] dslope k p := by
    have h3 : ∀ᶠ z in 𝓝[≠] p, P z = dslope k p z := by
      filter_upwards [he₁, he₂, self_mem_nhdsWithin] with z hz1 hz2 hzp
      rw [hPD z hzp, dslope_of_ne k hzp, slope_def_field, hkp, sub_zero]
      simp only [hD, hz1.2, hz2.2, hk]
      ring
    rw [eventually_nhdsWithin_iff] at h3
    filter_upwards [h3] with z hz
    by_cases hzp : z = p
    · rw [hzp, hP, Function.update_self, dslope_same]
    · exact hz hzp
  have hPat : DifferentiableAt ℂ P p := by
    have h3 : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ k z := by
      have h4 : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ k z := by
        filter_upwards [he₁, he₂] with z hz1 hz2
        exact hz1.1.sub (hz2.1.const_mul c)
      rw [eventually_nhdsWithin_iff] at h4
      filter_upwards [h4] with z hz
      by_cases hzp : z = p
      · rw [hzp]
        exact hk₁.sub (hk₂.const_mul c)
      · exact hz hzp
    obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1 h3
    have h5 := (differentiableOn_dslope (hWo.mem_nhds hpW)).2
      (fun z hz ↦ (hW z hz).differentiableWithinAt)
    exact (h5.differentiableAt (hWo.mem_nhds hpW)).congr_of_eventuallyEq hPk
  refine ⟨c, P, fun z hz ↦ ?_, fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_, hPD⟩
  · by_cases hzp : z = p
    · rw [hzp]
      exact hPat.continuousAt.continuousWithinAt
    have h3 : ContinuousOn D (closedBall 0 1 \ {p}) :=
      S₁.continuousOn_reflect.sub (continuousOn_const.mul S₂.continuousOn_reflect)
    have h4 : ContinuousWithinAt D (closedBall 0 1) z :=
      continuousWithinAt_sdiff_singleton.1 (h3 z ⟨hz, hzp⟩)
    refine h4.congr_of_eventuallyEq ?_ (hPD z hzp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hzp)] with y hy
    exact hPD y hy
  · by_cases hzp : z = p
    · rwa [hzp]
    have h3 : ball (0 : ℂ) 1 \ {p} ∈ 𝓝 z :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hzp⟩
    refine ((S₁.differentiableOn_reflect.differentiableAt h3).sub
      ((S₂.differentiableOn_reflect.differentiableAt h3).const_mul c)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hzp] with y hy
    exact hPD y hy

/-- The difference of the previous lemma has finite Dirichlet integral. -/
private lemma energy_diff {G₁ G₂ P : ℂ → ℂ} {z₀ c : ℂ} (S₁ : IsHalfSol G₁ z₀)
    (S₂ : IsHalfSol G₂ z₀) (hPd : DifferentiableOn ℂ P (ball 0 1))
    (hPD : ∀ z, z ≠ (starRingEnd ℂ) z₀ → P z = reflectMap G₁ z - c * reflectMap G₂ z) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv P z‖ₑ ^ 2 ≠ ∞ := by
  have hz₀ := S₁.mem
  set r : ℝ := (1 + ‖z₀‖) / 2 with hr'
  have hr : ‖z₀‖ < r := by rw [hr']; linarith [hz₀.1]
  have hr1 : r < 1 := by rw [hr']; linarith [hz₀.1]
  refine lintegral_sq_deriv_ne_top_of_annulus hPd hr1 ?_
  set A := ball (0 : ℂ) 1 \ closedBall 0 r
  have hAm : MeasurableSet A := MeasurableSet.diff measurableSet_ball measurableSet_closedBall
  refine lintegral_sq_deriv_ne_top_of_le hAm (S₁.energy hr) (S₂.energy hr) (A := 1) (B := ‖c‖)
    fun z hz ↦ ?_
  have hzp : z ≠ (starRingEnd ℂ) z₀ := by
    intro h3
    have h4 : r < ‖z‖ := by simpa using hz.2
    rw [h3, RCLike.norm_conj] at h4
    exact (h4.trans hr).false
  have h3 : ball (0 : ℂ) 1 \ {(starRingEnd ℂ) z₀} ∈ 𝓝 z :=
    (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz.1, hzp⟩
  have hPev : P =ᶠ[𝓝 z] fun y ↦ reflectMap G₁ y - c * reflectMap G₂ y := by
    filter_upwards [isOpen_ne.mem_nhds hzp] with y hy
    exact hPD y hy
  have h4 := S₁.differentiableOn_reflect.differentiableAt h3
  have h5 := S₂.differentiableOn_reflect.differentiableAt h3
  rw [hPev.deriv_eq, deriv_fun_sub h4 (h5.const_mul c), deriv_const_mul_field, one_mul,
    ← norm_mul]
  exact norm_sub_le _ _

/-- Two solutions in the half disc coincide. -/
private lemma eqOn_of_isHalfSol (H : IsHalfFold α ℓ m s σ L μ T) {G₁ G₂ : ℂ → ℂ} {z₀ : ℂ}
    (S₁ : IsHalfSol G₁ z₀) (S₂ : IsHalfSol G₂ z₀)
    (hG₁ : ∀ φ ∈ Icc 0 π, G₁ (cis (σ φ)) = G₁ (cis φ))
    (hG₂ : ∀ φ ∈ Icc 0 π, G₂ (cis (σ φ)) = G₂ (cis φ))
    (h1 : G₁ (-1) = 1) (h2 : G₂ (-1) = 1) : EqOn G₁ G₂ closedHalfDisc := by
  have hz₀ := S₁.mem
  set p := (starRingEnd ℂ) z₀ with hp
  have hpn : ‖p‖ < 1 := by rw [hp, RCLike.norm_conj]; exact hz₀.1
  have hpim : p.im < 0 := by simpa [hp] using hz₀.2
  obtain ⟨c, P, hPc, hPd, hPD⟩ := exists_regular_diff S₁ S₂
  rw [← hp] at hPD
  have hPE := energy_diff S₁ S₂ hPd hPD
  have hinv : ∀ θ, P (cis (σ θ)) = P (cis θ) := by
    obtain ⟨u1, l1⟩ := reflect_fold H S₁ hG₁
    obtain ⟨u2, l2⟩ := reflect_fold H S₂ hG₂
    have hcis : ∀ θ, P (cis θ) = reflectMap G₁ (cis θ) - c * reflectMap G₂ (cis θ) :=
      fun θ ↦ hPD _ fun h3 ↦ hpn.ne (by rw [← h3, norm_cis])
    refine H.invariant_of_half (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
    · simp only [hcis, u1 φ hφ, u2 φ hφ]
    · simp only [hcis, l1 φ hφ, l2 φ hφ]
  have hconst := H.isFold.eq_of_invariant hPc hPd hPE hinv
  have hz₀p : z₀ ≠ p := fun h3 ↦ by
    have h4 := hz₀.2
    rw [h3] at h4
    exact (h4.trans hpim).false
  have hP0 : P 0 = 0 := by
    rw [← hconst z₀ (mem_closedBall_zero_iff.2 hz₀.1.le), hPD _ hz₀p]
    simp only [IsHalfSol.upper hz₀.2.le, S₁.zero, S₂.zero, mul_zero, sub_zero]
  have hDzero : ∀ z ∈ closedHalfDisc, G₁ z = c * G₂ z := by
    intro z hz
    have hzp : z ≠ p := fun h3 ↦ by
      have h4 := hz.2
      rw [h3] at h4
      exact (h4.trans_lt hpim).false
    have h3 := hconst z (mem_closedBall_zero_iff.2 hz.1)
    rw [hP0, hPD _ hzp] at h3
    simp only [IsHalfSol.upper hz.2] at h3
    exact sub_eq_zero.1 h3
  have hc1 : c = 1 := by
    have h3 := hDzero _ neg_one_mem_halfDisc
    rwa [h1, h2, mul_one, eq_comm] at h3
  intro z hz
  rw [hDzero z hz, hc1, one_mul]

/-! ### The theorems -/

/-- **Lemma 3.1, corrected**: existence. -/
theorem exists_isDiscWelding (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m < 2 * π) (α : ℝ) : ∃ f, IsDiscWelding α ℓ m s f :=
  let ⟨f, hf, _⟩ := exists_solution hs hL hℓm α
  ⟨f, hf⟩

/-- **Lemma 3.1, corrected**: uniqueness. -/
theorem IsDiscWelding.eqOn (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m < 2 * π) {f g : ℂ → ℂ} (hf : IsDiscWelding α ℓ m s f)
    (hg : IsDiscWelding α ℓ m s g) : EqOn f g (closedBall 0 1) := by
  obtain ⟨σ, L, μ, T, H⟩ := exists_isHalfFold hs hL hℓm α
  obtain ⟨E, hE⟩ := exists_isHalfInv μ H.pos
  have hglue : ∀ {u : ℂ → ℂ}, IsDiscWelding α ℓ m s u → ∀ φ ∈ Icc 0 π,
      u (halfDiscMap μ T (cis (σ φ))) = u (halfDiscMap μ T (cis φ)) := fun hu ↦
    (H.glue_iff _).1 hu.glue
  have hend : ∀ {u : ℂ → ℂ}, IsDiscWelding α ℓ m s u → u (halfDiscMap μ T (-1)) = 1 := by
    intro u hu
    rw [H.map_neg_one, hu.map_end]
  have h := eqOn_of_isHalfSol H (isHalfSol H hE hf) (isHalfSol H hE hg) (hglue hf) (hglue hg)
    (hend hf) (hend hg)
  intro z hz
  have h1 := h (hE.closed hz)
  simp only [hE.right z hz] at h1
  exact h1

/-- The image of the arcs is a simple arc: `x ↦ f (cis (α + x))` is injective on `[0, ℓ]`. -/
theorem IsDiscWelding.injOn_arc (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m < 2 * π) {f : ℂ → ℂ} (hf : IsDiscWelding α ℓ m s f) :
    InjOn (fun x ↦ f (cis (α + x))) (Icc 0 ℓ) := by
  obtain ⟨g, hg, h1, -⟩ := exists_solution hs hL hℓm α
  have he := hg.eqOn hs hL hℓm hf
  exact h1.congr fun x _ ↦ he ((cis_mem_closedBall_sdiff _).1)

/-- The map is injective on the rest of the circle. -/
theorem IsDiscWelding.injOn_rest (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) {f : ℂ → ℂ}
    (hf : IsDiscWelding α ℓ m s f) :
    InjOn (fun θ ↦ f (cis θ)) (Ico (α + ℓ) (α + 2 * π - m)) := by
  obtain ⟨g, hg, -, h1, -⟩ := exists_solution hs hL hℓm α
  have he := hg.eqOn hs hL hℓm hf
  exact h1.congr fun x _ ↦ he ((cis_mem_closedBall_sdiff _).1)

/-- The arc is in the open disc, except its end point `1`. -/
theorem IsDiscWelding.norm_lt_one (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) {f : ℂ → ℂ}
    (hf : IsDiscWelding α ℓ m s f) {x : ℝ} (hx : x ∈ Ico 0 ℓ) : ‖f (cis (α + x))‖ < 1 := by
  obtain ⟨g, hg, -, -, h1, -⟩ := exists_solution hs hL hℓm α
  rw [← hg.eqOn hs hL hℓm hf ((cis_mem_closedBall_sdiff _).1)]
  exact h1 x hx

/-- The map is onto the complement of the arc in the disc. -/
theorem IsDiscWelding.image_ball (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) {f : ℂ → ℂ}
    (hf : IsDiscWelding α ℓ m s f) :
    f '' ball 0 1 = ball 0 1 \ (fun x ↦ f (cis (α + x))) '' Icc 0 ℓ := by
  obtain ⟨g, hg, -, -, -, h1⟩ := exists_solution hs hL hℓm α
  have he := hg.eqOn hs hL hℓm hf
  have h2 : g '' ball 0 1 = f '' ball 0 1 := (he.mono ball_subset_closedBall).image_eq
  have h3 : (fun x ↦ g (cis (α + x))) '' Icc 0 ℓ = (fun x ↦ f (cis (α + x))) '' Icc 0 ℓ :=
    image_congr fun x _ ↦ he ((cis_mem_closedBall_sdiff _).1)
  rwa [h2, h3] at h1

end PolyaTchebotarev
