/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Laurent splitting on an annulus

A function holomorphic in an annulus `t₀ < |z| < 1` is the sum of a function holomorphic in a disc
and a function holomorphic outside a smaller disc (`exists_laurent_splitting`). The second one is
written `H (z⁻¹) / z`, and `z * conj (H (conj z))` is then a holomorphic function near the closed
disc that equals the conjugate of the second summand on the unit circle. This is step 1 of
`blueprint/M10_Variation.md`, the first step of the proof that the first variation of the capacity
vanishes.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The integral of a continuous function times `(1 - ζ w)⁻¹` along a circle of radius `r` depends
holomorphically on `w`, for `‖w‖ < r⁻¹`. -/
theorem differentiableOn_circleIntegral_div_one_sub_mul {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hΦ : ContinuousOn Φ (sphere 0 r)) :
    DifferentiableOn ℂ (fun w ↦ ∮ ζ in C(0, r), Φ ζ / (1 - ζ * w)) (ball 0 r⁻¹) := by
  intro w hw
  have hw' : ‖w‖ < r⁻¹ := mem_ball_zero_iff.1 hw
  obtain ⟨s, hws, hsr⟩ := exists_between hw'
  have hrs : 0 < 1 - r * s := by
    have := mul_lt_mul_of_pos_left hsr hr
    rw [mul_inv_cancel₀ hr.ne'] at this
    linarith
  have hΦc : Continuous fun θ ↦ Φ (circleMap 0 r θ) :=
    hΦ.comp_continuous (continuous_circleMap 0 r) fun θ ↦ circleMap_mem_sphere 0 hr.le θ
  have hne : ∀ (θ : ℝ), ∀ v ∈ ball (0 : ℂ) s,
      1 - r * s ≤ ‖1 - circleMap 0 r θ * v‖ := by
    intro θ v hv
    have h1 : ‖circleMap 0 r θ * v‖ ≤ r * s := by
      rw [norm_mul, norm_circleMap_zero, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hv).le hr.le
    have h2 := norm_sub_norm_le (1 : ℂ) (circleMap 0 r θ * v)
    rw [norm_one] at h2
    linarith
  have hne0 : ∀ (θ : ℝ), ∀ v ∈ ball (0 : ℂ) s, 1 - circleMap 0 r θ * v ≠ 0 :=
    fun θ v hv ↦ norm_pos_iff.1 (hrs.trans_le (hne θ v hv))
  have key : AnalyticOnNhd ℂ (fun v ↦ ∫ θ in Ioc 0 (2 * π),
      deriv (circleMap 0 r) θ • (Φ (circleMap 0 r θ) / (1 - circleMap 0 r θ * v))) (ball 0 s) := by
    refine TauCeti.analyticOnNhd_integral_of_dominated isOpen_ball (fun v hv ↦ ?_)
      (fun v hv ↦ ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((continuous_circleMap 0 r).mul_const _).mul
        (hΦc.div (by fun_prop) fun θ ↦ hne0 θ v hv)
    · refine ⟨ball 0 s, isOpen_ball.mem_nhds hv,
        fun θ ↦ r * (‖Φ (circleMap 0 r θ)‖ / (1 - r * s)), ?_, ?_⟩
      · exact Continuous.integrableOn_Ioc (continuous_const.mul (hΦc.norm.div_const _))
      · refine Eventually.of_forall fun θ v hv ↦ ?_
        rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
          abs_of_pos hr, norm_div]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (norm_nonneg _) hrs (hne θ v hv)) hr.le
    · refine Eventually.of_forall fun θ ↦ ?_
      exact ((differentiableOn_const _).div
        ((differentiableOn_const _).sub (differentiableOn_id.const_mul _))
        (hne0 θ)).const_smul (deriv (circleMap 0 r) θ)
  have := (key w (mem_ball_zero_iff.2 hws)).differentiableAt
  refine DifferentiableAt.differentiableWithinAt ?_
  simpa only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] using this

/-- The integrals of a holomorphic function along two concentric circles are equal if the annulus
between them lies in the domain. -/
theorem circleIntegral_eq_of_differentiableOn_annulus {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ U) :
    (∮ z in C(0, b), f z) = ∮ z in C(0, a), f z := by
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable ha hab
    countable_empty (hf.continuousOn.mono hsub) fun w hw ↦ ?_
  exact hf.differentiableAt (hU.mem_nhds (hsub ⟨ball_subset_closedBall hw.1.1,
    fun h ↦ hw.1.2 (ball_subset_closedBall h)⟩))

/-- The Cauchy integral formula in an annulus: `Φ z` is the difference of the Cauchy integrals on
the outer and the inner circle. -/
private lemma eq_circleIntegral_sub_circleIntegral {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΦ : DifferentiableOn ℂ Φ U) {r' r : ℝ} (hr' : 0 < r')
    (hsub : closedBall (0 : ℂ) r \ ball 0 r' ⊆ U) {z : ℂ} (hz1 : r' < ‖z‖) (hz2 : ‖z‖ < r) :
    Φ z = (2 * π * I)⁻¹ * ((∮ ζ in C(0, r), (ζ - z)⁻¹ • Φ ζ)
      - ∮ ζ in C(0, r'), (ζ - z)⁻¹ • Φ ζ) := by
  have hr : 0 < r := (hr'.trans hz1).trans hz2
  have hrr : r' ≤ r := (hz1.trans hz2).le
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hzU : z ∈ U := hsub ⟨mem_closedBall_zero_iff.2 hz2.le,
    fun h ↦ hz1.not_gt (mem_ball_zero_iff.1 h)⟩
  have hsph : ∀ s, r' ≤ s → s ≤ r → sphere (0 : ℂ) s ⊆ U := by
    intro s hs hsr w hw
    rw [mem_sphere_zero_iff_norm] at hw
    refine hsub ⟨mem_closedBall_zero_iff.2 (hw.le.trans hsr), fun h ↦ ?_⟩
    rw [mem_ball_zero_iff, hw] at h
    exact h.not_ge hs
  have hΦr : ContinuousOn Φ (sphere 0 r) := hΦ.continuousOn.mono (hsph r hrr le_rfl)
  have hΦr' : ContinuousOn Φ (sphere 0 r') := hΦ.continuousOn.mono (hsph r' le_rfl hrr)
  have hg : DifferentiableOn ℂ (dslope Φ z) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hzU)).2 hΦ
  have heq : (∮ ζ in C(0, r), dslope Φ z ζ) = ∮ ζ in C(0, r'), dslope Φ z ζ :=
    circleIntegral_eq_of_differentiableOn_annulus hU hg hr' hrr hsub
  have hsplit : ∀ s, 0 < s → s ≠ ‖z‖ → ContinuousOn Φ (sphere 0 s) →
      (∮ ζ in C(0, s), dslope Φ z ζ) =
        (∮ ζ in C(0, s), (ζ - z)⁻¹ • Φ ζ) - (∮ ζ in C(0, s), (ζ - z)⁻¹) * Φ z := by
    intro s hs hsz hc
    have hne : ∀ ζ ∈ sphere (0 : ℂ) s, ζ - z ≠ 0 := by
      intro ζ hζ h
      rw [sub_eq_zero] at h
      rw [mem_sphere_zero_iff_norm, h] at hζ
      exact hsz hζ.symm
    have hci : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹) (sphere (0 : ℂ) s) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne
    have e1 : EqOn (dslope Φ z) (fun ζ ↦ (ζ - z)⁻¹ • Φ ζ - (ζ - z)⁻¹ * Φ z) (sphere 0 s) := by
      intro ζ hζ
      have : ζ ≠ z := sub_ne_zero.1 (hne ζ hζ)
      simp only [dslope_of_ne _ this, slope_def_module, smul_eq_mul]
      ring
    rw [circleIntegral.integral_congr hs.le e1, circleIntegral.integral_sub
      ((show ContinuousOn (fun ζ ↦ (ζ - z)⁻¹ • Φ ζ) (sphere 0 s) from
        hci.smul hc).circleIntegrable hs.le)
      ((show ContinuousOn (fun ζ ↦ (ζ - z)⁻¹ * Φ z) (sphere 0 s) from
        hci.mul continuousOn_const).circleIntegrable hs.le)]
    congr 1
    exact circleIntegral.integral_smul_const (fun ζ ↦ (ζ - z)⁻¹) (Φ z) 0 s
  rw [hsplit r hr hz2.ne' hΦr, hsplit r' hr' hz1.ne hΦr',
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hz2)] at heq
  have hout : (∮ ζ in C(0, r'), (ζ - z)⁻¹) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hr'.le ?_
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr'.ne']
    intro w hw
    have : w - z ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact hz1.not_ge (mem_closedBall_zero_iff.1 hw)
    exact ((differentiableAt_id.sub_const z).inv this).differentiableWithinAt
  rw [hout, zero_mul, sub_zero] at heq
  rw [← heq, sub_sub_cancel, inv_mul_cancel_left₀ h2pi]

/-- The function `w ↦ (2πi)⁻¹ ∮ Φ ζ / (1 - ζ w)` of the splitting, at `w = z⁻¹`, is the
negative of the Cauchy integral on the inner circle. -/
private lemma circleIntegral_div_one_sub_mul_inv_div {Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r < ‖z‖) :
    ((2 * π * I)⁻¹ * ∮ ζ in C(0, r), Φ ζ / (1 - ζ * z⁻¹)) / z
      = -((2 * π * I)⁻¹ * ∮ ζ in C(0, r), (ζ - z)⁻¹ • Φ ζ) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hr.trans hz)
  have e2 : EqOn (fun ζ ↦ Φ ζ / (1 - ζ * z⁻¹)) (fun ζ ↦ (-z) • ((ζ - z)⁻¹ • Φ ζ))
      (sphere 0 r) := by
    intro ζ hζ
    have hne : ζ - z ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      exact hz.ne (mem_sphere_zero_iff_norm.1 hζ).symm
    have hne' : z - ζ ≠ 0 := by
      rw [sub_ne_zero]
      exact (sub_ne_zero.1 hne).symm
    have e3 : 1 - ζ * z⁻¹ = (z - ζ) / z := by field_simp
    simp only [smul_eq_mul, e3]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr.le e2, circleIntegral.integral_smul, smul_eq_mul]
  field_simp

/-- **Laurent splitting.** A function holomorphic in the annulus `t₀ < ‖z‖ < 1` splits, in a
smaller annulus `r' < ‖z‖ < r`, as `P + Q`, with `P` holomorphic in `‖z‖ < r` and `Q` holomorphic in
`r' < ‖z‖`. The function `Qs` is holomorphic in `‖z‖ < r'⁻¹`, vanishes at `0` and is the conjugate
of `Q` on the unit circle. The value `P 0` is the mean of `Φ` on the circle of radius `r`. -/
theorem exists_laurent_splitting {Φ : ℂ → ℂ} {t₀ r' r : ℝ} (ht₀ : 0 < t₀) (h1 : t₀ < r')
    (h2 : r' < r) (h3 : r < 1)
    (hΦ : DifferentiableOn ℂ Φ {z | t₀ < ‖z‖ ∧ ‖z‖ < 1}) :
    ∃ P Q Qs : ℂ → ℂ, DifferentiableOn ℂ P (ball 0 r) ∧ DifferentiableOn ℂ Q {z | r' < ‖z‖} ∧
      DifferentiableOn ℂ Qs (ball 0 r'⁻¹) ∧ Qs 0 = 0 ∧
      (∀ z, r' < ‖z‖ → ‖z‖ < r → Φ z = P z + Q z) ∧
      (∀ z, ‖z‖ = 1 → Qs z = conj (Q z)) ∧
      P 0 = (2 * π * I)⁻¹ * ∮ z in C(0, r), Φ z / z := by
  have hr' : 0 < r' := ht₀.trans h1
  have hr : 0 < r := hr'.trans h2
  set A : Set ℂ := {z | t₀ < ‖z‖ ∧ ‖z‖ < 1}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : ∀ s, t₀ < s → s < 1 → sphere (0 : ℂ) s ⊆ A := by
    intro s hs hs1 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ hs, hz ▸ hs1⟩
  have hΦr : ContinuousOn Φ (sphere 0 r) :=
    hΦ.continuousOn.mono (hsub r (h1.trans h2) h3)
  have hΦr' : ContinuousOn Φ (sphere 0 r') := hΦ.continuousOn.mono (hsub r' h1 (h2.trans h3))
  set H : ℂ → ℂ := fun w ↦ (2 * π * I)⁻¹ * ∮ ζ in C(0, r'), Φ ζ / (1 - ζ * w)
  have hHd : DifferentiableOn ℂ H (ball 0 r'⁻¹) :=
    (differentiableOn_circleIntegral_div_one_sub_mul hr' hΦr').const_mul _
  set P : ℂ → ℂ := fun z ↦ (2 * π * I)⁻¹ * ∮ ζ in C(0, r), (ζ - z)⁻¹ • Φ ζ with hP
  refine ⟨P, fun z ↦ H z⁻¹ / z, fun z ↦ z * conj (H (conj z)), ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · have hci : CircleIntegrable Φ 0 ((⟨r, hr.le⟩ : ℝ≥0) : ℝ) := hΦr.circleIntegrable hr.le
    have hr0 : (0 : ℝ≥0) < ⟨r, hr.le⟩ := hr
    have := (hasFPowerSeriesOn_cauchy_integral hci hr0).differentiableOn
    refine this.mono fun z hz ↦ ?_
    have h : edist z 0 < ENNReal.ofReal r := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hz
    exact h.trans_eq (ENNReal.ofReal_eq_coe_nnreal hr.le)
  · intro z (hz : r' < ‖z‖)
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hr'.trans hz)
    have hzi : z⁻¹ ∈ ball (0 : ℂ) r'⁻¹ := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_strictAnti₀ hr' hz
    exact ((DifferentiableAt.comp z (hHd.differentiableAt (isOpen_ball.mem_nhds hzi))
      (differentiableAt_inv hz0)).div differentiableAt_id hz0).differentiableWithinAt
  · intro z hz
    have hzc : conj z ∈ ball (0 : ℂ) r'⁻¹ := by
      rw [mem_ball_zero_iff, RCLike.norm_conj]
      exact mem_ball_zero_iff.1 hz
    have := (hHd.differentiableAt (isOpen_ball.mem_nhds hzc)).conj_conj
    rw [conj_conj] at this
    exact (differentiableAt_id.mul this).differentiableWithinAt
  · intro z hz1 hz2
    have hann : closedBall (0 : ℂ) r \ ball 0 r' ⊆ A := by
      rintro w ⟨hw1, hw2⟩
      rw [mem_closedBall_zero_iff] at hw1
      rw [mem_ball_zero_iff, not_lt] at hw2
      exact ⟨h1.trans_le hw2, hw1.trans_lt h3⟩
    change Φ z = P z + H z⁻¹ / z
    rw [eq_circleIntegral_sub_circleIntegral hAo hΦ hr' hann hz1 hz2,
      show H z⁻¹ / z = _ from circleIntegral_div_one_sub_mul_inv_div hr' hz1, hP]
    ring
  · intro z hz
    have hzi : z⁻¹ = conj z := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
      simp
    change z * conj (H (conj z)) = conj (H z⁻¹ / z)
    rw [map_div₀, ← hzi, div_inv_eq_mul, mul_comm]
  · simp only [hP, sub_zero, smul_eq_mul, div_eq_inv_mul]

end PolyaTchebotarev
