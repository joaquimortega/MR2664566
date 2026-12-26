/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Complex.Polar
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.MeasureTheory.Integral.MeanInequalities
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A half strip whose sides are identified by `x ~ x / 2`

The estimate behind the counterexamples to Lemmas 3.1 and 3.2. Let `k` be holomorphic and injective
in the half strip `{x + iθ | x < x₀, 0 < θ < π}` and continuous up to its sides, with
`k (x + iπ) = k (x / 2)`, and let `k x → a` as `x → -∞`. Then `k = a` on `[x₀, x₀ / 2]`
(`eq_of_strip_identification`): the end of the strip is not one point of the glued surface.

* `capFun a δ`: smooth functions with value `1` at `a`, that tend to `0` off `a`, and whose
  Dirichlet integral tends to `0` with `δ` (`lintegral_enorm_fderiv_capFun_sq_le`).
* `lintegral_sides_le`: the oscillation between the two sides, with the weight `1 / |x|`, is bounded
  by the Dirichlet integral. The weight `dx / |x|` is invariant under `x ↦ x / 2`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

public noncomputable section

namespace PolyaTchebotarev

/-! ### The test functions -/

/-- The profile of `capFun`, as a function of the square of the distance. -/
private def capProfile (δ s : ℝ) : ℝ := Real.log (1 + (s + δ)⁻¹) / Real.log (1 + δ⁻¹)

/-- The function `log (1 + 1 / (|z - a|² + δ)) / log (1 + 1 / δ)`. -/
private def capFun (a : ℂ) (δ : ℝ) (z : ℂ) : ℝ := capProfile δ (‖z - a‖ ^ 2)

/-- The normalizing logarithm of `capFun` is positive. -/
private lemma log_pos_of_pos {δ : ℝ} (hδ : 0 < δ) : 0 < Real.log (1 + δ⁻¹) :=
  Real.log_pos (by linarith [inv_pos.2 hδ])

/-- The derivative of the profile of `capFun`. -/
private lemma hasDerivAt_capProfile {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    HasDerivAt (capProfile δ)
      (-((s + δ) * (s + δ + 1) * Real.log (1 + δ⁻¹))⁻¹) s := by
  have h0 : 0 < s + δ := by linarith
  have h1 : HasDerivAt (fun x ↦ 1 + (x + δ)⁻¹) (-1 / (s + δ) ^ 2) s :=
    (((hasDerivAt_id s).add_const δ).inv h0.ne').const_add 1
  have h2 : 0 < 1 + (s + δ)⁻¹ := by positivity
  refine ((h1.log h2.ne').div_const (Real.log (1 + δ⁻¹))).congr_deriv ?_
  field_simp

/-- `capFun a δ` is `1` at `a`. -/
private lemma capFun_self (a : ℂ) {δ : ℝ} (hδ : 0 < δ) : capFun a δ a = 1 := by
  simp [capFun, capProfile, (log_pos_of_pos hδ).ne']

/-- `capFun` is nonnegative. -/
private lemma capFun_nonneg (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 ≤ capFun a δ z := by
  refine div_nonneg (Real.log_nonneg ?_) (log_pos_of_pos hδ).le
  have : 0 ≤ (‖z - a‖ ^ 2 + δ)⁻¹ := by positivity
  linarith

/-- `capFun` is at most `1`. -/
private lemma capFun_le_one (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : capFun a δ z ≤ 1 := by
  refine (div_le_one (log_pos_of_pos hδ)).2 (Real.log_le_log (by positivity) ?_)
  gcongr
  exact le_add_of_nonneg_left (by positivity)

/-- The normalizing logarithm of `capFun` tends to infinity with `1 / δ`. -/
private lemma tendsto_log_one_add_inv {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) : Tendsto (fun n ↦ Real.log (1 + (δ n)⁻¹)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hδ⟩)))

/-- Off the point `a` the functions `capFun a δ` tend to `0`. -/
private lemma tendsto_capFun {a z : ℂ} (hz : z ≠ a) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) : Tendsto (fun n ↦ capFun a (δ n) z) atTop (𝓝 0) := by
  have h0 : 0 < ‖z - a‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hz)
    positivity
  refine squeeze_zero (g := fun n ↦ Real.log (1 + (‖z - a‖ ^ 2)⁻¹) / Real.log (1 + (δ n)⁻¹))
    (fun n ↦ capFun_nonneg a (hδ n) z) (fun n ↦ ?_)
    ((tendsto_log_one_add_inv hδ hlim).const_div_atTop _)
  have h1 := log_pos_of_pos (hδ n)
  have h2 := hδ n
  unfold capFun capProfile
  gcongr
  linarith

/-- The differential of `capFun`. -/
private lemma hasFDerivAt_capFun (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    HasFDerivAt (capFun a δ)
      (-((‖z - a‖ ^ 2 + δ) * (‖z - a‖ ^ 2 + δ + 1) * Real.log (1 + δ⁻¹))⁻¹ •
        (2 • (innerSL ℝ (z - a)))) z := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w - a‖ ^ 2) (2 • (innerSL ℝ (z - a))) z := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq
  exact (hasDerivAt_capProfile hδ (by positivity)).comp_hasFDerivAt z h1

/-- `capFun` is continuously differentiable. -/
private lemma continuous_fderiv_capFun (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fderiv ℝ (capFun a δ)) := by
  have h : fderiv ℝ (capFun a δ) = fun z ↦
      (-((‖z - a‖ ^ 2 + δ) * (‖z - a‖ ^ 2 + δ + 1) * Real.log (1 + δ⁻¹))⁻¹ : ℝ) •
        (2 • (innerSL ℝ (z - a))) := funext fun z ↦ (hasFDerivAt_capFun a hδ z).fderiv
  rw [h]
  have h3 := log_pos_of_pos hδ
  have h1 : Continuous fun z : ℂ ↦
      (‖z - a‖ ^ 2 + δ) * (‖z - a‖ ^ 2 + δ + 1) * Real.log (1 + δ⁻¹) := by fun_prop
  have h2 : Continuous fun z : ℂ ↦ (2 : ℕ) • innerSL ℝ (z - a) :=
    ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).const_smul 2
  exact ((h1.inv₀ fun z ↦ by positivity).neg).smul h2

/-- A radial bound for the square of the gradient of `capFun`. -/
private lemma enorm_fderiv_capFun_sq_le (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖fderiv ℝ (capFun a δ) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 / Real.log (1 + δ⁻¹) ^ 2 *
        ((‖z - a‖ ^ 2 + δ) * (‖z - a‖ ^ 2 + δ + 1))⁻¹) := by
  have h3 := log_pos_of_pos hδ
  rw [(hasFDerivAt_capFun a hδ z).fderiv, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set r := ‖z - a‖ with hr
  have h4 : ‖(2 : ℕ) • innerSL ℝ (z - a)‖ ≤ 2 * r := by
    refine (norm_nsmul_le).trans (le_of_eq ?_)
    rw [innerSL_apply_norm, hr, Nat.cast_ofNat]
  rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity), mul_pow]
  have h5 : ‖(2 : ℕ) • innerSL ℝ (z - a)‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
  set L := Real.log (1 + δ⁻¹)
  have h6 : r ^ 2 ≤ (r ^ 2 + δ) * (r ^ 2 + δ + 1) := by nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
  have hA : 0 < (r ^ 2 + δ) * (r ^ 2 + δ + 1) := by positivity
  set A := (r ^ 2 + δ) * (r ^ 2 + δ + 1)
  have : ((A * L)⁻¹) ^ 2 * (2 * r) ^ 2 = 4 / L ^ 2 * A⁻¹ * (r ^ 2 / A) := by
    field_simp
    ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hA).2 h6)

/-- The integral of `1 / ((s + δ) (s + δ + 1))` over `(0, ∞)` is `log (1 + 1 / δ)`. -/
private lemma lintegral_profile {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (((s + δ) * (s + δ + 1))⁻¹) =
      ENNReal.ofReal (Real.log (1 + δ⁻¹)) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ -Real.log (1 + (x + δ)⁻¹))
      (((s + δ) * (s + δ + 1))⁻¹) s := by
    intro s hs
    have h0 : 0 < s + δ := by linarith [mem_Ici.1 hs]
    have h1 : HasDerivAt (fun x ↦ 1 + (x + δ)⁻¹) (-1 / (s + δ) ^ 2) s :=
      (((hasDerivAt_id s).add_const δ).inv h0.ne').const_add 1
    refine ((h1.log (by positivity)).neg).congr_deriv ?_
    field_simp
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ ((s + δ) * (s + δ + 1))⁻¹ := fun s hs ↦ by
    have : 0 < s := hs
    positivity
  have hlim : Tendsto (fun x ↦ -Real.log (1 + (x + δ)⁻¹)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + (x + δ)⁻¹) atTop (𝓝 (1 + 0)) :=
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ δ tendsto_id)).const_add 1
    rw [add_zero] at h1
    simpa using (h1.log one_ne_zero).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono hpos),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  simp

/-- The Dirichlet integral of `capFun a δ` tends to `0` with `δ`. -/
private lemma lintegral_enorm_fderiv_capFun_sq_le (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z, ‖fderiv ℝ (capFun a δ) z‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * π / Real.log (1 + δ⁻¹)) := by
  have h3 := log_pos_of_pos hδ
  set L := Real.log (1 + δ⁻¹) with hL
  set f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (4 / L ^ 2 * ((s + δ) * (s + δ + 1))⁻¹) 
  have hfm : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Measurable.const_mul ?_ _)
    exact ((measurable_id.add_const δ).mul ((measurable_id.add_const δ).add_const 1)).inv
  calc ∫⁻ z, ‖fderiv ℝ (capFun a δ) z‖ₑ ^ 2 ≤ ∫⁻ z : ℂ, f (‖z - a‖ ^ 2) :=
        lintegral_mono fun z ↦ enorm_fderiv_capFun_sq_le a hδ z
    _ = ENNReal.ofReal π * ∫⁻ s in Ioi (0 : ℝ), f s :=
        AnalysisToolkit.lintegral_comp_norm_sub_sq a hfm
    _ = ENNReal.ofReal π * (ENNReal.ofReal (4 / L ^ 2) * ENNReal.ofReal L) := by
        congr 1
        rw [hL, ← lintegral_profile hδ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun s ↦ ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (4 * π / L) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Real.pi_pos.le]
        congr 1
        field_simp

/-! ### The two sides of the strip -/

/-- The difference of the values of `φ ∘ k` at the ends of a vertical segment is at most the
integral of the gradient. -/
private lemma enorm_sub_le_vertical {k : ℂ → ℂ} {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ) {x : ℝ}
    (hc : ContinuousOn (fun θ : ℝ ↦ k (x + θ * I)) (Icc 0 π))
    (hd : ∀ θ ∈ Ioo (0 : ℝ) π, DifferentiableAt ℂ k (x + θ * I)) :
    ‖φ (k (x + π * I)) - φ (k x)‖ₑ ≤
      ∫⁻ θ in Ioo (0 : ℝ) π, ‖fderiv ℝ φ (k (x + θ * I))‖ₑ * ‖deriv k (x + θ * I)‖ₑ := by
  set u : ℝ → ℝ := fun θ ↦ φ (k (x + θ * I))
  set B := ∫⁻ θ in Ioo (0 : ℝ) π, ‖fderiv ℝ φ (k (x + θ * I))‖ₑ * ‖deriv k (x + θ * I)‖ₑ
  rcases eq_or_ne B ∞ with htop | htop
  · exact htop ▸ le_top
  have huc : ContinuousOn u (Icc 0 π) := hφ.continuous.comp_continuousOn hc
  have hder : ∀ θ ∈ Ioo (0 : ℝ) π, HasDerivAt u
      (fderiv ℝ φ (k (x + θ * I)) (deriv k (x + θ * I) * I)) θ := by
    intro θ hθ
    have h1 : HasDerivAt (fun t : ℝ ↦ (x + t * I : ℂ)) I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (x : ℂ)
    have h2 : HasDerivAt (fun t : ℝ ↦ k (x + t * I)) (deriv k (x + θ * I) * I) θ :=
      (hd θ hθ).hasDerivAt.comp_of_eq θ h1 rfl
    exact (hφ _).hasFDerivAt.comp_hasDerivAt θ h2
  have hle : ∀ θ ∈ Ioo (0 : ℝ) π, ‖deriv u θ‖ₑ ≤
      ‖fderiv ℝ φ (k (x + θ * I))‖ₑ * ‖deriv k (x + θ * I)‖ₑ := by
    intro θ hθ
    rw [(hder θ hθ).deriv]
    refine (ContinuousLinearMap.le_opENorm _ _).trans (le_of_eq ?_)
    rw [eNorm_mul, ← ofReal_norm I, norm_I, ENNReal.ofReal_one, mul_one]
  have hint : IntegrableOn (deriv u) (Ioo 0 π) :=
    ⟨(measurable_deriv u).aestronglyMeasurable,
      (setLIntegral_mono' measurableSet_Ioo hle).trans_lt (lt_top_iff_ne_top.2 htop)⟩
  have hint' : IntervalIntegrable (deriv u) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2 hint
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le huc
    (fun θ hθ ↦ (hder θ hθ).differentiableAt.hasDerivAt) hint'
  have h0 : φ (k (x + π * I)) - φ (k x) = u π - u 0 := by simp [u]
  rw [h0, ← hFTC, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' measurableSet_Ioo hle)

/-- The half strip `x < x₀`, `0 < θ < π`. -/
private def strip (x₀ : ℝ) : Set ℂ := Iio x₀ ×ℂ Ioo 0 π

/-- The half strip is open. -/
private lemma isOpen_strip (x₀ : ℝ) : IsOpen (strip x₀) := isOpen_Iio.reProdIm isOpen_Ioo

/-- The half strip is measurable. -/
private lemma measurableSet_strip (x₀ : ℝ) : MeasurableSet (strip x₀) :=
  (isOpen_strip x₀).measurableSet

/-- Fubini's theorem on the strip. -/
private lemma lintegral_strip {x₀ : ℝ} {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Iio x₀, ∫⁻ θ in Ioo (0 : ℝ) π, g (x + θ * I) = ∫⁻ w in strip x₀, g w := by
  have h := (measurePreserving_measurableEquivRealProd_reProdIm (measurableSet_Iio (a := x₀))
    (measurableSet_Ioo (a := (0 : ℝ)) (b := π))).symm.lintegral_comp hg
  have hm : Measurable fun q : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm q) :=
    hg.comp (Complex.measurableEquivRealProd.symm).measurable
  rw [strip, ← h, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_congr fun θ ↦ ?_
  simp [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

/-- The integral of `1 / x²` over the strip. -/
private lemma lintegral_strip_inv_sq {x₀ : ℝ} (hx₀ : x₀ < 0) :
    ∫⁻ w in strip x₀, ENNReal.ofReal ((-w.re)⁻¹) ^ 2 = ENNReal.ofReal (π / -x₀) := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((-x)⁻¹) ^ 2 :=
    (ENNReal.measurable_ofReal.comp measurable_neg.inv).pow_const 2
  rw [strip, setLIntegral_reProdIm_comp_re _ _ hm, Real.volume_Ioo, sub_zero]
  have h1 : ∫⁻ x in Iio x₀, ENNReal.ofReal ((-x)⁻¹) ^ 2 = ENNReal.ofReal ((-x₀)⁻¹) := by
    have hd : ∀ x ∈ Ici (-x₀), HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((x⁻¹) ^ 2) x := by
      intro x hx
      have h0 : 0 < x := by linarith [mem_Ici.1 hx]
      refine (hasDerivAt_inv h0.ne').neg.congr_deriv ?_
      rw [neg_neg, inv_pow]
    have hlim : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have hpos : ∀ x ∈ Ioi (-x₀), 0 ≤ (x⁻¹) ^ 2 := fun x _ ↦ by positivity
    have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim
    rw [sub_neg_eq_add, zero_add] at h2
    have hF : Measurable fun y : ℝ ↦ ENNReal.ofReal y⁻¹ ^ 2 :=
      (ENNReal.measurable_ofReal.comp measurable_inv).pow_const 2
    have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Ioi (a := -x₀)) hF
    rw [neg_preimage, neg_Ioi, neg_neg] at h3
    rw [h3, ← h2, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim) (Eventually.of_forall fun x ↦ by positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h0 : 0 < x := by linarith [mem_Ioi.1 hx]
    exact (ENNReal.ofReal_pow (by positivity) 2).symm
  rw [h1, ← ENNReal.ofReal_mul Real.pi_pos.le, div_eq_mul_inv]

/-- The oscillation of `φ ∘ k` between the sides of the strip, with the weight `1 / |x|`. -/
private lemma lintegral_sides_le {k : ℂ → ℂ} {x₀ : ℝ} (hx₀ : x₀ < 0)
    (hc : ContinuousOn k {w | w.re < x₀ ∧ 0 ≤ w.im ∧ w.im ≤ π})
    (hd : DifferentiableOn ℂ k (strip x₀)) (hinj : InjOn k (strip x₀))
    (hid : ∀ x : ℝ, x < x₀ → k (x + π * I) = k (x / 2 : ℝ)) {φ : ℂ → ℝ}
    (hφ : Differentiable ℝ φ) (hφc : Continuous (fderiv ℝ φ)) :
    (∫⁻ x in Iio x₀, ‖φ (k (x / 2 : ℝ)) - φ (k x)‖ₑ * ENNReal.ofReal ((-x)⁻¹)) ^ 2 ≤
      (∫⁻ z, ‖fderiv ℝ φ z‖ₑ ^ 2) * ENNReal.ofReal (π / -x₀) := by
  classical
  have hSm := measurableSet_strip x₀
  set k' : ℂ → ℂ := (strip x₀).indicator k with hk'0
  have hk'm : Measurable k' := by
    rw [hk'0, ← piecewise_eq_indicator]
    exact hd.continuousOn.measurable_piecewise continuousOn_const hSm
  have hk' : ∀ w ∈ strip x₀, k' w = k w := fun w hw ↦ indicator_of_mem hw _
  set f : ℂ → ℝ≥0∞ := fun w ↦ ‖fderiv ℝ φ (k' w)‖ₑ * ‖deriv k w‖ₑ
  set c : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((-w.re)⁻¹)
  have hfm : Measurable f :=
    (hφc.measurable.comp hk'm).eNorm.mul (measurable_deriv k).eNorm
  have hcm : Measurable c := ENNReal.measurable_ofReal.comp Complex.measurable_re.neg.inv
  have h1 : ∫⁻ x in Iio x₀, ‖φ (k (x / 2 : ℝ)) - φ (k x)‖ₑ * ENNReal.ofReal ((-x)⁻¹) ≤
      ∫⁻ w in strip x₀, f w * c w := by
    refine le_of_le_of_eq ?_ (lintegral_strip (hfm.mul hcm))
    refine setLIntegral_mono' measurableSet_Iio fun x hx ↦ ?_
    have hmem : ∀ θ ∈ Ioo (0 : ℝ) π, (x + θ * I : ℂ) ∈ strip x₀ := fun θ hθ ↦ by
      simpa [strip, mem_reProdIm] using ⟨hx, hθ⟩
    have h2 : ContinuousOn (fun θ : ℝ ↦ k (x + θ * I)) (Icc 0 π) := by
      refine hc.comp (by fun_prop) fun θ hθ ↦ ?_
      simpa using ⟨hx, hθ⟩
    have h3 := enorm_sub_le_vertical hφ h2
      fun θ hθ ↦ hd.differentiableAt ((isOpen_strip x₀).mem_nhds (hmem θ hθ))
    rw [hid x hx] at h3
    refine (mul_le_mul_left h3 _).trans (le_of_eq ?_)
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    simp only [f, c, hk' _ (hmem θ hθ)]
    simp
  have h4 := TauCeti.lintegral_mul_sq_le_weighted (μ := volume.restrict (strip x₀))
    (w := fun _ ↦ 1) hfm.aemeasurable hcm.aemeasurable aemeasurable_const
    (Eventually.of_forall fun _ _ ↦ ⟨one_ne_zero, ENNReal.one_ne_top⟩)
  simp only [mul_one, div_one] at h4
  refine (pow_le_pow_left h1 2).trans (h4.trans ?_)
  refine mul_le_mul' ?_ (lintegral_strip_inv_sq hx₀).le
  have h5 := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun z hz ↦ hd.differentiableAt ((isOpen_strip x₀).mem_nhds hz)) hSm hinj
    fun z ↦ ‖fderiv ℝ φ z‖ₑ ^ 2
  calc ∫⁻ w in strip x₀, f w ^ 2
      = ∫⁻ w in strip x₀, ‖deriv k w‖ₑ ^ 2 * ‖fderiv ℝ φ (k w)‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun hSm fun w hw ↦ ?_
        simp only [f, hk' w hw]
        rw [mul_pow, mul_comm]
    _ = ∫⁻ z in k '' strip x₀, ‖fderiv ℝ φ z‖ₑ ^ 2 := h5.symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The invariance of `dx / |x|` under `x ↦ x / 2`, with a function that vanishes at infinity. -/
private lemma abs_integral_le {h : ℝ → ℝ} {x₀ C : ℝ} (hx₀ : x₀ < 0) (hC : 0 ≤ C)
    (hc : ContinuousOn h (Iic (x₀ / 2))) (hlim : Tendsto h atBot (𝓝 0))
    (hle : ∫⁻ x in Iio x₀, ‖h (x / 2) - h x‖ₑ * ENNReal.ofReal ((-x)⁻¹) ≤ ENNReal.ofReal C) :
    |∫ y in x₀..x₀ / 2, h y * (-y)⁻¹| ≤ C := by
  set p : ℝ → ℝ := fun y ↦ h y * (-y)⁻¹ with hp
  have hpc : ContinuousOn p (Iic (x₀ / 2)) := by
    refine hc.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ ?_)
    have : y ≤ x₀ / 2 := hy
    linarith
  have hpi : ∀ s ≤ x₀ / 2, ∀ t ≤ x₀ / 2, IntervalIntegrable p volume s t := fun s hs t ht ↦
    (hpc.mono fun y (hy : y ∈ uIcc s t) ↦ hy.2.trans (sup_le hs ht)).intervalIntegrable
  -- the integral over a long interval
  have hid : ∀ X ≤ x₀, ∫ x in X..x₀, (h (x / 2) - h x) * (-x)⁻¹ =
      (∫ y in x₀..x₀ / 2, p y) - ∫ y in X..X / 2, p y := by
    intro X hX
    have e1 : ∫ x in X..x₀, (h (x / 2) - h x) * (-x)⁻¹ =
        ∫ x in X..x₀, (2⁻¹ * p (x / 2) - p x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [hp]
      rw [← neg_div, inv_div]
      ring
    have i1 : IntervalIntegrable (fun x ↦ 2⁻¹ * p (x / 2)) volume X x₀ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hX]
      refine continuousOn_const.mul (hpc.comp (by fun_prop) fun x hx ↦ ?_)
      have := hx.2
      change x / 2 ≤ x₀ / 2
      linarith
    rw [e1, intervalIntegral.integral_sub i1 (hpi _ (by linarith) _ (by linarith)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div p two_ne_zero,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (hpi X (by linarith) (X / 2) (by linarith)) (hpi (X / 2) (by linarith) (x₀ / 2) le_rfl)
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (hpi X (by linarith) x₀ (by linarith)) (hpi x₀ (by linarith) (x₀ / 2) le_rfl)
    linarith
  have hbd : ∀ X ≤ x₀, |(∫ y in x₀..x₀ / 2, p y) - ∫ y in X..X / 2, p y| ≤ C := by
    intro X hX
    rw [← hid X hX, intervalIntegral.integral_of_le hX, integral_Ioc_eq_integral_Ioo,
      ← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hC, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ hle)
    refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans
      (lintegral_mono_set Ioo_subset_Iio_self)
    have h0 : 0 < -x := by linarith [hx.2]
    rw [eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 h0.le)]
  -- the short integral tends to `0`
  have hsmall : Tendsto (fun X ↦ ∫ y in X..X / 2, p y) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 hlim) (ε / 2) (half_pos hε))
    filter_upwards [eventually_le_atBot (min (2 * M) x₀)] with X hX
    have hX0 : X < 0 := (hX.trans (min_le_right _ _)).trans_lt hx₀
    have hXM : X / 2 ≤ M := by linarith [hX.trans (min_le_left _ _)]
    have h1 : ‖∫ y in X..X / 2, p y‖ ≤ ε / 2 * (2 / -X) * |X / 2 - X| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le (by linarith)] at hy
      have hy0 : 0 < -y := by linarith [hy.2]
      have h2 := hM y (hy.2.trans hXM)
      rw [dist_zero_right] at h2
      rw [hp, norm_mul, norm_inv, Real.norm_of_nonneg hy0.le]
      have h3 : (-y)⁻¹ ≤ 2 / -X := by
        rw [inv_le_comm₀ hy0 (div_pos two_pos (neg_pos.2 hX0)), inv_div]
        linarith [hy.2]
      exact mul_le_mul h2.le h3 (inv_nonneg.2 hy0.le) (half_pos hε).le
    rw [dist_zero_right]
    refine h1.trans_lt ?_
    rw [show X / 2 - X = -X / 2 by ring, abs_of_pos (by linarith)]
    have : ε / 2 * (2 / -X) * (-X / 2) = ε / 2 := by
      have := hX0.ne
      field_simp
    rw [this]
    exact half_lt_self hε
  have hlim2 := (hsmall.const_sub (∫ y in x₀..x₀ / 2, p y)).abs
  rw [sub_zero] at hlim2
  exact le_of_tendsto hlim2 ((eventually_le_atBot x₀).mono hbd)

/-- The estimate of the two previous lemmas for the test function `1 - capFun a δ`. -/
private lemma abs_integral_one_sub_capFun_le {k : ℂ → ℂ} {a : ℂ} {x₀ : ℝ} (hx₀ : x₀ < 0)
    (hc : ContinuousOn k {w | w.re < x₀ ∧ 0 ≤ w.im ∧ w.im ≤ π})
    (hd : DifferentiableOn ℂ k (strip x₀)) (hinj : InjOn k (strip x₀))
    (hid : ∀ x : ℝ, x < x₀ → k (x + π * I) = k (x / 2 : ℝ))
    (hkc : ContinuousOn (fun x : ℝ ↦ k x) (Iic (x₀ / 2)))
    (hlim : Tendsto (fun x : ℝ ↦ k x) atBot (𝓝 a)) {δ : ℝ} (hδ : 0 < δ) :
    |∫ y in x₀..x₀ / 2, (1 - capFun a δ (k y)) * (-y)⁻¹| ≤
      √(4 * π / Real.log (1 + δ⁻¹) * (π / -x₀)) := by
  have hL := log_pos_of_pos hδ
  have hφ : Differentiable ℝ (capFun a δ) := fun z ↦ (hasFDerivAt_capFun a hδ z).differentiableAt
  refine abs_integral_le (h := fun x : ℝ ↦ 1 - capFun a δ (k x)) hx₀ (Real.sqrt_nonneg _)
    (continuousOn_const.sub (hφ.continuous.comp_continuousOn hkc)) ?_ ?_
  · have h1 := (hφ.continuous.tendsto a).comp hlim
    rw [capFun_self a hδ] at h1
    simpa using h1.const_sub 1
  · have h1 := lintegral_sides_le hx₀ hc hd hinj hid hφ (continuous_fderiv_capFun a hδ)
    have h2 := h1.trans (mul_le_mul_left (lintegral_enorm_fderiv_capFun_sq_le a hδ) _)
    rw [← ENNReal.ofReal_mul (by positivity),
      ← Real.sq_sqrt (show 0 ≤ 4 * π / Real.log (1 + δ⁻¹) * (π / -x₀) by
        have : 0 < -x₀ := by linarith
        positivity), ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at h2
    refine le_trans (le_of_eq ?_) ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2)
    refine lintegral_congr fun x ↦ ?_
    congr 1
    rw [← eNorm_neg]
    congr 1
    ring

/-- A continuous function `u` is constant equal to `a` if the weighted integrals of
`1 - capFun a δ ∘ u` tend to `0`: their limit is the weighted measure of the set where `u ≠ a`. -/
private lemma eqOn_of_tendsto_integral_capFun {u : ℝ → ℂ} {a : ℂ} {x₀ : ℝ} (hx₀ : x₀ < 0)
    (hu : ContinuousOn u (Iic (x₀ / 2))) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (h0 : Tendsto (fun n ↦ ∫ y in x₀..x₀ / 2, (1 - capFun a (δ n) (u y)) * (-y)⁻¹)
      atTop (𝓝 0)) :
    EqOn u (fun _ ↦ a) (Icc x₀ (x₀ / 2)) := by
  classical
  set h : ℕ → ℝ → ℝ := fun n x ↦ 1 - capFun a (δ n) (u x)
  set g : ℝ → ℝ := fun y ↦ (if u y = a then 0 else 1) * (-y)⁻¹
  have hsub : Icc x₀ (x₀ / 2) ⊆ Iic (x₀ / 2) := fun y hy ↦ hy.2
  have hle : x₀ ≤ x₀ / 2 := by linarith
  have hinvc : ContinuousOn (fun y : ℝ ↦ (-y)⁻¹) (Icc x₀ (x₀ / 2)) :=
    ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ by linarith [hy.2]
  have hmeas : ∀ n, AEStronglyMeasurable (fun y ↦ h n y * (-y)⁻¹)
      (volume.restrict (Ioc x₀ (x₀ / 2))) := fun n ↦ by
    have hφ : Continuous (capFun a (δ n)) := continuous_iff_continuousAt.2 fun z ↦
      (hasFDerivAt_capFun a (hδ n) z).continuousAt
    refine (((continuousOn_const.sub (hφ.comp_continuousOn (hu.mono hsub))).mul hinvc).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hpt : ∀ y : ℝ, Tendsto (fun n ↦ h n y) atTop (𝓝 (if u y = a then 0 else 1)) := by
    intro y
    by_cases hy : u y = a
    · simp only [h, hy, capFun_self a (hδ _), ite_true, sub_self]
      exact tendsto_const_nhds
    · simp only [h, hy, ite_false]
      simpa using (tendsto_capFun hy hδ hδlim).const_sub 1
  have hconv : Tendsto (fun n ↦ ∫ y in x₀..x₀ / 2, h n y * (-y)⁻¹) atTop
      (𝓝 (∫ y in x₀..x₀ / 2, g y)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y ↦ (-y)⁻¹)
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
      (hinvc.intervalIntegrable_of_Icc hle)
      (Eventually.of_forall fun y _ ↦ (hpt y).mul_const _)
    · rw [uIoc_of_le hle]; exact hmeas n
    · refine Eventually.of_forall fun y hy ↦ ?_
      rw [uIoc_of_le hle] at hy
      have hy0 : 0 < -y := by linarith [hy.2]
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hy0.le]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [Real.norm_of_nonneg (by linarith [capFun_le_one a (hδ n) (u y)])]
      linarith [capFun_nonneg a (hδ n) (u y)]
  have hzero : ∫ y in x₀..x₀ / 2, g y = 0 := tendsto_nhds_unique hconv h0
  have hg0 : ∀ y ∈ Ioc x₀ (x₀ / 2), 0 ≤ g y := fun y hy ↦ by
    have hy0 : 0 < -y := by linarith [hy.2]
    simp only [g]
    split_ifs <;> positivity
  have hgi : IntegrableOn g (Ioc x₀ (x₀ / 2)) := by
    refine (hinvc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' ?_
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_)
    · exact aestronglyMeasurable_of_tendsto_ae atTop hmeas
        (Eventually.of_forall fun y ↦ (hpt y).mul_const _)
    · have hy0 : 0 < -y := by linarith [hy.2]
      rw [Real.norm_of_nonneg (hg0 y hy)]
      simp only [g]
      split_ifs
      · rw [zero_mul]; positivity
      · rw [one_mul]
  rw [intervalIntegral.integral_of_le hle, setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioc).mono hg0) hgi] at hzero
  have hae : u =ᵐ[volume.restrict (Ioc x₀ (x₀ / 2))] fun _ ↦ a := by
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ioc] with y hy hy'
    have hy0 : 0 < -y := by linarith [hy'.2]
    by_contra hne
    simp only [g, hne, ite_false, one_mul, Pi.zero_apply] at hy
    exact (inv_pos.2 hy0).ne' hy
  rw [restrict_Ioc_eq_restrict_Icc] at hae
  exact Measure.eqOn_Icc_of_ae_eq volume (by linarith) hae (hu.mono hsub) continuousOn_const

/-- If the sides of the half strip `x < x₀`, `0 < θ < π` are identified by `x + iπ ~ x / 2`, then an
injective holomorphic function that is compatible with the identification and has a limit at the end
of the strip is constant on a segment of the boundary. -/
theorem eq_of_strip_identification {k : ℂ → ℂ} {a : ℂ} {x₀ b : ℝ} (hx₀ : x₀ < 0) (hb : x₀ / 2 < b)
    (hc : ContinuousOn k {w | w.re < b ∧ 0 ≤ w.im ∧ w.im ≤ π})
    (hd : DifferentiableOn ℂ k (Iio x₀ ×ℂ Ioo 0 π)) (hinj : InjOn k (Iio x₀ ×ℂ Ioo 0 π))
    (hid : ∀ x : ℝ, x < x₀ → k (x + π * I) = k (x / 2 : ℝ))
    (hlim : Tendsto (fun x : ℝ ↦ k x) atBot (𝓝 a)) :
    ∀ x ∈ Icc x₀ (x₀ / 2), k (x : ℝ) = a := by
  have hkc : ContinuousOn (fun x : ℝ ↦ k x) (Iic (x₀ / 2)) := by
    refine hc.comp (by fun_prop) fun x hx ↦ ?_
    simpa using ⟨(mem_Iic.1 hx).trans_lt hb, Real.pi_pos.le⟩
  set δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hClim : Tendsto (fun n ↦ √(4 * π / Real.log (1 + (δ n)⁻¹) * (π / -x₀))) atTop (𝓝 0) := by
    have h1 := (((tendsto_log_one_add_inv hδ hδlim).const_div_atTop (4 * π)).mul_const
      (π / -x₀)).sqrt
    rwa [zero_mul, Real.sqrt_zero] at h1
  refine eqOn_of_tendsto_integral_capFun hx₀ hkc hδ hδlim (squeeze_zero_norm (fun n ↦ ?_) hClim)
  exact abs_integral_one_sub_capFun_le hx₀
    (hc.mono fun w hw ↦ ⟨hw.1.trans (by linarith), hw.2⟩) hd hinj hid hkc hlim (hδ n)

end PolyaTchebotarev
