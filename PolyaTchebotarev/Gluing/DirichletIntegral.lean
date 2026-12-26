/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Functions with finite Dirichlet integral

Criteria for `∫_s ‖f'‖² < ∞` on a subset `s` of the plane: comparison of derivatives, bounded
derivative, sums, products and inverses, extension from an annulus to the disc, and bounded
injective holomorphic functions, whose Dirichlet integral is the area of the image.
-/

open Complex Metric Set MeasureTheory
open scoped ENNReal

public section

namespace PolyaTchebotarev

/-- If `‖F'‖ ≤ A ‖f'‖ + B ‖g'‖` on `s`, and `f` and `g` have finite Dirichlet integral on `s`,
then so has `F`. -/
lemma lintegral_sq_deriv_ne_top_of_le {s : Set ℂ} (hs : MeasurableSet s) {F f g : ℂ → ℂ}
    (hf : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ∞) (hg : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 ≠ ∞) {A B : ℝ}
    (hle : ∀ z ∈ s, ‖deriv F z‖ ≤ A * ‖deriv f z‖ + B * ‖deriv g z‖) :
    ∫⁻ z in s, ‖deriv F z‖ₑ ^ 2 ≠ ∞ := by
  have hsq : ∀ (x : ℝ) (y : ℂ), ENNReal.ofReal (2 * x ^ 2) * ‖y‖ₑ ^ 2
      = ENNReal.ofReal (2 * (x * ‖y‖) ^ 2) := by
    intro x y
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
  have hpt : ∀ z ∈ s, ‖deriv F z‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2) * ‖deriv f z‖ₑ ^ 2
      + ENNReal.ofReal (2 * B ^ 2) * ‖deriv g z‖ₑ ^ 2 := by
    intro z hz
    rw [hsq, hsq, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle z hz) 2).trans ?_
    nlinarith [sq_nonneg (A * ‖deriv f z‖ - B * ‖deriv g z‖)]
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hs hpt)
  rw [lintegral_add_left (((measurable_deriv f).eNorm.pow_const 2).const_mul _),
    lintegral_const_mul _ ((measurable_deriv f).eNorm.pow_const 2),
    lintegral_const_mul _ ((measurable_deriv g).eNorm.pow_const 2)]
  exact ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg⟩

/-- A function with bounded derivative on a set of finite area has finite Dirichlet integral. -/
lemma lintegral_sq_deriv_ne_top_of_norm_deriv_le {s : Set ℂ} (hs : MeasurableSet s)
    (hv : volume s ≠ ∞) {f : ℂ → ℂ} {C : ℝ} (hC : ∀ z ∈ s, ‖deriv f z‖ ≤ C) :
    ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ∞ := by
  have hpt : ∀ z ∈ s, ‖deriv f z‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
    intro z hz
    rw [← ofReal_norm]
    gcongr
    exact hC z hz
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hs hpt)
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hv

/-- The sum of two holomorphic functions with finite Dirichlet integral has finite Dirichlet
integral. -/
lemma lintegral_sq_deriv_add_ne_top {s : Set ℂ} (hs : MeasurableSet s) {f g : ℂ → ℂ}
    (hfd : ∀ z ∈ s, DifferentiableAt ℂ f z) (hgd : ∀ z ∈ s, DifferentiableAt ℂ g z)
    (hf : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ∞) (hg : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 ≠ ∞) :
    ∫⁻ z in s, ‖deriv (fun y ↦ f y + g y) z‖ₑ ^ 2 ≠ ∞ := by
  refine lintegral_sq_deriv_ne_top_of_le hs hf hg (A := 1) (B := 1) fun z hz ↦ ?_
  rw [deriv_fun_add (hfd z hz) (hgd z hz), one_mul, one_mul]
  exact norm_add_le _ _

/-- The product of two bounded holomorphic functions with finite Dirichlet integral has finite
Dirichlet integral. -/
lemma lintegral_sq_deriv_mul_ne_top {s : Set ℂ} (hs : MeasurableSet s) {f g : ℂ → ℂ}
    (hfd : ∀ z ∈ s, DifferentiableAt ℂ f z) (hgd : ∀ z ∈ s, DifferentiableAt ℂ g z)
    (hf : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ∞) (hg : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 ≠ ∞)
    {A B : ℝ} (hfb : ∀ z ∈ s, ‖f z‖ ≤ A) (hgb : ∀ z ∈ s, ‖g z‖ ≤ B) :
    ∫⁻ z in s, ‖deriv (fun y ↦ f y * g y) z‖ₑ ^ 2 ≠ ∞ := by
  refine lintegral_sq_deriv_ne_top_of_le hs hf hg (A := B) (B := A) fun z hz ↦ ?_
  rw [deriv_fun_mul (hfd z hz) (hgd z hz)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖deriv f z‖]
  gcongr
  exacts [hgb z hz, hfb z hz]

/-- The inverse of a holomorphic function with finite Dirichlet integral which is bounded away from
`0` has finite Dirichlet integral. -/
lemma lintegral_sq_deriv_inv_ne_top {s : Set ℂ} (hs : MeasurableSet s) {f : ℂ → ℂ}
    (hfd : ∀ z ∈ s, DifferentiableAt ℂ f z) (hf : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) (hfb : ∀ z ∈ s, δ ≤ ‖f z‖) :
    ∫⁻ z in s, ‖deriv (fun y ↦ (f y)⁻¹) z‖ₑ ^ 2 ≠ ∞ := by
  refine lintegral_sq_deriv_ne_top_of_le hs hf hf (A := (δ ^ 2)⁻¹) (B := 0) fun z hz ↦ ?_
  have h0 : f z ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hfb z hz))
  rw [deriv_fun_inv'' (hfd z hz) h0, norm_div, norm_neg, norm_pow, zero_mul, add_zero,
    div_eq_inv_mul]
  gcongr
  exact hfb z hz

/-- A holomorphic function in the disc whose Dirichlet integral is finite near the circle has
finite Dirichlet integral. -/
lemma lintegral_sq_deriv_ne_top_of_annulus {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {r : ℝ} (hr : r < 1)
    (hE : ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 r, ‖deriv f z‖ₑ ^ 2 ≠ ∞) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv f z‖ₑ ^ 2 ≠ ∞ := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  have hc : ContinuousOn (deriv f) (closedBall 0 r) :=
    (hf.deriv isOpen_ball).continuousOn.mono hsub
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc
  have hin := lintegral_sq_deriv_ne_top_of_norm_deriv_le measurableSet_closedBall
    measure_closedBall_lt_top.ne hC
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hin, hE⟩)
    ((lintegral_mono_set ?_).trans (lintegral_union_le _ _ _))
  rw [union_sdiff_self]
  exact subset_union_right

/-- A holomorphic function which is injective and bounded on a set has finite Dirichlet integral
there: the integral is the area of the image. -/
lemma lintegral_sq_deriv_ne_top_of_injOn {s : Set ℂ} (hs : MeasurableSet s) {f : ℂ → ℂ}
    (hfd : ∀ z ∈ s, DifferentiableAt ℂ f z) (hinj : InjOn f s) {C : ℝ}
    (hb : ∀ z ∈ s, ‖f z‖ ≤ C) : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 ≠ ∞ :=
  TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded hfd hs.nullMeasurableSet hinj
    (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_image.2 hb⟩)

end PolyaTchebotarev
