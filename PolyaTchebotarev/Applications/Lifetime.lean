/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.Makai
public import PolyaTchebotarev.Applications.TestFunction

/-!
# The coefficients and the inradius

The analytic part of the inequality (5.2) of the paper: `∑ |a_n|² ≤ 64 R_D²` for a conformal map
`F z = ∑ a_n z^n` of the disc onto `D`, where `R_D` is the inradius of `D`.

Koebe's theorem gives `|F' z| ≤ 4 R_D / (1 - |z|²)`, so `|F z - F 0|` grows at most like the
hyperbolic distance. Hence the weight `1 - |z|²` is bounded by `4 exp (-|F z - F 0| / (2 R_D))`,
and the weighted Dirichlet integral `∫ (1 - |z|²) |F' z|²`, which dominates `π/2 ∑ |a_n|²`, is at
most the integral of this exponential over the plane. The paper quotes (5.2) with other constants.

See `blueprint/M26_Lifetime.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- Koebe's theorem bounds the derivative by the inradius, and the hyperbolic distance bounds the
euclidean one. -/
theorem norm_sub_le_log {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) (hD : inradius D ≠ ⊤) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z - F 0‖ ≤ 2 * (inradius D).toReal * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  set R := (inradius D).toReal
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := by simpa [hr] using hz
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ ‖(t : ℂ) * z‖ = t * r := by
    intro t ht
    have h : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
    refine ⟨?_, h⟩
    rw [mem_ball_zero_iff, h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hr0 ht.2) hr1
  have hkoebe : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv F w‖ ≤ 4 * R / (1 - ‖w‖ ^ 2) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h := (ENNReal.ofReal_le_iff_le_toReal hD).1 (ofReal_le_inradius hF hbij hw)
    rw [le_div_iff₀ hpos]
    linarith
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ F (t * z) - F 0) (deriv F (t * z) * z) t := by
    intro t ht
    have hd : HasDerivAt F (deriv F (t * z)) (t * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds (hmem t ht).1)).hasDerivAt
    have hm : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.mul_const z
    exact (hd.comp t hm).sub_const (F 0)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t * r ∧ 0 < 1 - t * r := by
    intro t ht
    have h1 : t * r ≤ r := mul_le_of_le_one_left hr0 ht.2
    have h2 : 0 ≤ t * r := mul_nonneg ht.1 hr0
    exact ⟨by linarith, by linarith⟩
  have hB : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ 2 * R * (Real.log (1 + t * r) - Real.log (1 - t * r)))
        (4 * R * r / (1 - (t * r) ^ 2)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := hpos t ht
    have hm : HasDerivAt (fun t : ℝ ↦ t * r) r t := by
      simpa using (hasDerivAt_id' t).mul_const r
    have h := (((hm.const_add 1).log h1.ne').sub ((hm.const_sub 1).log h2.ne')).const_mul (2 * R)
    refine h.congr_deriv ?_
    rw [show 1 - (t * r) ^ 2 = (1 + t * r) * (1 - t * r) by ring, div_sub_div _ _ h1.ne' h2.ne',
      mul_div_assoc']
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t : ℝ ↦ F (t * z) - F 0) (a := 0) (b := 1)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t ↦ 2 * R * (Real.log (1 + t * r) - Real.log (1 - t * r)))
    (by simp)
    (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      obtain ⟨hm, hn⟩ := hmem t (Ico_subset_Icc_self ht)
      have h := hkoebe _ hm
      rw [hn] at h
      rw [norm_mul, ← hr]
      refine (mul_le_mul_of_nonneg_right h hr0).trans_eq ?_
      ring)
    (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul] at h
  rwa [Real.log_div (by linarith) (by linarith)]

/-- The integral of the weight `1 - r²` against `r ^ (2n - 1)`. -/
private lemma integral_one_sub_sq_mul_pow (n : ℕ) :
    ∫ r in (0 : ℝ)..1, Real.sqrt (1 - r ^ 2) ^ 2 * r ^ (2 * (n + 1) - 1) =
      1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 2)) := by
  have h : EqOn (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2) ^ 2 * r ^ (2 * (n + 1) - 1))
      (fun r ↦ r ^ (2 * n + 1) - r ^ (2 * n + 3)) (uIcc 0 1) := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    simp only
    rw [Real.sq_sqrt h0, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub
    ((continuous_pow _).intervalIntegrable 0 1) ((continuous_pow _).intervalIntegrable 0 1),
    integral_pow, integral_pow]
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
    not_false_eq_true, zero_pow, sub_zero]
  push_cast
  ring

/-- The weighted Dirichlet integral bounds the sum of the squares of the coefficients. -/
private lemma tsum_coeff_sq_le_lintegral {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    ENNReal.ofReal (π / 2) *
        ∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ₑ ^ 2 ≤
      ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) := by
  rw [lintegral_radial_mul_deriv_sq hF (g := fun r ↦ Real.sqrt (1 - r ^ 2)) (by fun_prop),
    ← ENNReal.tsum_mul_left]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (add_left_injective 1) _)
  refine tsum_le_tsum fun n ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), integral_one_sub_sq_mul_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖
  have h : 2 * π * ((n + 1 : ℕ) : ℝ) ^ 2 * a ^ 2 *
      (1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 2))) =
      π * (((n : ℝ) + 1) / ((n : ℝ) + 2)) * a ^ 2 := by
    push_cast
    field_simp
    ring
  have h2 : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [h, div_eq_mul_one_div π]
  gcongr

/-- The integral of `4 e^{-‖w - w₀‖ / (2R)}` over the plane. -/
private lemma lintegral_exp_neg_norm_sub (w₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ w : ℂ, ENNReal.ofReal (4 * Real.exp (-‖w - w₀‖ / (2 * R))) =
      ENNReal.ofReal (32 * π * R ^ 2) := by
  have hb : 0 < (2 * R)⁻¹ := by positivity
  have hfun : (fun w : ℂ ↦ Real.exp (-‖w‖ / (2 * R))) =
      fun w : ℂ ↦ Real.exp (-(2 * R)⁻¹ * ‖w‖ ^ (1 : ℝ)) := by
    funext w
    rw [Real.rpow_one]
    ring_nf
  have hval : ∫ w : ℂ, Real.exp (-‖w‖ / (2 * R)) = 8 * π * R ^ 2 := by
    rw [hfun, Complex.integral_exp_neg_mul_rpow le_rfl hb]
    have h3 : Real.Gamma (2 / 1 + 1) = 2 := by
      rw [show (2 : ℝ) / 1 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [h3, div_one, Real.rpow_neg hb.le, Real.rpow_two]
    field_simp
    ring
  have hint : Integrable fun w : ℂ ↦ Real.exp (-‖w‖ / (2 * R)) := by
    refine .of_integral_ne_zero ?_
    rw [hval]
    positivity
  rw [lintegral_sub_right_eq_self (fun w ↦ ENNReal.ofReal (4 * Real.exp (-‖w‖ / (2 * R)))) w₀,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 4)
      (ae_of_all _ fun w ↦ by positivity),
    integral_const_mul, hval]
  ring_nf

/-- The squares of the Taylor coefficients of a conformal map onto `D` sum to at most
`64 R_D²`. -/
theorem tsum_coeff_sq_le {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) :
    ∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ₑ ^ 2 ≤ 64 * inradius D ^ 2 := by
  by_cases hD : inradius D = ⊤
  · rw [hD, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by norm_num)]
    exact le_top
  set R := (inradius D).toReal with hR
  have hRpos : 0 < R := by
    refine ENNReal.toReal_nonneg.lt_of_ne' fun h0 ↦ ?_
    have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    have h := norm_sub_le_log hF hbij hD hmem
    rw [h0, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    have h2 := hbij.injOn hmem (mem_ball_self one_pos) h
    norm_num at h2
  -- the hyperbolic weight is bounded by a decaying exponential of the image point
  have hweight : ∀ z ∈ ball (0 : ℂ) 1,
      1 - ‖z‖ ^ 2 ≤ 4 * Real.exp (-‖F z - F 0‖ / (2 * R)) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hz0 := norm_nonneg z
    have h1 : 0 < 1 + ‖z‖ := by linarith
    have h2 : 0 < 1 - ‖z‖ := by linarith
    have hlog := norm_sub_le_log hF hbij hD hz
    rw [← hR] at hlog
    have hexp : (1 - ‖z‖) / (1 + ‖z‖) ≤ Real.exp (-‖F z - F 0‖ / (2 * R)) := by
      rw [← Real.log_le_iff_le_exp (div_pos h2 h1), le_div_iff₀ (by positivity)]
      rw [Real.log_div h1.ne' h2.ne'] at hlog
      rw [Real.log_div h2.ne' h1.ne']
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (by norm_num))
    rw [← mul_div_assoc, le_div_iff₀ h1]
    have h4 : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 h2.le]
  have hupper : ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) ≤
      ENNReal.ofReal (32 * π * R ^ 2) := by
    set G : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (4 * Real.exp (-‖w - F 0‖ / (2 * R)))
    calc _ ≤ ∫⁻ z in ball (0 : ℂ) 1, ‖deriv F z‖ₑ ^ 2 * G (F z) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          have hz1 : ‖z‖ < 1 := by simpa using hz
          have h0 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          rw [Real.sq_sqrt h0, mul_comm, ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hweight z hz)) _
      _ = ∫⁻ w in F '' ball 0 1, G w :=
          (TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
            (fun z hz ↦ hF.differentiableAt (isOpen_ball.mem_nhds hz)) measurableSet_ball
            hbij.injOn G).symm
      _ ≤ ∫⁻ w, G w := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_exp_neg_norm_sub (F 0) hRpos
  have h := (tsum_coeff_sq_le_lintegral hF).trans hupper
  have hrhs : ENNReal.ofReal (32 * π * R ^ 2) =
      ENNReal.ofReal (π / 2) * (64 * inradius D ^ 2) := by
    rw [← ENNReal.ofReal_toReal hD, ← hR, ← ENNReal.ofReal_pow hRpos.le,
      ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [hrhs] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).1 h

end PolyaTchebotarev
