/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# The Dirichlet integral of a power series

For a bounded sequence `a`, the function `∑ a_m z^m` has derivative `∑ (i + 1) a_{i+1} z^i` in the
unit disc, and its Dirichlet integral is finite when `∑ m |a_m|² < ∞`
(`lintegral_sq_deriv_powerSeries_ne_top`): Parseval's identity for polynomials on the circles,
polar coordinates, and Fatou's lemma. This is the finite energy used in the length-area argument of
Theorem 2.3 of the paper.

See `blueprint/M04_Vertices.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A sequence with `∑ m |a_m|² < ∞` is bounded. -/
lemma exists_norm_le_of_summable_mul_sq {a : ℕ → ℂ}
    (hsum : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) : ∃ B, ∀ m, ‖a m‖ ≤ B := by
  refine ⟨‖a 0‖ + √(∑' m : ℕ, m * ‖a m‖ ^ 2), fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine le_add_of_nonneg_of_le (norm_nonneg _) (Real.le_sqrt_of_sq_le ?_)
  refine le_trans ?_ (hsum.le_tsum m fun _ _ ↦ by positivity)
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm)

/-- The derivative of `∑ a_m z^m` in the disc, when `a` is bounded. -/
lemma hasDerivAt_powerSeries {a : ℕ → ℂ} {B : ℝ} (hB : ∀ m, ‖a m‖ ≤ B) {z : ℂ}
    (hz : ‖z‖ < 1) : HasDerivAt (fun y ↦ ∑' m, a m * y ^ m)
      (∑' i : ℕ, a (i + 1) * (i + 1) * z ^ i) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hu : Summable fun m : ℕ ↦ B * (m * r ^ (m - 1)) := by
    refine Summable.mul_left B ((summable_nat_add_iff 1).1 ?_)
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := r) (by rwa [Real.norm_of_nonneg hr0.le])).add (summable_geometric_of_lt_one hr0.le hr1)
    refine h1.congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hbound : ∀ (m : ℕ), ∀ y ∈ ball (0 : ℂ) r,
      ‖a m * (m * y ^ (m - 1))‖ ≤ B * (m * r ^ (m - 1)) := by
    intro m y hy
    rw [mem_ball_zero_iff] at hy
    rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast]
    gcongr
    exact hB m
  have hzm : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hzr
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y ↦ a m * y ^ m)
    (g' := fun m y ↦ a m * (m * y ^ (m - 1))) hu isOpen_ball (convex_ball _ _).isPreconnected
    (fun m y _ ↦ (hasDerivAt_pow m y).const_mul _) hbound (mem_ball_self hr0)
    (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      rw [zero_pow (by simpa using hm), mul_zero]) hzm
  refine h.congr_deriv ?_
  have hs : Summable fun m : ℕ ↦ a m * (m * z ^ (m - 1)) :=
    Summable.of_norm_bounded hu fun m ↦ hbound m z hzm
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, mul_assoc]

/-- The square integral of a polynomial over the circle of radius `ρ`. -/
private lemma integral_norm_sq_sum_circle (b : ℕ → ℂ) (N : ℕ) (ρ : ℝ) :
    ∫ θ in -π..π, ‖∑ i ∈ Finset.range N, b i * circleMap 0 ρ θ ^ i‖ ^ 2
      = 2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i) := by
  set q : ℂ[X] := ∑ i ∈ Finset.range N, Polynomial.C (b i * ρ ^ i) * Polynomial.X ^ i with hq
  have hcoeff : ∀ j, q.coeff j = if j < N then b j * ρ ^ j else 0 := by
    intro j
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
  have heval : ∀ θ : ℝ, q.eval (circleMap 0 1 θ)
      = ∑ i ∈ Finset.range N, b i * circleMap 0 ρ θ ^ i := by
    intro θ
    simp only [hq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, circleMap_zero, Complex.ofReal_one, one_mul,
      mul_pow, mul_assoc]
  have hsum : ∑ i ∈ q.support, ‖q.coeff i‖ ^ 2
      = ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * |ρ| ^ (2 * i) := by
    rw [Finset.sum_subset (s₂ := Finset.range N)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hcoeff, ite_eq_left (Finset.mem_range.1 hj), norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      ring
    · intro j hj
      rw [Polynomial.mem_support_iff, hcoeff] at hj
      exact Finset.mem_range.2 (by_contra fun h ↦ hj (ite_eq_right h))
    · intro j _ hj
      rw [Polynomial.notMem_support_iff.1 hj, norm_zero, zero_pow two_ne_zero]
  have hper : Function.Periodic (fun θ ↦ ‖q.eval (circleMap 0 1 θ)‖ ^ 2) (2 * π) := by
    intro θ
    simp only [periodic_circleMap 0 1 θ]
  have h := q.sum_sq_norm_coeff_eq_circleAverage
  rw [hsum, Real.circleAverage] at h
  have h' := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h'
  simp_rw [← heval]
  rw [h', show ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i)
      = ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * |ρ| ^ (2 * i) by
    simp only [pow_mul, sq_abs], h, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- The square integral of a polynomial over the unit disc. -/
private lemma lintegral_sq_sum_disc (b : ℕ → ℂ) (N : ℕ) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2
      = ENNReal.ofReal (π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 / (i + 1)) := by
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    fun z ↦ ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2 with hg
  have hcont : Continuous fun z : ℂ ↦ ∑ i ∈ Finset.range N, b i * z ^ i := by fun_prop
  have hgm : Measurable g := (hcont.eNorm.measurable.pow_const 2).indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball, ← hg,
    ← TauCeti.lintegral_circleLIntegral_eq_lintegral hgm 0]
  set S : ℝ → ℝ := fun ρ ↦ ρ * (2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i)) with hS
  have hin : ∀ ρ ∈ Ioi (0 : ℝ), TauCeti.circleLIntegral g 0 ρ
      = (Ioo (0 : ℝ) 1).indicator (fun ρ ↦ ENNReal.ofReal (S ρ)) ρ := by
    intro ρ (hρ : 0 < ρ)
    have hnorm : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := by
      intro θ
      rw [norm_circleMap_zero, abs_of_pos hρ]
    rw [TauCeti.circleLIntegral_def]
    by_cases h1 : ρ < 1
    · rw [indicator_of_mem (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨hρ, h1⟩), hS,
        ENNReal.ofReal_mul hρ.le]
      congr 1
      rw [← integral_norm_sq_sum_circle, intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun θ ↦ ?_
        have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hnorm]
        rw [hg, indicator_of_mem hmem, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · exact ((hcont.comp (continuous_circleMap 0 ρ)).norm.pow 2).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      · exact ae_of_all _ fun θ ↦ sq_nonneg _
    · rw [indicator_of_notMem (show ρ ∉ Ioo (0 : ℝ) 1 from fun h ↦ h1 h.2)]
      have : ∀ θ, g (circleMap 0 ρ θ) = 0 := by
        intro θ
        refine indicator_of_notMem ?_ _
        rwa [mem_ball_zero_iff, hnorm]
      simp only [this, lintegral_zero, mul_zero]
  have hScont : Continuous S := by fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hin, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self, ← ofReal_integral_eq_lintegral_ofReal
    (hScont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  swap
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have := hρ.1.le
    simp only [hS, Pi.zero_apply]
    positivity
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∀ ρ : ℝ, S ρ
      = ∑ i ∈ Finset.range N, 2 * π * ‖b i‖ ^ 2 * ρ ^ (2 * i + 1) := by
    intro ρ
    simp only [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum
    fun i _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_pow, zero_pow (by omega), sub_zero]
  field_simp
  ring

/-- The derivative of `∑ a_m z^m` is square integrable in the disc when `∑ m |a_m|² < ∞`. -/
lemma lintegral_sq_deriv_powerSeries_ne_top {a : ℕ → ℂ} {B : ℝ} (hB : ∀ m, ‖a m‖ ≤ B)
    (hsum : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2 ≠ ∞ := by
  set b : ℕ → ℂ := fun i ↦ a (i + 1) * (i + 1) with hb
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun N ↦ ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2)
      atTop (𝓝 (‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2)) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [(hasDerivAt_powerSeries hB hz).deriv]
    have hs : Summable fun i ↦ b i * z ^ i := by
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := ‖z‖) (by rwa [norm_norm])).add (summable_geometric_of_lt_one (norm_nonneg z) hz)
      refine Summable.of_norm_bounded (h1.mul_left B) fun i ↦ ?_
      have : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
      rw [hb, norm_mul, norm_mul, norm_pow, this, pow_one, mul_assoc, add_one_mul]
      gcongr
      exact hB _
    exact ((ENNReal.continuous_pow 2).tendsto _).comp hs.hasSum.tendsto_sum_nat.eNorm
  have hbound : ∀ N, ∫⁻ z in ball (0 : ℂ) 1, ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2
      ≤ ENNReal.ofReal (π * ∑' m : ℕ, m * ‖a m‖ ^ 2) := by
    intro N
    rw [lintegral_sq_sum_disc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    have h1 : ∀ i : ℕ, ‖b i‖ ^ 2 / (i + 1) = ((i + 1 : ℕ) : ℝ) * ‖a (i + 1)‖ ^ 2 := by
      intro i
      have : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
      have : (i : ℝ) + 1 ≠ 0 := by positivity
      simp only [norm_mul, Nat.cast_add_one, *]
      field_simp
    simp_rw [h1]
    have h2 := Finset.sum_range_succ' (fun m : ℕ ↦ (m : ℝ) * ‖a m‖ ^ 2) N
    have h3 := hsum.sum_le_tsum (Finset.range (N + 1)) fun m _ ↦ by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero] at h2
    exact h2 ▸ h3
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := π * ∑' m : ℕ, m * ‖a m‖ ^ 2)) ?_
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2
      = ∫⁻ z in ball (0 : ℂ) 1,
          liminf (fun N ↦ ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2) atTop :=
        setLIntegral_congr_fun measurableSet_ball fun z hz ↦ (hlim z hz).liminf_eq.symm
    _ ≤ liminf (fun N ↦ ∫⁻ z in ball (0 : ℂ) 1,
          ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2) atTop :=
        lintegral_liminf_le fun N ↦ (Continuous.eNorm (by fun_prop)).measurable.pow_const 2
    _ ≤ ENNReal.ofReal (π * ∑' m : ℕ, m * ‖a m‖ ^ 2) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- The Dirichlet integral of `1 / z + h z` over the ring `1 / 2 < ‖z‖ < 1` is finite when that of
`h` over the disc is. -/
lemma lintegral_sq_deriv_annulus_ne_top {F₀ h : ℂ → ℂ} (hF₀h : F₀ = fun z ↦ 1 / z + h z)
    (hhd : DifferentiableOn ℂ h (ball 0 1))
    (hfin : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv h z‖ₑ ^ 2 ≠ ∞) :
    ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 (1 / 2), ‖deriv F₀ z‖ₑ ^ 2 ≠ ∞ := by
  set ann : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 (1 / 2)
  have hannm : MeasurableSet ann := measurableSet_ball.diff measurableSet_closedBall
  have hle : ∀ z ∈ ann, ‖deriv F₀ z‖ₑ ^ 2 ≤ 4 * (16 + ‖deriv h z‖ₑ ^ 2) := by
    intro z hz
    have hz2 : 1 / 2 < ‖z‖ := by simpa using hz.2
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hd : deriv F₀ z = -(z ^ 2)⁻¹ + deriv h z := by
      rw [hF₀h]
      have h1 : HasDerivAt (fun y : ℂ ↦ 1 / y) (-(z ^ 2)⁻¹) z := by
        simp only [one_div]
        exact hasDerivAt_inv hz0
      exact (h1.add (hhd.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt).deriv
    have h4 : ‖-(z ^ 2)⁻¹‖ₑ ≤ 4 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 4]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_neg, norm_inv, norm_pow, show (4 : ℝ) = ((1 / 2) ^ 2)⁻¹ by norm_num]
      gcongr
    have key : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
      intro x y
      have h1 : x + y ≤ 2 * max x y := by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (pow_le_pow_left h1 2).trans ?_
      rw [mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      refine mul_le_mul_right ?_ _
      rcases max_cases x y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      exacts [le_self_add, le_add_self]
    rw [hd]
    refine (pow_le_pow_left (eNorm_add_le _ _) 2).trans ((key _ _).trans ?_)
    refine mul_le_mul_right (add_le_add ?_ le_rfl) _
    exact (pow_le_pow_left h4 2).trans_eq (by norm_num)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hannm hle)
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
    setLIntegral_const]
  refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (by norm_num)
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (sdiff_subset (t := closedBall 0 (1 / 2))))
    exact hfin

end PolyaTchebotarev
