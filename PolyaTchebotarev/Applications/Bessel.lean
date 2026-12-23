/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs

/-!
# The Bessel function of order zero

The function `J₀` of Section 5 of the paper (Lemma 5.2): it solves Bessel's equation, it has a
smallest positive zero `j₀`, it is positive before `j₀`, and `u z = J₀ (j₀ |z|)` satisfies
`∫ |∇u|² = j₀² ∫ u²` in the unit disc.

The series of `J₀` is written as a power series in `s = x²` with coefficients bounded by `1 / k!`,
so that it can be differentiated term by term. See `blueprint/M23_Bessel.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The sum of the power series with coefficients `c`. -/
private def powerSum (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k, c k * s ^ k

/-- Coefficients bounded by `1 / k!`: a class of entire series closed under differentiation. -/
private def IsFactorialBounded (c : ℕ → ℝ) : Prop := ∀ k, |c k| ≤ (k.factorial : ℝ)⁻¹

/-- The coefficients of the derivative series. -/
private def derivCoeff (c : ℕ → ℝ) (k : ℕ) : ℝ := (k + 1) * c (k + 1)

private lemma IsFactorialBounded.derivCoeff {c : ℕ → ℝ} (hc : IsFactorialBounded c) :
    IsFactorialBounded (derivCoeff c) := by
  intro k
  have h : (((k + 1).factorial : ℝ))⁻¹ * (k + 1) = (k.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [PolyaTchebotarev.derivCoeff, abs_mul, abs_of_nonneg (by positivity), mul_comm, ← h]
  exact mul_le_mul_of_nonneg_right (hc (k + 1)) (by positivity)

private lemma IsFactorialBounded.norm_mul_pow_le {c : ℕ → ℝ} (hc : IsFactorialBounded c)
    {s R : ℝ} (hs : |s| ≤ R) (k : ℕ) : ‖c k * s ^ k‖ ≤ R ^ k / k.factorial := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_inv_mul]
  exact mul_le_mul (hc k) (pow_le_pow_left₀ (abs_nonneg _) hs k) (by positivity)
    (by positivity)

private lemma IsFactorialBounded.summable {c : ℕ → ℝ} (hc : IsFactorialBounded c) (s : ℝ) :
    Summable fun k ↦ c k * s ^ k :=
  .of_norm_bounded (Real.summable_pow_div_factorial |s|) (hc.norm_mul_pow_le le_rfl)

private lemma IsFactorialBounded.hasDerivAt {c : ℕ → ℝ} (hc : IsFactorialBounded c) (s : ℝ) :
    HasDerivAt (powerSum c) (powerSum (PolyaTchebotarev.derivCoeff c) s) s := by
  set R := |s| + 1 with hR
  set u : ℕ → ℝ := fun k ↦ |c k| * (k * R ^ (k - 1))
  have hsucc : ∀ k, u (k + 1) = ‖PolyaTchebotarev.derivCoeff c k * R ^ k‖ := by
    intro k
    have hR0 : 0 ≤ R := by positivity
    simp only [u, PolyaTchebotarev.derivCoeff, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_of_nonneg hR0]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
    push_cast
    ring
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simp only [hsucc]
    exact (hc.derivCoeff.summable R).norm
  have hmem : s ∈ ball (0 : ℝ) R := by simp [hR]
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k y ↦ c k * y ^ k)
    (g' := fun k y ↦ c k * (k * y ^ (k - 1))) hu isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun k y _ ↦ (hasDerivAt_pow k y).const_mul (c k))
    (fun k y hy ↦ by
      rw [mem_ball_zero_iff] at hy
      rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs (c k)]
      simp only [u]
      gcongr)
    hmem (hc.summable s) hmem
  have hsum : Summable fun k : ℕ ↦ c k * (k * s ^ (k - 1)) := by
    refine .of_norm_bounded hu fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs (c k)]
    simp only [u]
    gcongr
    rw [Real.norm_eq_abs, hR]
    linarith
  have heq : ∑' k : ℕ, c k * (k * s ^ (k - 1)) = powerSum (PolyaTchebotarev.derivCoeff c) s := by
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, powerSum, PolyaTchebotarev.derivCoeff,
      Nat.add_sub_cancel]
    push_cast
    exact tsum_congr fun k ↦ by ring
  rwa [heq] at h

private lemma IsFactorialBounded.contDiff_nat (n : ℕ) :
    ∀ {c : ℕ → ℝ}, IsFactorialBounded c → ContDiff ℝ n (powerSum c) := by
  induction n with
  | zero =>
    intro c hc
    exact contDiff_zero.2 <| continuous_iff_continuousAt.2 fun s ↦ (hc.hasDerivAt s).continuousAt
  | succ n ih =>
    intro c hc
    have hd : deriv (powerSum c) = powerSum (PolyaTchebotarev.derivCoeff c) :=
      funext fun s ↦ (hc.hasDerivAt s).deriv
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hc.hasDerivAt s).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact ih hc.derivCoeff

private lemma IsFactorialBounded.contDiff {c : ℕ → ℝ} (hc : IsFactorialBounded c) {n : ℕ∞} :
    ContDiff ℝ n (powerSum c) :=
  (contDiff_infty.2 fun m ↦ hc.contDiff_nat m).of_le (by exact_mod_cast le_top)

/-- The coefficients of `J₀` as a series in `x²`. -/
private def besselCoeff (k : ℕ) : ℝ := (-1) ^ k / (k.factorial : ℝ) ^ 2 / 4 ^ k

private lemma isFactorialBounded_besselCoeff : IsFactorialBounded besselCoeff := by
  intro k
  have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  rw [besselCoeff, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow, abs_pow,
    Nat.abs_cast, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), div_div, one_div]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (k.factorial : ℝ))]

private lemma besselJZero_eq_powerSum (x : ℝ) : besselJZero x = powerSum besselCoeff (x ^ 2) := by
  refine tsum_congr fun k ↦ ?_
  have h : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  rw [besselCoeff, div_pow x, h, pow_mul]
  ring

/-- The Bessel function `J₀` is smooth. -/
theorem contDiff_besselJZero {n : ℕ∞} : ContDiff ℝ n besselJZero := by
  rw [funext besselJZero_eq_powerSum]
  exact isFactorialBounded_besselCoeff.contDiff.comp (contDiff_id.pow 2)

/-- `J₀ x` is a smooth function of `x²`. -/
theorem exists_besselJZero_eq :
    ∃ H : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ x, besselJZero x = H (x ^ 2) :=
  ⟨_, isFactorialBounded_besselCoeff.contDiff, besselJZero_eq_powerSum⟩

/-- The equation `4 s H'' + 4 H' + H = 0` of the series of `J₀` in the variable `s = x²`. -/
private lemma powerSum_besselCoeff_ode (s : ℝ) :
    4 * s * powerSum (derivCoeff (derivCoeff besselCoeff)) s +
      4 * powerSum (derivCoeff besselCoeff) s + powerSum besselCoeff s = 0 := by
  have h0 := isFactorialBounded_besselCoeff
  have h1 := h0.derivCoeff
  have h2 := h1.derivCoeff
  have hrec : ∀ m : ℕ, 4 * ((m : ℝ) + 1) ^ 2 * besselCoeff (m + 1) + besselCoeff m = 0 := by
    intro m
    simp only [besselCoeff, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring
  set a : ℕ → ℝ := fun m ↦ m * derivCoeff besselCoeff m * s ^ m
  have ha : ∀ k, a (k + 1) = s * (derivCoeff (derivCoeff besselCoeff) k * s ^ k) := by
    intro k
    simp only [a, derivCoeff]
    push_cast
    ring
  have hsa : Summable a := by
    rw [← summable_nat_add_iff 1]
    simp only [ha]
    exact (h2.summable s).mul_left s
  have hs2 : s * powerSum (derivCoeff (derivCoeff besselCoeff)) s = ∑' m, a m := by
    rw [hsa.tsum_eq_zero_add]
    simp only [ha, powerSum, tsum_mul_left]
    simp [a]
  rw [mul_assoc, hs2, powerSum, powerSum, ← tsum_mul_left, ← tsum_mul_left,
    ← (hsa.mul_left 4).tsum_add ((h1.summable s).mul_left 4),
    ← ((hsa.mul_left 4).add ((h1.summable s).mul_left 4)).tsum_add (h0.summable s)]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  simp only [a, derivCoeff]
  linear_combination s ^ m * hrec m

private lemma hasDerivAt_powerSum_sq {c : ℕ → ℝ} (hc : IsFactorialBounded c) (x : ℝ) :
    HasDerivAt (fun y ↦ powerSum c (y ^ 2)) (powerSum (derivCoeff c) (x ^ 2) * (2 * x)) x := by
  have h := (hc.hasDerivAt (x ^ 2)).comp x (hasDerivAt_pow 2 x)
  simpa [Function.comp_def] using h

/-- **Bessel's equation.** -/
theorem besselJZero_ode (x : ℝ) :
    x * deriv (deriv besselJZero) x + deriv besselJZero x + x * besselJZero x = 0 := by
  have h0 := isFactorialBounded_besselCoeff
  have h1 := h0.derivCoeff
  have hd : deriv besselJZero =
      fun y ↦ powerSum (derivCoeff besselCoeff) (y ^ 2) * (2 * y) := by
    rw [funext besselJZero_eq_powerSum]
    exact funext fun y ↦ (hasDerivAt_powerSum_sq h0 y).deriv
  have hdd := (hasDerivAt_powerSum_sq h1 x).mul ((hasDerivAt_id' x).const_mul 2)
  have hdd' : deriv (deriv besselJZero) x =
      powerSum (derivCoeff (derivCoeff besselCoeff)) (x ^ 2) * (2 * x) * (2 * x) +
        powerSum (derivCoeff besselCoeff) (x ^ 2) * (2 * 1) := by
    rw [hd]
    exact hdd.deriv
  rw [hdd', hd, besselJZero_eq_powerSum]
  linear_combination x * powerSum_besselCoeff_ode (x ^ 2)

/-- The value of `J₀` at the origin. -/
theorem besselJZero_zero : besselJZero 0 = 1 := by
  rw [besselJZero_eq_powerSum, powerSum, tsum_eq_single 0]
  · simp [besselCoeff]
  · intro k hk
    simp [hk]

private lemma besselJZero_three_neg : besselJZero 3 < 0 := by
  set a : ℕ → ℝ := fun k ↦ (9 / 4) ^ k / (k.factorial : ℝ) ^ 2 with ha
  have hterm : ∀ k, besselCoeff k * (3 ^ 2) ^ k = (-1) ^ k * a k := by
    intro k
    have h : ((3 : ℝ) ^ 2) ^ k = (9 / 4) ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
    rw [besselCoeff, ha, h]
    field_simp
  have hsum : Summable fun k ↦ (-1) ^ k * a k := by
    exact (summable_congr hterm).1 (isFactorialBounded_besselCoeff.summable (3 ^ 2))
  have hanti : ∀ k, 1 ≤ k → a (k + 1) ≤ a k := by
    intro k hk
    have h : a (k + 1) = a k * ((9 / 4) / ((k : ℝ) + 1) ^ 2) := by
      simp only [ha, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [h]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    nlinarith
  set b : ℕ → ℝ := fun j ↦ (-1) ^ (j + 5) * a (j + 5) with hb
  have hsb : Summable b := (summable_nat_add_iff 5).2 hsum
  have heven : Summable fun j ↦ b (2 * j) := hsb.comp_injective fun i j h ↦ by omega
  have hodd : Summable fun j ↦ b (2 * j + 1) := hsb.comp_injective fun i j h ↦ by omega
  have htail : ∑' j, b j ≤ 0 := by
    rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
    refine tsum_nonpos fun j ↦ ?_
    have h1 : b (2 * j) = -a (2 * j + 5) := by
      simp only [hb]
      rw [Odd.neg_one_pow ⟨j + 2, by ring⟩]
      ring
    have h2 : b (2 * j + 1) = a (2 * j + 5 + 1) := by
      simp only [hb]
      rw [Even.neg_one_pow ⟨j + 3, by ring⟩, one_mul, show 2 * j + 1 + 5 = 2 * j + 5 + 1 by ring]
    rw [h1, h2]
    linarith [hanti (2 * j + 5) (by omega)]
  have hhead : ∑ k ∈ Finset.range 5, (-1) ^ k * a k < 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha, Nat.factorial]
    norm_num
  rw [besselJZero_eq_powerSum, powerSum]
  simp only [hterm]
  rw [← hsum.sum_add_tsum_nat_add 5]
  exact add_neg_of_neg_of_nonpos hhead htail

/-- `J₀` has a positive zero, and `besselZero` is the smallest one. -/
theorem isLeast_besselZero_aux : IsLeast {x : ℝ | 0 < x ∧ besselJZero x = 0} besselZero := by
  have hcont : Continuous besselJZero := (contDiff_besselJZero (n := 0)).continuous
  have heq : {x : ℝ | 0 < x ∧ besselJZero x = 0} = Ici 0 ∩ besselJZero ⁻¹' {0} := by
    ext x
    refine ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 fun h0 ↦ ?_, h.2⟩⟩
    have hx : besselJZero x = 0 := h.2
    rw [← h0, besselJZero_zero] at hx
    exact one_ne_zero hx
  have hne : {x : ℝ | 0 < x ∧ besselJZero x = 0}.Nonempty := by
    have h0 : (0 : ℝ) ∈ Ioo (besselJZero 3) (besselJZero 0) := by
      rw [besselJZero_zero]
      exact ⟨besselJZero_three_neg, one_pos⟩
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 3) hcont.continuousOn h0
    exact ⟨x, hx.1, hx0⟩
  have hbdd : BddBelow {x : ℝ | 0 < x ∧ besselJZero x = 0} := ⟨0, fun x hx ↦ hx.1.le⟩
  have hclosed : IsClosed {x : ℝ | 0 < x ∧ besselJZero x = 0} := by
    rw [heq]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hcont)
  exact hclosed.isLeast_csInf hne hbdd

/-- `J₀` is positive before its first zero. -/
theorem besselJZero_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < besselZero) : 0 < besselJZero x := by
  have hc : Continuous besselJZero := (contDiff_besselJZero (n := 0)).continuous
  by_contra h
  have h0 : (0 : ℝ) ∈ Icc (besselJZero x) (besselJZero 0) := by
    rw [besselJZero_zero]
    exact ⟨not_lt.1 h, zero_le_one⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx0 hc.continuousOn h0
  have hy1 : 0 < y := by
    refine hy.1.lt_of_ne fun e ↦ ?_
    rw [← e, besselJZero_zero] at hy0
    exact one_ne_zero hy0
  exact (hy.2.trans_lt hx).not_ge (isLeast_besselZero_aux.2 ⟨hy1, hy0⟩)

/-- The square of the norm of `J₀ (j₀ |z|)` in the unit disc, in polar coordinates, is positive. -/
theorem integral_besselJZero_sq_pos :
    0 < ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r := by
  have hc : Continuous besselJZero := (contDiff_besselJZero (n := 0)).continuous
  have hj := isLeast_besselZero_aux.1.1
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr ↦ ?_) one_pos
  have : 0 < besselJZero (besselZero * r) :=
    besselJZero_pos (mul_nonneg hj.le hr.1.le) (mul_lt_of_lt_one_right hj hr.2)
  have := hr.1
  positivity

/-- The energy of the first eigenfunction of the disc, in polar coordinates. -/
theorem integral_deriv_besselJZero_sq :
    ∫ r in (0 : ℝ)..1, deriv besselJZero (besselZero * r) ^ 2 * r =
      ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r := by
  obtain ⟨⟨hj, hj0⟩, -⟩ := isLeast_besselZero_aux
  have h2 : ContDiff ℝ 2 besselJZero := contDiff_besselJZero (n := 2)
  have h1 : ContDiff ℝ 1 (deriv besselJZero) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 h2).2.2
  have hd0 : ∀ x, HasDerivAt besselJZero (deriv besselJZero x) x := fun x ↦
    (h2.differentiable two_ne_zero x).hasDerivAt
  have hd1 : ∀ x, HasDerivAt (deriv besselJZero) (deriv (deriv besselJZero) x) x := fun x ↦
    (h1.differentiable one_ne_zero x).hasDerivAt
  have hc0 : Continuous fun r ↦ besselJZero (besselZero * r) :=
    h2.continuous.comp (continuous_const.mul continuous_id)
  have hc1 : Continuous fun r ↦ deriv besselJZero (besselZero * r) :=
    h1.continuous.comp (continuous_const.mul continuous_id)
  have hcA : Continuous fun r ↦ deriv besselJZero (besselZero * r) ^ 2 * r :=
    (hc1.pow 2).mul continuous_id
  have hcB : Continuous fun r ↦ besselJZero (besselZero * r) ^ 2 * r :=
    (hc0.pow 2).mul continuous_id
  set g : ℝ → ℝ := fun r ↦
    r * besselJZero (besselZero * r) * deriv besselJZero (besselZero * r) with hg
  have hderiv : ∀ r, HasDerivAt g (besselZero * (deriv besselJZero (besselZero * r) ^ 2 * r -
      besselJZero (besselZero * r) ^ 2 * r)) r := by
    intro r
    have hm : HasDerivAt (fun r ↦ besselZero * r) besselZero r := by
      simpa using (hasDerivAt_id' r).const_mul besselZero
    have h := ((hasDerivAt_id' r).mul ((hd0 _).comp r hm)).mul ((hd1 _).comp r hm)
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    linear_combination besselJZero (besselZero * r) * besselJZero_ode (besselZero * r)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r _ ↦ hderiv r) (((hcA.sub hcB).const_smul besselZero).intervalIntegrable 0 1)
  have hg1 : g 1 - g 0 = 0 := by simp [hg, hj0]
  rw [hg1, intervalIntegral.integral_const_mul, mul_eq_zero, intervalIntegral.integral_sub
    (hcA.intervalIntegrable 0 1) (hcB.intervalIntegrable 0 1)] at hint
  exact sub_eq_zero.1 (hint.resolve_left hj.ne')

end PolyaTchebotarev
