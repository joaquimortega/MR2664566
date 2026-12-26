/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.CircleFourier
public import PolyaTchebotarev.Welding.Energy

/-!
# Solutions of the linear problem

`IsFoldSolution σ z₀ a w`: the function `polarMap z₀ a` has finite Dirichlet integral near the
circle and its boundary values `w` are invariant under `σ`. Here are the basic properties:
holomorphy in the disc without the pole, finite Dirichlet integral away from the pole, and the
convergence in `L²` of the values on the circles of radius `ρ → 1` to `w`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {σ : ℝ → ℝ}

/-- The data of a solution of the linear problem: `polarMap z₀ a` has finite Dirichlet integral near
the circle and its boundary values `w` are invariant under `σ`. -/
structure IsFoldSolution (σ : ℝ → ℝ) (z₀ : ℂ) (a : ℕ → ℂ) (w : ℝ → ℂ) : Prop where
  norm_lt : ‖z₀‖ < 1
  coeff : HasPolarCoeff w z₀ a
  summable : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2
  invariant : ∀ᵐ θ, w (σ θ) = w θ

/-- The coefficients of a solution are square summable. -/
lemma IsFoldSolution.summable_norm_sq {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) : Summable fun m ↦ ‖a m‖ ^ 2 := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    ((summable_nat_add_iff 1).2 hs.summable)
  exact le_mul_of_one_le_left (sq_nonneg _) (by simp)

/-- The power series of a solution converges absolutely in the disc. -/
lemma IsFoldSolution.summable_norm_mul_pow {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m ↦ ‖a m‖ * r ^ m := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_summable_mul_sq hs.summable
  exact Summable.of_nonneg_of_le (fun m ↦ by positivity)
    (fun m ↦ mul_le_mul_of_nonneg_right (hB m) (by positivity))
    ((summable_geometric_of_lt_one hr hr1).mul_left B)

/-- The regular part `∑ a_m z^m` of a solution is holomorphic in the disc. -/
lemma IsFoldSolution.differentiableOn_tsum {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) :
    DifferentiableOn ℂ (fun z ↦ ∑' m : ℕ, a m * z ^ m) (ball 0 1) := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_summable_mul_sq hs.summable
  exact fun z hz ↦ (hasDerivAt_powerSeries hB
    (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt

/-- `polarMap z₀ a` is holomorphic in the disc without the pole. -/
theorem IsFoldSolution.differentiableOn {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) : DifferentiableOn ℂ (polarMap z₀ a) (ball 0 1 \ {z₀}) :=
  ((differentiableOn_id.sub_const z₀).inv
    fun z (hz : z ∈ ball (0 : ℂ) 1 \ {z₀}) ↦ sub_ne_zero.2 hz.2).add
      (hs.differentiableOn_tsum.mono sdiff_subset)

/-- The Dirichlet integral of `∑ a_m z^m` is finite. -/
theorem IsFoldSolution.lintegral_ne_top {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun z ↦ ∑' m : ℕ, a m * z ^ m) z‖ₑ ^ 2 ≠ ∞ := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_summable_mul_sq hs.summable
  exact lintegral_sq_deriv_powerSeries_ne_top hB hs.summable

/-- The Dirichlet integral of `F = polarMap z₀ a` away from the pole is finite. -/
lemma IsFoldSolution.setLIntegral_sq_deriv_ne_top {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) {U : Set ℂ} (hUm : MeasurableSet U) (hUb : U ⊆ ball 0 1) {r : ℝ}
    (hr : ‖z₀‖ < r) (hUr : ∀ z ∈ U, r ≤ ‖z‖) :
    ∫⁻ z in U, ‖deriv (polarMap z₀ a) z‖ₑ ^ 2 ≠ ∞ := by
  obtain ⟨B, hB⟩ := exists_norm_le_of_summable_mul_sq hs.summable
  set g : ℂ → ℂ := fun z ↦ ∑' m : ℕ, a m * z ^ m
  set C : ℝ≥0∞ := ENNReal.ofReal (((r - ‖z₀‖) ^ 2)⁻¹) with hC
  have hle : ∀ z ∈ U, ‖deriv (polarMap z₀ a) z‖ₑ ^ 2 ≤ 2 * (C ^ 2 + ‖deriv g z‖ₑ ^ 2) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hUb hz)
    have hdist : r - ‖z₀‖ ≤ ‖z - z₀‖ :=
      (sub_le_sub_right (hUr z hz) _).trans (norm_sub_norm_le _ _)
    have hpos : 0 < r - ‖z₀‖ := sub_pos.2 hr
    have hne : z - z₀ ≠ 0 := norm_pos_iff.1 (hpos.trans_le hdist)
    have hd : deriv (polarMap z₀ a) z = -1 / (z - z₀) ^ 2 + deriv g z :=
      ((((hasDerivAt_id z).sub_const z₀).inv hne).add
        (hasDerivAt_powerSeries hB hz1).differentiableAt.hasDerivAt).deriv
    have h1 : ‖-1 / (z - z₀) ^ 2‖ₑ ≤ C := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_div, norm_neg, norm_one, norm_pow, one_div]
      gcongr
    rw [hd]
    refine (pow_le_pow_left (eNorm_add_le _ _) 2).trans ?_
    refine (ennreal_add_sq_le _ _).trans ?_
    gcongr
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hUm hle)
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
    setLIntegral_const]
  refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [hC]))
      ((measure_mono hUb).trans_lt measure_ball_lt_top).ne
  · exact ne_top_of_le_ne_top hs.lintegral_ne_top (lintegral_mono_set hUb)

/-- The values of a solution on a circle around the pole are continuous. -/
lemma IsFoldSolution.continuous_circle {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) {ρ : ℝ} (hρ : ‖z₀‖ < ρ) (hρ1 : ρ < 1) :
    Continuous fun θ : ℝ ↦ polarMap z₀ a (ρ * cis θ) := by
  have hn (θ : ℝ) := norm_ofReal_mul_cis ((norm_nonneg _).trans hρ.le) θ
  refine hs.differentiableOn.continuousOn.comp_continuous
    (continuous_const.mul continuous_cis) fun θ ↦
      ⟨mem_ball_zero_iff.2 ((hn θ).trans_lt hρ1), fun h ↦ ?_⟩
  exact (hρ.trans_eq (hn θ).symm).ne' (congrArg norm h)

/-! ### The values on the circles -/

/-- The Fourier series of `polarMap z₀ a` on a circle that encloses the pole. -/
private lemma polarMap_circle {z₀ : ℂ} {a : ℕ → ℂ} {ρ : ℝ} (hρ : ‖z₀‖ < ρ) (θ : ℝ) :
    polarMap z₀ a (ρ * cis θ) =
      (∑' m : ℕ, z₀ ^ m * ((ρ : ℂ)⁻¹) ^ (m + 1) * cis ((-(m + 1) : ℤ) * θ)) +
        ∑' m : ℕ, a m * (ρ : ℂ) ^ m * cis ((m : ℤ) * θ) := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  set x : ℂ := ρ * cis θ with hx
  have hxn : ‖x‖ = ρ := norm_ofReal_mul_cis hρ0.le θ
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hxn ▸ hρ0)
  have hq : ‖z₀ / x‖ < 1 := by rwa [norm_div, hxn, div_lt_one hρ0]
  rw [polarMap]
  congr 1
  · have h1 : (x - z₀)⁻¹ = x⁻¹ * (1 - z₀ / x)⁻¹ := by
      rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hx0]
    rw [h1, ← tsum_geometric_of_norm_lt_one hq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have e : cis ((-(m + 1) : ℤ) * θ) = ((cis θ)⁻¹) ^ (m + 1) := by
      rw [cis_intCast_mul, zpow_neg, ← Nat.cast_add_one, zpow_natCast, inv_pow]
    rw [e, hx]
    simp only [pow_succ, inv_pow, div_eq_mul_inv, mul_pow, mul_inv]
    ring
  · refine tsum_congr fun m ↦ ?_
    have e : cis ((m : ℤ) * θ) = cis θ ^ m := by rw [cis_intCast_mul, zpow_natCast]
    rw [e, hx, mul_pow, mul_assoc]

/-- The coefficients of the difference between the values on the circle of radius `ρ` and the
boundary values. -/
private lemma circleCoeff_polarMap_sub {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) {ρ : ℝ} (hρ : ‖z₀‖ < ρ) (hρ1 : ρ < 1) :
    (∀ m : ℕ, circleCoeff (fun θ ↦ polarMap z₀ a (ρ * cis θ) - w θ) m =
      a m * ((ρ : ℂ) ^ m - 1)) ∧
    ∀ m : ℕ, circleCoeff (fun θ ↦ polarMap z₀ a (ρ * cis θ) - w θ) (-(m + 1)) =
      z₀ ^ m * (((ρ : ℂ)⁻¹) ^ (m + 1) - 1) := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have h1 : Summable fun m : ℕ ↦ ‖z₀ ^ m * ((ρ : ℂ)⁻¹) ^ (m + 1)‖ := by
    refine ((summable_geometric_of_lt_one (by positivity : 0 ≤ ‖z₀‖ * ρ⁻¹)
      (by rwa [← div_eq_mul_inv, div_lt_one hρ0])).mul_right ρ⁻¹).congr fun m ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hρ0.le,
      mul_pow, pow_succ, mul_assoc]
  have h2 : Summable fun m : ℕ ↦ ‖a m * (ρ : ℂ) ^ m‖ := by
    simpa [abs_of_pos hρ0] using hs.summable_norm_mul_pow hρ0.le hρ1
  have hcont : ∀ (c : ℕ → ℂ) (k : ℕ → ℤ), (Summable fun m ↦ ‖c m‖) →
      Continuous fun θ : ℝ ↦ ∑' m, c m * cis (k m * θ) := fun c k hc ↦
    continuous_tsum (fun m ↦ continuous_const.mul (continuous_cis.comp (by fun_prop))) hc
      fun m θ ↦ by rw [norm_mul, norm_cis, mul_one]
  have hsplit : ∀ n : ℤ, circleCoeff (fun θ ↦ polarMap z₀ a (ρ * cis θ) - w θ) n =
      (∑' m : ℕ, if (-(m + 1) : ℤ) = n then z₀ ^ m * ((ρ : ℂ)⁻¹) ^ (m + 1) else 0) +
        (∑' m : ℕ, if (m : ℤ) = n then a m * (ρ : ℂ) ^ m else 0) - circleCoeff w n := by
    intro n
    have i1 := (hcont _ (fun m ↦ -(m + 1)) h1).intervalIntegrable (μ := volume) 0 (2 * π)
    have i2 := (hcont _ (fun m ↦ m) h2).intervalIntegrable (μ := volume) 0 (2 * π)
    rw [← circleCoeff_tsum h1 (fun m ↦ -(m + 1)), ← circleCoeff_tsum h2 (fun m ↦ m),
      ← circleCoeff_add i1 i2,
      ← circleCoeff_sub (i1.add i2) (intervalIntegrable_of_memLp_turn hs.coeff.memLp)]
    simp only [polarMap_circle hρ]
  constructor
  · intro m
    have e1 : ∀ j : ℕ, (-(j + 1) : ℤ) ≠ m := fun j ↦ by omega
    rw [hsplit, hs.coeff.coeff_nat]
    simp only [e1, ite_false, tsum_zero, zero_add, Nat.cast_inj]
    rw [tsum_ite_eq]
    ring
  · intro m
    have e1 : ∀ j : ℕ, (j : ℤ) ≠ -(m + 1) := fun j ↦ by omega
    rw [hsplit, hs.coeff.coeff_neg]
    simp only [e1, ite_false, tsum_zero, add_zero, neg_inj, add_left_inj, Nat.cast_inj]
    rw [tsum_ite_eq]
    ring

/-- The limit of the two series of coefficients of the difference. -/
private lemma tendsto_tsum_sq_coeff {z₀ : ℂ} {a : ℕ → ℂ} (hz1 : ‖z₀‖ < 1)
    (hsa : Summable fun m : ℕ ↦ ‖a m‖ ^ 2) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun j ↦ (∑' m : ℕ, ‖a m * ((ρ j : ℂ) ^ m - 1)‖ ^ 2) +
      ∑' m : ℕ, ‖z₀ ^ m * (((ρ j : ℂ)⁻¹) ^ (m + 1) - 1)‖ ^ 2) atTop (𝓝 0) := by
  have hρ0 : ∀ j, 0 < ρ j := fun j ↦ (hρ j).1
  have hρc : Tendsto (fun j ↦ (ρ j : ℂ)) atTop (𝓝 1) := by
    simpa using! (continuous_ofReal.tendsto 1).comp hρ1
  have h1 : Tendsto (fun j ↦ ∑' m : ℕ, ‖a m * ((ρ j : ℂ) ^ m - 1)‖ ^ 2) atTop
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m ↦ 4 * ‖a m‖ ^ 2)
      (hsa.mul_left 4) (fun m ↦ ?_) (Eventually.of_forall fun j m ↦ ?_)
    · simpa using (((hρc.pow m).sub_const 1).const_mul (a m)).norm.pow 2
    have h2 : ‖(ρ j : ℂ) ^ m - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_real, Real.norm_of_nonneg (hρ0 j).le, norm_one]
      linarith [pow_le_one₀ (n := m) (hρ0 j).le (hρ j).2.le]
    rw [norm_pow, norm_norm, norm_mul, mul_pow, mul_comm (4 : ℝ),
      show (4 : ℝ) = 2 ^ 2 by norm_num]
    gcongr
  set q : ℝ := (‖z₀‖ + 1) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hzq : ‖z₀‖ < q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have h2 : Tendsto (fun j ↦ ∑' m : ℕ, ‖z₀ ^ m * (((ρ j : ℂ)⁻¹) ^ (m + 1) - 1)‖ ^ 2) atTop
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m ↦ (2 * q⁻¹ * (‖z₀‖ * q⁻¹) ^ m) ^ 2) ?_ (fun m ↦ ?_) ?_
    · have h3 : (‖z₀‖ * q⁻¹) ^ 2 < 1 :=
        pow_lt_one₀ (by positivity) (by rwa [← div_eq_mul_inv, div_lt_one hq0]) two_ne_zero
      refine ((summable_geometric_of_lt_one (by positivity) h3).mul_left
        ((2 * q⁻¹) ^ 2)).congr fun m ↦ ?_
      rw [mul_pow (2 * q⁻¹), ← pow_mul, ← pow_mul, mul_comm 2 m]
    · simpa using ((((hρc.inv₀ one_ne_zero).pow (m + 1)).sub_const 1).const_mul
        (z₀ ^ m)).norm.pow 2
    filter_upwards [hρ1.eventually_const_lt hq1] with j hj m
    have h4 : (ρ j)⁻¹ ≤ q⁻¹ := inv_anti₀ hq0 hj.le
    have h5 : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).2 hq1.le
    have h6 : ‖((ρ j : ℂ)⁻¹) ^ (m + 1) - 1‖ ≤ 2 * q⁻¹ ^ (m + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_inv, norm_real, Real.norm_of_nonneg (hρ0 j).le, norm_one, two_mul]
      exact add_le_add (pow_le_pow_left₀ (inv_nonneg.2 (hρ0 j).le) h4 _) (one_le_pow₀ h5)
    rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    rw [mul_pow, pow_succ q⁻¹]
    ring
  have h := h1.add h2
  simp only [tsum_zero, add_zero] at h
  exact h

/-- The values of `polarMap z₀ a` on the circles tend to the boundary values in `L²`. -/
lemma IsFoldSolution.tendsto_lintegral_circle_sub {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) {ρ : ℕ → ℝ} (hρ : ∀ j, ‖z₀‖ < ρ j ∧ ρ j < 1)
    (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖polarMap z₀ a (ρ j * cis θ) - w θ‖ₑ ^ 2)
      atTop (𝓝 0) := by
  set f : ℕ → ℝ → ℂ := fun j θ ↦ polarMap z₀ a (ρ j * cis θ) - w θ with hf
  have hρ0 : ∀ j, 0 < ρ j := fun j ↦ (norm_nonneg _).trans_lt (hρ j).1
  have hmem : ∀ j, MemLp (f j) 2 (volume.restrict (Ioc 0 (2 * π))) := fun j ↦
    (memLp_turn_of_continuous (hs.continuous_circle (hρ j).1 (hρ j).2)).sub hs.coeff.memLp
  have hpars := fun j ↦ hasSum_sq_circleCoeff (hmem j)
  have htend : Tendsto (fun j ↦ ∑' n : ℤ, ‖circleCoeff (f j) n‖ ^ 2) atTop (𝓝 0) := by
    have hco := fun j ↦ circleCoeff_polarMap_sub hs (hρ j).1 (hρ j).2
    refine (tendsto_tsum_sq_coeff hs.norm_lt hs.summable_norm_sq (fun j ↦ ⟨hρ0 j, (hρ j).2⟩)
      hρ1).congr
      fun j ↦ ?_
    have s1 : Summable fun m : ℕ ↦ ‖circleCoeff (f j) m‖ ^ 2 :=
      (hpars j).summable.comp_injective Nat.cast_injective
    have s2 : Summable fun m : ℕ ↦ ‖circleCoeff (f j) (-(m + 1))‖ ^ 2 :=
      (hpars j).summable.comp_injective (i := fun m : ℕ ↦ (-(m + 1) : ℤ)) fun x y h ↦ by
        simpa using h
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ ‖circleCoeff (f j) n‖ ^ 2) s1 s2]
    simp only [hf, (hco j).1, (hco j).2]
  have hlin : ∀ j, ∫⁻ θ in Ioc 0 (2 * π), ‖f j θ‖ₑ ^ 2 =
      ENNReal.ofReal (2 * π * ∑' n : ℤ, ‖circleCoeff (f j) n‖ ^ 2) := by
    intro j
    rw [(hpars j).tsum_eq, mul_inv_cancel_left₀ Real.two_pi_pos.ne',
      lintegral_turn_eNorm_sq (hmem j)]
  change Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖f j θ‖ₑ ^ 2) atTop (𝓝 0)
  simp_rw [hlin]
  simpa using ENNReal.tendsto_ofReal (htend.const_mul (2 * π))

end PolyaTchebotarev
