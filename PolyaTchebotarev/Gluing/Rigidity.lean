/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.Continuity
public import PolyaTchebotarev.Gluing.DirichletIntegral
public import PolyaTchebotarev.Extremal.Crossing
public import PolyaTchebotarev.Welding.Crossing
public import PolyaTchebotarev.Welding.Energy
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral
public import TauCeti.Analysis.Complex.Conformal.ArcConstancy

/-!
# The glued map of a bi-Lipschitz fold is a conformal map onto the complement of an arc

`IsFoldMap σ F c`: `F = c / z + h`, continuous on the closed disc without the origin, invariant
under `σ` on the circle, and with finite Dirichlet integral near the circle.

* `IsFold.eq_of_invariant`: a holomorphic function with these properties (without pole) is constant;
* `IsFold.exists_isFoldMap`, `IsFold.isFoldMap_unique`;
* `IsFoldMap.injOn`, `IsFoldMap.eq_or_eq`: `F` is injective in the disc, and on the circle it
  identifies only the points that correspond by `σ`;
* `IsFoldMap.image_eq`: `F` is onto the plane.

The injectivity is an identity between the solution `G` with pole at `z₀` and `F`:
`(F - F z₀) G = α F + β`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {σ : ℝ → ℝ} {L : ℝ≥0} {F : ℂ → ℂ} {c : ℂ}

/-- `F = c / z + h`, `c ≠ 0`, is continuous on the closed disc without the origin, has finite
Dirichlet integral near the circle, and its values on the circle are invariant under `σ`. -/
structure IsFoldMap (σ : ℝ → ℝ) (F : ℂ → ℂ) (c : ℂ) : Prop where
  /-- The pole at `0` is a true pole. -/
  ne_zero : c ≠ 0
  /-- `F` is `c / z` plus a regular part with finite Dirichlet integral. -/
  exists_eq : ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ DifferentiableOn ℂ h (ball 0 1) ∧
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv h z‖ₑ ^ 2 ≠ ∞ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F z = c / z + h z
  /-- The values on the circle are invariant under the fold. -/
  glue : ∀ θ, F (cis (σ θ)) = F (cis θ)

/-! ### The Dirichlet integral of a power series -/

/-- Bessel's inequality on a circle for a convergent power series. -/
private lemma le_integral_norm_sq_tsum_circle {b : ℕ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : Summable fun i ↦ ‖b i‖ * ρ ^ i) (N : ℕ) :
    2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i)
      ≤ ∫ θ in -π..π, ‖∑' i, b i * circleMap 0 ρ θ ^ i‖ ^ 2 := by
  have hnorm : ∀ (θ : ℝ) i, ‖b i * circleMap 0 ρ θ ^ i‖ = ‖b i‖ * ρ ^ i := by
    intro θ i
    rw [norm_mul, norm_pow, norm_circleMap_zero, abs_of_nonneg hρ]
  have hlim : Tendsto
      (fun M ↦ ∫ θ in -π..π, ‖∑ i ∈ Finset.range M, b i * circleMap 0 ρ θ ^ i‖ ^ 2) atTop
      (𝓝 (∫ θ in -π..π, ‖∑' i, b i * circleMap 0 ρ θ ^ i‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (∑' i, ‖b i‖ * ρ ^ i) ^ 2) (.of_forall fun M ↦ ?_) (.of_forall fun M ↦ ?_)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine ae_of_all _ fun θ _ ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      refine (norm_sum_le _ _).trans ?_
      simp only [hnorm]
      exact hb.sum_le_tsum _ fun i _ ↦ by positivity
    · have hs : Summable fun i ↦ b i * circleMap 0 ρ θ ^ i :=
        Summable.of_norm_bounded hb fun i ↦ (hnorm θ i).le
      exact (hs.hasSum.tendsto_sum_nat.norm).pow 2
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  rw [integral_norm_sq_sum_circle]
  gcongr

/-- The integral in polar coordinates of the lower bound of Bessel's inequality. -/
private lemma integral_mul_sum_sq (b : ℕ → ℂ) (N : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ * (2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i))
      = π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 / (i + 1) := by
  have h1 : ∀ ρ : ℝ, ρ * (2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i))
      = ∑ i ∈ Finset.range N, 2 * π * ‖b i‖ ^ 2 * ρ ^ (2 * i + 1) := by
    intro ρ
    simp only [Finset.mul_sum]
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

/-- A lower bound for the integral over the disc of the square of a power series. -/
private lemma ofReal_le_lintegral_sq_tsum {b : ℕ → ℂ}
    (hb : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable fun i ↦ ‖b i‖ * ρ ^ i) {g : ℂ → ℂ}
    (hg : Measurable g) (hgb : ∀ z ∈ ball (0 : ℂ) 1, g z = ∑' i, b i * z ^ i) (N : ℕ) :
    ENNReal.ofReal (π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 / (i + 1))
      ≤ ∫⁻ z in ball (0 : ℂ) 1, ‖g z‖ₑ ^ 2 := by
  set G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator fun z ↦ ‖g z‖ₑ ^ 2 with hG
  have hGm : Measurable G := (hg.eNorm.pow_const 2).indicator measurableSet_ball
  set S : ℝ → ℝ := fun ρ ↦ ρ * (2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i)) with hS
  have hScont : Continuous S := by fun_prop
  have hin : ∀ ρ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (S ρ) ≤ TauCeti.circleLIntegral G 0 ρ := by
    intro ρ hρ
    have hρ0 := hρ.1.le
    have hmem : ∀ θ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
      intro θ
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ.1]
      exact hρ.2
    have hs := hb ρ hρ0 hρ.2
    have hcont : Continuous fun θ ↦ ∑' i, b i * circleMap 0 ρ θ ^ i := by
      refine continuous_tsum (fun i ↦ by fun_prop) hs fun i θ ↦ ?_
      rw [norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hρ.1]
    rw [TauCeti.circleLIntegral_def, hS, ENNReal.ofReal_mul hρ0]
    gcongr
    refine (ENNReal.ofReal_le_ofReal (le_integral_norm_sq_tsum_circle hρ0 hs N)).trans_eq ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun θ ↦ ?_
      rw [hG, indicator_of_mem (hmem θ), hgb _ (hmem θ), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    · exact (hcont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact ae_of_all _ fun θ ↦ sq_nonneg _
  rw [← lintegral_indicator measurableSet_ball, ← hG,
    ← TauCeti.lintegral_circleLIntegral_eq_lintegral hGm 0]
  refine le_trans (le_of_eq ?_) ((setLIntegral_mono' measurableSet_Ioo hin).trans
    (lintegral_mono_set Ioo_subset_Ioi_self))
  rw [← integral_mul_sum_sq, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
    (hScont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
  have := hρ.1.le
  simp only [hS, Pi.zero_apply]
  positivity

/-- If `∑ a_m z^m` has finite Dirichlet integral in the disc, then `∑ m |a_m|² < ∞`. This is the
converse of `lintegral_sq_deriv_powerSeries_ne_top`. -/
lemma summable_mul_sq_of_lintegral_sq_deriv_ne_top {a : ℕ → ℂ} {B : ℝ} (hB : ∀ m, ‖a m‖ ≤ B)
    (hE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2 ≠ ∞) :
    Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2 := by
  set b : ℕ → ℂ := fun i ↦ a (i + 1) * (i + 1) with hb
  have hbs : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable fun i ↦ ‖b i‖ * ρ ^ i := by
    intro ρ hρ0 hρ1
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := ρ) (by rwa [Real.norm_of_nonneg hρ0])).add (summable_geometric_of_lt_one hρ0 hρ1)
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (h1.mul_left B)
    have hi : ‖(i : ℂ) + 1‖ = i + 1 := by exact_mod_cast Complex.norm_natCast (i + 1)
    calc ‖b i‖ * ρ ^ i = ‖a (i + 1)‖ * (i + 1) * ρ ^ i := by rw [hb, norm_mul, hi]
      _ ≤ B * (i + 1) * ρ ^ i := by gcongr; exact hB _
      _ = B * ((i : ℝ) ^ 1 * ρ ^ i + ρ ^ i) := by ring
  have hbound : ∀ N, ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 / (i + 1)
      ≤ (∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2).toReal / π := by
    intro N
    have h := ofReal_le_lintegral_sq_tsum hbs (measurable_deriv (fun y ↦ ∑' m, a m * y ^ m))
      (fun z hz ↦ (hasDerivAt_powerSeries hB (mem_ball_zero_iff.1 hz)).deriv) N
    rw [le_div_iff₀' Real.pi_pos]
    exact (ENNReal.ofReal_le_iff_le_toReal hE).1 h
  have hsum := summable_of_sum_range_le (fun i ↦ by positivity) hbound
  refine (summable_nat_add_iff 1).1 (hsum.congr fun i ↦ ?_)
  have hi : ‖(i : ℂ) + 1‖ = i + 1 := by exact_mod_cast Complex.norm_natCast (i + 1)
  have : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [hb, norm_mul, hi]
  push_cast
  field_simp

/-! ### Uniqueness -/

/-- A function continuous on the closed disc and holomorphic inside has boundary values with the
Fourier coefficients given by its Taylor expansion. -/
private lemma exists_taylor_coeff {P : ℂ → ℂ} (hc : ContinuousOn P (closedBall 0 1))
    (hd : DifferentiableOn ℂ P (ball 0 1)) :
    ∃ a : ℕ → ℂ, (∀ m : ℕ, circleCoeff (fun θ ↦ P (cis θ)) m = a m) ∧
      (∀ n : ℕ, circleCoeff (fun θ ↦ P (cis θ)) (-(n + 1)) = 0) ∧
      EqOn P (fun z ↦ ∑' m : ℕ, a m * z ^ m) (ball 0 1 \ {0}) := by
  set F : ℂ → ℂ := fun z ↦ 1 / z + P z with hF
  have hFc : ContinuousOn F (closedBall 0 1 \ {0}) :=
    (continuousOn_const.div continuousOn_id
      fun z (hz : z ∈ closedBall (0 : ℂ) 1 \ {0}) ↦ hz.2).add (hc.mono sdiff_subset)
  obtain ⟨a, ha, hFa⟩ := hasBoundaryCoeff_of_continuousOn
    (F := F) (c := 1) ⟨one_ne_zero, P, hd, fun z _ ↦ rfl⟩ hFc
  have hcis0 : ∀ θ, cis θ ≠ 0 := fun θ ↦ norm_pos_iff.1 (by simp [norm_cis])
  have hFw : Continuous fun θ ↦ F (cis θ) :=
    hFc.comp_continuous continuous_cis fun θ ↦ ⟨by simp [norm_cis], hcis0 θ⟩
  have hkey : ∀ n : ℤ, circleCoeff (fun θ ↦ P (cis θ)) n
      = (2 * π : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, F (cis θ) * cis (-(n * θ)))
        - if n = -1 then 1 else 0 := by
    intro n
    have hpt : ∀ θ : ℝ, P (cis θ) * cis (-(n * θ))
        = F (cis θ) * cis (-(n * θ)) - cis ((-(n + 1) : ℤ) * θ) := by
      intro θ
      have h1 : 1 / cis θ * cis (-(n * θ)) = cis ((-(n + 1) : ℤ) * θ) := by
        simp only [cis, one_div, ← Complex.exp_neg, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [hF, ← h1]
      ring
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ F (cis θ) * cis (-(n * θ))) volume 0 (2 * π) :=
      (hFw.mul (continuous_cis.comp (by fun_prop))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ cis ((-(n + 1) : ℤ) * θ)) volume 0 (2 * π) :=
      (continuous_cis.comp (by fun_prop)).intervalIntegrable _ _
    rw [circleCoeff]
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub hi1 hi2, integral_cis_intCast, mul_sub]
    congr 1
    by_cases hn : n = -1
    · have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      rw [ite_eq_left (by omega), ite_eq_left hn, inv_mul_cancel₀ this]
    · rw [ite_eq_right (by omega), ite_eq_right hn, mul_zero]
  refine ⟨a, fun m ↦ ?_, fun n ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hkey, ite_eq_right (by omega), sub_zero, ← ha.coeff_nat m]
    simp only [Int.cast_natCast]
  · rw [hkey]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := ha.coeff_neg_one
      simp only [Nat.cast_zero, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        neg_neg, ite_true]
      rw [h1, sub_self]
    · rw [ite_eq_right (by omega), sub_zero]
      have h1 := ha.coeff_neg (n + 1) (by omega)
      have h2 : ∀ θ : ℝ, -(((-((n : ℤ) + 1) : ℤ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ := by
        intro θ
        push_cast
        ring
      simp_rw [h2]
      rw [h1, mul_zero]
  · have h1 := hFa z hz
    rw [hF, laurentMap] at h1
    exact add_left_cancel h1

/-- A holomorphic function with finite Dirichlet integral, continuous on the closed disc and
invariant under the fold on the circle is constant. -/
theorem IsFold.eq_of_invariant (h : IsFold σ L) {P : ℂ → ℂ} (hc : ContinuousOn P (closedBall 0 1))
    (hd : DifferentiableOn ℂ P (ball 0 1)) (hE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv P z‖ₑ ^ 2 ≠ ∞)
    (hσ : ∀ θ, P (cis (σ θ)) = P (cis θ)) : ∀ z ∈ closedBall (0 : ℂ) 1, P z = P 0 := by
  obtain ⟨a, hnat, hneg, hPa⟩ := exists_taylor_coeff hc hd
  set w : ℝ → ℂ := fun θ ↦ P (cis θ) with hw
  have hwc : Continuous w := hc.comp_continuous continuous_cis fun θ ↦ by simp [norm_cis]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  have hwM : ∀ θ, ‖w θ‖ ≤ M := fun θ ↦ hM _ (by simp [norm_cis])
  have haM : ∀ m, ‖a m‖ ≤ M := by
    intro m
    have h1 : ‖∫ θ in (0 : ℝ)..2 * π, w θ * cis (-(((m : ℤ) : ℝ) * θ))‖
        ≤ M * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      rw [norm_mul, norm_cis, mul_one]
      exact hwM θ
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h1
    rw [← hnat m, circleCoeff, norm_mul, norm_inv,
      show ‖(2 * π : ℂ)‖ = 2 * π by
        rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg Real.two_pi_pos.le],
      inv_mul_le_iff₀ Real.two_pi_pos, mul_comm (2 * π)]
    exact h1
  set S : ℂ → ℂ := fun z ↦ ∑' m : ℕ, a m * z ^ m with hS
  have hSc : ContinuousOn S (ball 0 1) := fun z hz ↦
    (hasDerivAt_powerSeries haM (mem_ball_zero_iff.1 hz)).continuousAt.continuousWithinAt
  have hPS : EqOn P S (ball 0 1) :=
    hPa.of_subset_closure (hd.continuousOn) hSc sdiff_subset
      ((dense_compl_singleton 0).open_subset_closure_inter isOpen_ball)
  have hsum : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2 := by
    refine summable_mul_sq_of_lintegral_sq_deriv_ne_top haM (ne_of_eq_of_ne ?_ hE)
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [← (hPS.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  have hper : Function.Periodic w (2 * π) := fun θ ↦ by simp only [hw, cis_add_two_pi]
  have ha0 := h.coeff_eq_zero hper
    (MemLp.of_bound hwc.aestronglyMeasurable M (ae_of_all _ hwM)) hnat hneg hsum
    (ae_of_all _ hσ)
  have hconst : EqOn P (fun _ ↦ a 0) (ball 0 1) := by
    intro z hz
    rw [hPS hz, hS]
    refine (tsum_eq_single 0 fun m hm ↦ ?_).trans (by rw [pow_zero, mul_one])
    rw [ha0 m (Nat.pos_of_ne_zero hm), zero_mul]
  have hcl : EqOn P (fun _ ↦ a 0) (closedBall 0 1) :=
    hconst.of_subset_closure hc continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).ge
  intro z hz
  rw [hcl hz, hcl (mem_closedBall_self zero_le_one)]

/-- Existence of the glued map. -/
theorem IsFold.exists_isFoldMap (h : IsFold σ L) : ∃ F, IsFoldMap σ F 1 := by
  obtain ⟨g, hgc, hgd, hgE, hg⟩ := h.exists_continuous_solution (z₀ := 0) (by simp)
  refine ⟨fun z ↦ 1 / z + g z, one_ne_zero, ⟨g, hgc, hgd, hgE, fun z _ ↦ rfl⟩, fun θ ↦ ?_⟩
  simpa only [one_div, sub_zero] using hg θ

/-- A point of the circle belongs to the closed disc without the origin. -/
lemma cis_mem_closedBall_sdiff (θ : ℝ) : cis θ ∈ closedBall (0 : ℂ) 1 \ {0} :=
  ⟨by simp [norm_cis], norm_pos_iff.1 (by simp [norm_cis] : 0 < ‖cis θ‖)⟩

/-- Uniqueness of the glued map up to affine maps. -/
theorem IsFold.isFoldMap_unique (h : IsFold σ L) (hF : IsFoldMap σ F c) {G : ℂ → ℂ} {d : ℂ}
    (hG : IsFoldMap σ G d) :
    ∃ b : ℂ, ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, G z = d / c * F z + b := by
  obtain ⟨f, hfc, hfd, hfE, hfF⟩ := hF.exists_eq
  obtain ⟨g, hgc, hgd, hgE, hgG⟩ := hG.exists_eq
  set P : ℂ → ℂ := fun z ↦ g z + -(d / c) * f z with hP
  have hPF : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, G z = d / c * F z + P z := by
    intro z hz
    have hc := hF.ne_zero
    have hz0 : z ≠ 0 := hz.2
    rw [hgG z hz, hfF z hz, hP]
    field_simp
    ring
  have hEm : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ -(d / c) * f y) z‖ₑ ^ 2 ≠ ∞ := by
    refine lintegral_sq_deriv_ne_top_of_le measurableSet_ball hfE hfE (A := ‖d / c‖) (B := 0)
      fun z _ ↦ ?_
    rw [deriv_const_mul_field, norm_mul, norm_neg, zero_mul, add_zero]
  have hPE := lintegral_sq_deriv_add_ne_top measurableSet_ball
    (fun z hz ↦ hgd.differentiableAt (isOpen_ball.mem_nhds hz))
    (fun z hz ↦ (hfd.differentiableAt (isOpen_ball.mem_nhds hz)).const_mul _) hgE hEm
  have hconst := h.eq_of_invariant (P := P) (hgc.add (continuousOn_const.mul hfc))
    (hgd.add (hfd.const_mul _)) hPE fun θ ↦ by
      have h1 := hPF _ (cis_mem_closedBall_sdiff (σ θ))
      rw [hF.glue, hG.glue, hPF _ (cis_mem_closedBall_sdiff θ)] at h1
      exact (add_left_cancel h1).symm
  exact ⟨P 0, fun z hz ↦ by rw [hPF z hz, hconst z hz.1]⟩

/-! ### Injectivity in the disc -/

/-- The divided difference `dslope f z₀` has finite Dirichlet integral near the circle when `f` is
bounded and has finite Dirichlet integral. -/
private lemma lintegral_sq_deriv_dslope_ne_top {f : ℂ → ℂ} (hfc : ContinuousOn f (closedBall 0 1))
    (hfd : DifferentiableOn ℂ f (ball 0 1)) (hfE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv f z‖ₑ ^ 2 ≠ ∞)
    {z₀ : ℂ} {r : ℝ} (hr : ‖z₀‖ < r) :
    ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 r, ‖deriv (dslope f z₀) z‖ₑ ^ 2 ≠ ∞ := by
  set s := ball (0 : ℂ) 1 \ closedBall 0 r
  have hsm : MeasurableSet s := measurableSet_ball.diff measurableSet_closedBall
  have hso : IsOpen s := isOpen_ball.sdiff isClosed_closedBall
  have hδ : 0 < r - ‖z₀‖ := sub_pos.2 hr
  have hfar : ∀ z ∈ s, r - ‖z₀‖ ≤ ‖z - z₀‖ := by
    intro z hz
    have h1 : r < ‖z‖ := by simpa using hz.2
    linarith [norm_sub_norm_le z z₀]
  have hne : ∀ z ∈ s, z - z₀ ≠ 0 := fun z hz ↦ norm_pos_iff.1 (hδ.trans_le (hfar z hz))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfc
  have hfds : ∀ z ∈ s, DifferentiableAt ℂ (fun y ↦ f y - f z₀) z := fun z hz ↦
    (hfd.differentiableAt (isOpen_ball.mem_nhds hz.1)).sub_const _
  have hsub : ∀ z ∈ s, DifferentiableAt ℂ (fun y ↦ y - z₀) z := fun z _ ↦ by fun_prop
  have hE1 : ∫⁻ z in s, ‖deriv (fun y ↦ f y - f z₀) z‖ₑ ^ 2 ≠ ∞ := by
    simp only [deriv_sub_const_fun]
    exact ne_top_of_le_ne_top hfE (lintegral_mono_set sdiff_subset)
  have hE2 : ∫⁻ z in s, ‖deriv (fun y ↦ y - z₀) z‖ₑ ^ 2 ≠ ∞ := by
    refine lintegral_sq_deriv_ne_top_of_norm_deriv_le hsm
      (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne) (C := 1) fun z _ ↦ ?_
    simp
  have hE3 : ∫⁻ z in s, ‖deriv (fun y ↦ (y - z₀)⁻¹) z‖ₑ ^ 2 ≠ ∞ :=
    lintegral_sq_deriv_inv_ne_top hsm hsub hE2 hδ hfar
  have hE := lintegral_sq_deriv_mul_ne_top hsm (g := fun y ↦ (y - z₀)⁻¹) hfds
    (fun z hz ↦ (hsub z hz).fun_inv (hne z hz)) hE1 hE3 (A := M + ‖f z₀‖) (B := (r - ‖z₀‖)⁻¹)
    (fun z hz ↦ (norm_sub_le _ _).trans
      (add_le_add (hM z (ball_subset_closedBall hz.1)) le_rfl))
    (fun z hz ↦ by
      rw [norm_inv]
      exact inv_anti₀ hδ (hfar z hz))
  refine ne_of_eq_of_ne (setLIntegral_congr_fun hsm fun z hz ↦ ?_) hE
  have heq : EqOn (dslope f z₀) (fun y ↦ (f y - f z₀) * (y - z₀)⁻¹) s := by
    intro y hy
    rw [dslope_of_ne f (sub_ne_zero.1 (hne y hy)), slope_def_field, div_eq_mul_inv]
  rw [(heq.eventuallyEq_of_mem (hso.mem_nhds hz)).deriv_eq]

/-- The data of the algebraic identity between a fold map `c / z + f` and a solution
`1 / (z - z₀) + g`: the holomorphic function `(F - F z₀) G - α F`. -/
private def auxMap (f g : ℂ → ℂ) (c z₀ w : ℂ) (z : ℂ) : ℂ :=
  c * dslope g 0 z + dslope f z₀ z + (f z - w) * g z - (g 0 - z₀⁻¹) * f z

/-- The identity `(F - F z₀) G = α F + auxMap`. -/
private lemma auxMap_eq {f g : ℂ → ℂ} {c z₀ z : ℂ} (hz : z ≠ 0) (hz₀ : z₀ ≠ 0) (hzz : z ≠ z₀) :
    auxMap f g c z₀ (c / z₀ + f z₀) z
      = (c / z + f z - (c / z₀ + f z₀)) * ((z - z₀)⁻¹ + g z)
        - (g 0 - z₀⁻¹) * (c / z + f z) := by
  have h1 : z - z₀ ≠ 0 := sub_ne_zero.2 hzz
  rw [auxMap, dslope_of_ne g hz, dslope_of_ne f hzz, slope_def_field, slope_def_field, sub_zero]
  field_simp
  ring

/-- `auxMap` satisfies the hypotheses of `IsFold.eq_of_invariant`, except the invariance. -/
private lemma auxMap_regular {f g : ℂ → ℂ} (hfc : ContinuousOn f (closedBall 0 1))
    (hfd : DifferentiableOn ℂ f (ball 0 1)) (hfE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv f z‖ₑ ^ 2 ≠ ∞)
    (hgc : ContinuousOn g (closedBall 0 1)) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hgE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv g z‖ₑ ^ 2 ≠ ∞) (c w : ℂ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ContinuousOn (auxMap f g c z₀ w) (closedBall 0 1) ∧
      DifferentiableOn ℂ (auxMap f g c z₀ w) (ball 0 1) ∧
      ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (auxMap f g c z₀ w) z‖ₑ ^ 2 ≠ ∞ := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have h1 : ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)
  have hcont : ContinuousOn (auxMap f g c z₀ w) (closedBall 0 1) := by
    have hg0 := (continuousOn_dslope (mem_of_superset h0 ball_subset_closedBall)).2
      ⟨hgc, hgd.differentiableAt h0⟩
    have hf0 := (continuousOn_dslope (mem_of_superset h1 ball_subset_closedBall)).2
      ⟨hfc, hfd.differentiableAt h1⟩
    exact (((continuousOn_const.mul hg0).add hf0).add
      ((hfc.sub continuousOn_const).mul hgc)).sub (continuousOn_const.mul hfc)
  have hdg := (differentiableOn_dslope h0).2 hgd
  have hdf := (differentiableOn_dslope h1).2 hfd
  have hdiff : DifferentiableOn ℂ (auxMap f g c z₀ w) (ball 0 1) :=
    (((hdg.const_mul c).add hdf).add ((hfd.sub_const w).mul hgd)).sub (hfd.const_mul _)
  refine ⟨hcont, hdiff, ?_⟩
  set r : ℝ := (1 + ‖z₀‖) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hrz : ‖z₀‖ < r := by rw [hr]; linarith
  have hr0 : ‖(0 : ℂ)‖ < r := by rw [norm_zero]; exact (norm_nonneg z₀).trans_lt hrz
  refine lintegral_sq_deriv_ne_top_of_annulus hdiff hr1 ?_
  set s := ball (0 : ℂ) 1 \ closedBall 0 r
  have hsm : MeasurableSet s := measurableSet_ball.diff measurableSet_closedBall
  have hat : ∀ {u : ℂ → ℂ}, DifferentiableOn ℂ u (ball 0 1) → ∀ z ∈ s, DifferentiableAt ℂ u z :=
    fun hu z hz ↦ hu.differentiableAt (isOpen_ball.mem_nhds hz.1)
  have hmono : ∀ {u : ℂ → ℂ}, ∫⁻ z in ball (0 : ℂ) 1, ‖deriv u z‖ₑ ^ 2 ≠ ∞ →
      ∫⁻ z in s, ‖deriv u z‖ₑ ^ 2 ≠ ∞ :=
    fun hu ↦ ne_top_of_le_ne_top hu (lintegral_mono_set sdiff_subset)
  have hmulc : ∀ {u : ℂ → ℂ} (a : ℂ), ∫⁻ z in s, ‖deriv u z‖ₑ ^ 2 ≠ ∞ →
      ∫⁻ z in s, ‖deriv (fun y ↦ a * u y) z‖ₑ ^ 2 ≠ ∞ := by
    intro u a hu
    refine lintegral_sq_deriv_ne_top_of_le hsm hu hu (A := ‖a‖) (B := 0) fun z _ ↦ ?_
    rw [deriv_const_mul_field, norm_mul, zero_mul, add_zero]
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfc
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgc
  have E1 := hmulc c (lintegral_sq_deriv_dslope_ne_top hgc hgd hgE hr0)
  have E2 := lintegral_sq_deriv_dslope_ne_top hfc hfd hfE hrz
  have E3 := lintegral_sq_deriv_mul_ne_top hsm (f := fun y ↦ f y - w) (g := g)
    (fun z hz ↦ (hat hfd z hz).sub_const _) (hat hgd)
    (by simp only [deriv_sub_const_fun]; exact hmono hfE) (hmono hgE) (A := Mf + ‖w‖) (B := Mg)
    (fun z hz ↦ (norm_sub_le _ _).trans
      (add_le_add (hMf z (ball_subset_closedBall hz.1)) le_rfl))
    (fun z hz ↦ hMg z (ball_subset_closedBall hz.1))
  have E4 := hmulc (-(g 0 - z₀⁻¹)) (hmono hfE)
  have E12 := lintegral_sq_deriv_add_ne_top hsm (fun z hz ↦ (hat hdg z hz).const_mul c)
    (hat hdf) E1 E2
  have E123 := lintegral_sq_deriv_add_ne_top hsm
    (fun z hz ↦ ((hat hdg z hz).const_mul c).add (hat hdf z hz))
    (fun z hz ↦ ((hat hfd z hz).sub_const w).mul (hat hgd z hz)) E12 E3
  have E := lintegral_sq_deriv_add_ne_top hsm
    (fun z hz ↦ (((hat hdg z hz).const_mul c).add (hat hdf z hz)).add
      (((hat hfd z hz).sub_const w).mul (hat hgd z hz)))
    (fun z hz ↦ (hat hfd z hz).const_mul (-(g 0 - z₀⁻¹))) E123 E4
  have heq : auxMap f g c z₀ w = fun y ↦ c * dslope g 0 y + dslope f z₀ y + (f y - w) * g y
      + -(g 0 - z₀⁻¹) * f y := by
    funext y
    rw [auxMap, neg_mul, ← sub_eq_add_neg]
  rw [heq]
  exact E

/-- `c / z + f` is not constant near a point of the disc. -/
private lemma not_eventually_div_add_eq {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (ball 0 1))
    {c w z₀ : ℂ} (hc : c ≠ 0) (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ {0})
    (h : ∀ᶠ y in 𝓝[≠] z₀, c / y + f y = w) : False := by
  set H : ℂ → ℂ := fun y ↦ c + y * (f y - w) with hH
  have hHd : DifferentiableOn ℂ H (ball 0 1) :=
    (differentiableOn_id.mul (hfd.sub_const w)).const_add c
  have hH0 : ∀ᶠ y in 𝓝[≠] z₀, H y = 0 := by
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz₀.2)] with y hy hy0
    have hy0' : y ≠ 0 := hy0
    rw [hH, ← hy]
    field_simp
    ring
  have h1 := (hHd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected hz₀.1 hH0.frequently
  have h2 := h1 (mem_ball_self one_pos)
  rw [hH] at h2
  simp only [zero_mul, add_zero, Pi.zero_apply] at h2
  exact hc h2

/-- The glued map takes the value `F z₀` of a point of the open disc only at `z₀`. -/
theorem IsFoldMap.eq_of_eq (hF : IsFoldMap σ F c) (h : IsFold σ L) {z₀ z : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ {0}) (hz : z ∈ closedBall (0 : ℂ) 1 \ {0}) (hFz : F z = F z₀) :
    z = z₀ := by
  by_contra hzz
  obtain ⟨f, hfc, hfd, hfE, hfF⟩ := hF.exists_eq
  have hz₀n : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀.1
  have hz₀0 : z₀ ≠ 0 := hz₀.2
  obtain ⟨g, hgc, hgd, hgE, hg⟩ := h.exists_continuous_solution hz₀n
  set α : ℂ := g 0 - z₀⁻¹
  have hsubD : ball (0 : ℂ) 1 \ {0} ⊆ closedBall 0 1 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  have hFz₀ : F z₀ = c / z₀ + f z₀ := hfF _ (hsubD hz₀)
  set P := auxMap f g c z₀ (F z₀) with hP
  have hid : ∀ y ∈ closedBall (0 : ℂ) 1 \ {0}, y ≠ z₀ →
      P y = (F y - F z₀) * ((y - z₀)⁻¹ + g y) - α * F y := by
    intro y hy hyz
    rw [hP, hfF y hy, hFz₀]
    exact auxMap_eq hy.2 hz₀0 hyz
  obtain ⟨hPc, hPd, hPE⟩ := auxMap_regular hfc hfd hfE hgc hgd hgE c (F z₀) hz₀n
  have hne : ∀ θ, cis θ ≠ z₀ := fun θ h1 ↦ hz₀n.ne (by rw [← h1, norm_cis])
  have hconst : ∀ y ∈ closedBall (0 : ℂ) 1, P y = P 0 := h.eq_of_invariant hPc hPd hPE fun θ ↦ by
    rw [hid _ (cis_mem_closedBall_sdiff _) (hne _),
      hid _ (cis_mem_closedBall_sdiff _) (hne _), hF.glue, hg]
  have hβ : P 0 = -(α * F z₀) := by
    rw [← hconst z hz.1, hid z hz hzz, hFz, sub_self, zero_mul, zero_sub]
  have hGα : ∀ᶠ y in 𝓝[≠] z₀, (y - z₀)⁻¹ + g y ≠ α := by
    have hgz : ContinuousAt g z₀ :=
      (hgd.differentiableAt (isOpen_ball.mem_nhds hz₀.1)).continuousAt
    have h1 : ContinuousAt (fun y ↦ 1 + (y - z₀) * (g y - α)) z₀ := by fun_prop
    have h2 : ∀ᶠ y in 𝓝 z₀, 1 + (y - z₀) * (g y - α) ≠ 0 :=
      h1.eventually_ne (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with y hy hyz h3
    have h4 : y - z₀ ≠ 0 := sub_ne_zero.2 hyz
    refine hy ?_
    rw [← h3]
    field_simp
    ring
  have hFev : ∀ᶠ y in 𝓝[≠] z₀, c / y + f y = F z₀ := by
    have hmem : ∀ᶠ y in 𝓝 z₀, y ∈ ball (0 : ℂ) 1 \ {0} :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds hz₀
    filter_upwards [hGα, mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with y hy hym hyz
    have h1 := hid y (hsubD hym) hyz
    rw [hconst y (ball_subset_closedBall hym.1), hβ] at h1
    have h2 : (F y - F z₀) * (((y - z₀)⁻¹ + g y) - α) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [← hfF y (hsubD hym)]
      exact sub_eq_zero.1 h3
    · exact absurd (sub_eq_zero.1 h3) hy
  exact not_eventually_div_add_eq hfd hF.ne_zero hz₀ hFev

/-! ### The exterior map -/

/-- The glued map is continuous on the closed disc without the origin. -/
private lemma IsFoldMap.continuousOn (hF : IsFoldMap σ F c) :
    ContinuousOn F (closedBall 0 1 \ {0}) := by
  obtain ⟨f, hfc, -, -, hfF⟩ := hF.exists_eq
  exact ((continuousOn_const.div continuousOn_id
      fun z (hz : z ∈ closedBall (0 : ℂ) 1 \ {0}) ↦ hz.2).add
    (hfc.mono sdiff_subset)).congr hfF

/-- The glued map is an exterior map. -/
theorem IsFoldMap.isExteriorMap (hF : IsFoldMap σ F c) (h : IsFold σ L) : IsExteriorMap F c := by
  obtain ⟨f, -, hfd, -, hfF⟩ := hF.exists_eq
  have hsubD : ball (0 : ℂ) 1 \ {0} ⊆ closedBall 0 1 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  exact ⟨⟨hF.ne_zero, f, hfd, fun z hz ↦ hfF z (hsubD hz)⟩,
    fun z hz w hw hzw ↦ hF.eq_of_eq h hw (hsubD hz) hzw⟩

/-- The glued map is onto. -/
theorem IsFoldMap.image_eq (hF : IsFoldMap σ F c) (h : IsFold σ L) :
    F '' (closedBall 0 1 \ {0}) = univ := by
  refine eq_univ_of_forall fun w ↦ by_contra fun hw ↦ ?_
  obtain ⟨f, hfc, hfd, hfE, hfF⟩ := hF.exists_eq
  set D : ℂ → ℂ := fun z ↦ c + z * (f z - w) with hD
  have hDF : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, D z = z * (F z - w) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    rw [hD, hfF z hz]
    field_simp
    ring
  have hD0 : ∀ z ∈ closedBall (0 : ℂ) 1, D z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hD, hz0, hF.ne_zero]
    · rw [hDF z ⟨hz, hz0⟩]
      exact mul_ne_zero hz0 (sub_ne_zero.2 fun h1 ↦ hw ⟨z, ⟨hz, hz0⟩, h1⟩)
  have hDc : ContinuousOn D (closedBall 0 1) :=
    continuousOn_const.add (continuousOn_id.mul (hfc.sub continuousOn_const))
  have hDd : DifferentiableOn ℂ D (ball 0 1) :=
    (differentiableOn_id.mul (hfd.sub_const w)).const_add c
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) hDc.norm
  set δ := ‖D z₁‖
  have hδ0 : 0 < δ := norm_pos_iff.2 (hD0 z₁ hz₁)
  have hδD : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖D z‖ := fun z hz ↦ hmin hz
  have hfat : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f z := fun z hz ↦
    hfd.differentiableAt (isOpen_ball.mem_nhds hz)
  have hDat : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ D z := fun z hz ↦
    hDd.differentiableAt (isOpen_ball.mem_nhds hz)
  have hidE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y : ℂ ↦ y) z‖ₑ ^ 2 ≠ ∞ :=
    lintegral_sq_deriv_ne_top_of_norm_deriv_le measurableSet_ball measure_ball_lt_top.ne
      (C := 1) fun z _ ↦ by simp
  have hid1 : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz ↦ (mem_ball_zero_iff.1 hz).le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hfc
  have hmulE := lintegral_sq_deriv_mul_ne_top measurableSet_ball (f := fun y ↦ y)
    (g := fun y ↦ f y - w) (fun _ _ ↦ differentiableAt_fun_id)
    (fun z hz ↦ (hfat z hz).sub_const _) hidE (by simpa only [deriv_sub_const_fun] using hfE)
    (A := 1) (B := M + ‖w‖) hid1 fun z hz ↦ (norm_sub_le _ _).trans
      (add_le_add (hM z (ball_subset_closedBall hz)) le_rfl)
  have hDE : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv D z‖ₑ ^ 2 ≠ ∞ := by
    have : deriv D = deriv fun y ↦ y * (f y - w) := funext fun z ↦ deriv_const_add c
    rwa [this]
  have hPE := lintegral_sq_deriv_mul_ne_top measurableSet_ball (f := fun y ↦ y)
    (g := fun y ↦ (D y)⁻¹) (fun _ _ ↦ differentiableAt_fun_id)
    (fun z hz ↦ (hDat z hz).inv (hD0 z (ball_subset_closedBall hz))) hidE
    (lintegral_sq_deriv_inv_ne_top measurableSet_ball hDat hDE hδ0
      fun z hz ↦ hδD z (ball_subset_closedBall hz))
    (A := 1) (B := δ⁻¹) hid1 fun z hz ↦ by
      rw [norm_inv]
      exact inv_anti₀ hδ0 (hδD z (ball_subset_closedBall hz))
  set P : ℂ → ℂ := fun z ↦ z * (D z)⁻¹ with hP
  have hPF : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, P z = (F z - w)⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    rw [hP]
    simp only [hDF z hz, mul_inv, mul_inv_cancel_left₀ hz0]
  have hconst := h.eq_of_invariant (P := P) (continuousOn_id.mul (hDc.inv₀ hD0))
    (differentiableOn_id.mul (hDd.inv fun z hz ↦ hD0 z (ball_subset_closedBall hz))) hPE
    fun θ ↦ by
      rw [hPF _ (cis_mem_closedBall_sdiff _), hPF _ (cis_mem_closedBall_sdiff _), hF.glue]
  have h1 := hconst 1 (by simp)
  have h10 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hP0 : P 0 = 0 := by simp [hP]
  have hP1 : P 1 ≠ 0 := mul_ne_zero h10 (inv_ne_zero (hD0 1 (by simp)))
  exact hP1 (h1.trans hP0)

/-- The set omitted by the glued map has empty interior. -/
private lemma IsFoldMap.interior_omitted (hF : IsFoldMap σ F c) (h : IsFold σ L) :
    interior (omitted F) = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  have hw' : w ∈ omitted F := interior_subset hw
  obtain ⟨x, hx, rfl⟩ : w ∈ F '' (closedBall 0 1 \ {0}) := by
    rw [hF.image_eq h]; exact mem_univ _
  have hx1 : ‖x‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hx.1) (not_lt.1 fun hlt ↦ ?_)
    exact hw' ⟨x, ⟨mem_ball_zero_iff.2 hlt, hx.2⟩, rfl⟩
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * x ∈ ball (0 : ℂ) 1 \ {0} := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') hx.2⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le, hx1, mul_one]
    exact hr.2
  have hlim : Tendsto (fun r : ℝ ↦ (r : ℂ) * x) (𝓝[<] 1) (𝓝[closedBall 0 1 \ {0}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun r hr ↦
      ⟨ball_subset_closedBall hr.1, hr.2⟩⟩
    have h1 : Continuous fun r : ℝ ↦ (r : ℂ) * x := by fun_prop
    simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
  have hFlim := (hF.continuousOn x hx).tendsto.comp hlim
  have hev := hFlim.eventually (isOpen_interior.mem_nhds hw)
  obtain ⟨r, hr1, hr2⟩ := (hev.and hmem).exists
  exact interior_subset hr1 ⟨_, hr2, rfl⟩

/-! ### Injectivity on the circle -/

/-- A fold commutes with the translations by the multiples of `2π`. -/
lemma IsFold.add_int_mul (h : IsFold σ L) (x : ℝ) (k : ℤ) :
    σ (x + k * (2 * π)) = σ x - k * (2 * π) := by
  have h1 : Function.Periodic (fun y ↦ σ y + y) (2 * π) := by
    intro y
    simp only [h.add_two_pi]
    ring
  have h2 : σ (x + k * (2 * π)) + (x + k * (2 * π)) = σ x + x := h1.int_mul k x
  linarith

/-- A fold induces a map of the circle. -/
lemma IsFold.cis_eq_cis (h : IsFold σ L) {a b : ℝ} (hab : cis a = cis b) :
    cis (σ a) = cis (σ b) := by
  obtain ⟨k, hk⟩ := cis_eq_cis_iff.1 hab
  refine cis_eq_cis_iff.2 ⟨-k, ?_⟩
  rw [hk, h.add_int_mul]
  push_cast
  ring

/-- The function `σ x - x` takes all real values. -/
private lemma IsFold.exists_sub_eq (h : IsFold σ L) (t : ℝ) : ∃ x, σ x - x = t := by
  obtain ⟨k, hk⟩ := exists_nat_ge (|t - σ 0| / (4 * π))
  have hπ : (0 : ℝ) < 4 * π := by positivity
  rw [div_le_iff₀ hπ] at hk
  have hk1 := abs_le.1 hk
  have e1 := h.add_int_mul 0 (-k)
  have e2 := h.add_int_mul 0 k
  simp only [zero_add, Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add] at e1 e2
  have hle : -((k : ℝ) * (2 * π)) ≤ k * (2 * π) :=
    neg_le_self (mul_nonneg k.cast_nonneg Real.two_pi_pos.le)
  have hc : ContinuousOn (fun x ↦ σ x - x) (Icc (-((k : ℝ) * (2 * π))) (k * (2 * π))) :=
    (h.continuous.sub continuous_id).continuousOn
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc' hle hc
    (show t ∈ Icc (σ (k * (2 * π)) - k * (2 * π))
      (σ (-(k * (2 * π))) - -(k * (2 * π))) by
      rw [e1, e2]
      constructor <;> linarith [hk1.1, hk1.2])
  exact ⟨x, hx⟩

/-- The chord between two points of the circle whose arguments differ by less than a turn, and not
by `π`, does not pass through the origin. -/
private lemma zero_notMem_segment_cis {a b : ℝ} (h0 : 0 < b - a) (h2 : b - a < 2 * π)
    (hπ : b - a ≠ π) : (0 : ℂ) ∉ segment ℝ (cis a) (cis b) := by
  rintro ⟨s, t, hs, ht, hst, he⟩
  have h1 : (s : ℂ) * cis a = -((t : ℂ) * cis b) := by
    rw [← Complex.real_smul, ← Complex.real_smul]
    exact eq_neg_of_add_eq_zero_left he
  have hn := congrArg norm h1
  rw [norm_neg, norm_mul, norm_mul, norm_cis, norm_cis, Complex.norm_of_nonneg hs,
    Complex.norm_of_nonneg ht, mul_one, mul_one] at hn
  have hs2 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  rw [← hn, ← mul_neg] at h1
  have h3 : cis b = cis (a + π) := by
    have h4 : cis (a + π) = -cis a := by
      simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
        mul_neg, mul_one]
    rw [h4, mul_left_cancel₀ hs2 h1, neg_neg]
  obtain ⟨k, hk⟩ := cis_eq_cis_iff.1 h3
  have hπ0 := Real.pi_pos
  have hk1 : (-1 : ℝ) < k := by nlinarith
  have hk2 : (k : ℝ) < 1 := by nlinarith
  have hk0 : k = 0 := by
    have : -1 < k := by exact_mod_cast hk1
    have : k < 1 := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact hπ (by linarith)

/-- The glued map is not constant on an arc of the circle. -/
private lemma IsFoldMap.not_eqOn_arc (hF : IsFoldMap σ F c) {u v : ℝ} (huv : u < v) (w : ℂ)
    (hw : ∀ t ∈ Ioo u v, F (cis t) = w) : False := by
  obtain ⟨f, hfc, hfd, -, hfF⟩ := hF.exists_eq
  set m := (u + v) / 2 with hm
  set ρ := min ((v - u) / 2) 1
  have hρ0 : 0 < ρ := lt_min (by linarith) one_pos
  set V : Set ℂ := (fun z ↦ z * cis (-m)) ⁻¹' (slitPlane ∩ arg ⁻¹' Ioo (-ρ) ρ) with hV
  have hVo : IsOpen V := by
    refine IsOpen.preimage (by fun_prop) ?_
    exact (continuousOn_of_forall_continuousAt fun z hz ↦
      continuousAt_arg hz).isOpen_inter_preimage isOpen_slitPlane isOpen_Ioo
  set H : ℂ → ℂ := fun z ↦ c + z * (f z - w) with hH
  have hHc : ContinuousOn H (closedBall 0 1) :=
    continuousOn_const.add (continuousOn_id.mul (hfc.sub continuousOn_const))
  have hHd : DifferentiableOn ℂ H (ball 0 1) :=
    (differentiableOn_id.mul (hfd.sub_const w)).const_add c
  have harc : EqOn H (fun _ ↦ 0) (V ∩ sphere 0 1) := by
    rintro z ⟨hzV, hz1⟩
    rw [mem_sphere_zero_iff_norm] at hz1
    have hn : ‖z * cis (-m)‖ = 1 := by rw [norm_mul, norm_cis, mul_one, hz1]
    set t := m + arg (z * cis (-m)) with ht
    have hzt : z = cis t := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (z * cis (-m))
      rw [hn, Complex.ofReal_one, one_mul] at h1
      have h2 : cis (-m) * cis m = 1 := by
        simp only [cis, ← Complex.exp_add]
        push_cast
        rw [neg_mul, neg_add_cancel, Complex.exp_zero]
      have h3 : cis t = cis m * cis (arg (z * cis (-m))) := by
        simp only [cis, ht, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [h3, show cis (arg (z * cis (-m))) = z * cis (-m) from h1]
      linear_combination (-z) * h2
    have htI : t ∈ Ioo u v := by
      have h1 : arg (z * cis (-m)) ∈ Ioo (-ρ) ρ := hzV.2
      have h2 : ρ ≤ (v - u) / 2 := min_le_left _ _
      constructor <;> linarith [h1.1, h1.2]
    have h4 := hfF _ (cis_mem_closedBall_sdiff t)
    rw [hw t htI, ← hzt] at h4
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz1]; exact one_pos)
    rw [hH]
    simp only [h4]
    field_simp
    ring
  have hne : (V ∩ sphere (0 : ℂ) 1).Nonempty := by
    refine ⟨cis m, ?_, by simp [norm_cis]⟩
    have h1 : cis m * cis (-m) = 1 := by
      simp only [cis, ← Complex.exp_add]
      push_cast
      rw [neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [hV, mem_preimage, h1]
    refine ⟨one_mem_slitPlane, ?_⟩
    rw [mem_preimage, arg_one]
    exact ⟨neg_lt_zero.2 hρ0, hρ0⟩
  have h0 := TauCeti.eqOn_const_ball_of_eqOn_const_inter_sphere one_pos hVo
    (hHc.mono inter_subset_right) hHd harc hne (mem_ball_self one_pos)
  rw [hH] at h0
  simp only [zero_mul, add_zero] at h0
  exact hF.ne_zero h0

/-- On the circle the glued map identifies only the points that correspond by the fold. -/
theorem IsFoldMap.eq_or_eq (hF : IsFoldMap σ F c) (h : IsFold σ L) {θ φ : ℝ}
    (hFθ : F (cis θ) = F (cis φ)) : cis φ = cis θ ∨ cis φ = cis (σ θ) := by
  obtain ⟨p, hp⟩ := h.exists_sub_eq 0
  obtain ⟨q, hq⟩ := h.exists_sub_eq (-(2 * π))
  have hπ := Real.two_pi_pos
  have hσp : σ p = p := by linarith
  have hσq : σ q = q - 2 * π := by linarith
  have hred : ∀ x : ℝ, ∃ u ∈ Icc p q, (cis u = cis x ∨ cis u = cis (σ x)) ∧
      F (cis u) = F (cis x) := by
    intro x
    set y := toIcoMod hπ (q - 2 * π) x with hy
    have hyI := toIcoMod_mem_Ico hπ (q - 2 * π) x
    rw [← hy] at hyI
    have hyx : cis y = cis x := by
      refine cis_eq_cis_iff.2 ⟨-toIcoDiv hπ (q - 2 * π) x, ?_⟩
      rw [hy, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    rcases le_or_gt p y with hpy | hyp
    · exact ⟨y, ⟨hpy, by linarith [hyI.2]⟩, Or.inl hyx, by rw [hyx]⟩
    · have h1 : σ p ≤ σ y := h.antitone hyp.le
      have h2 : σ y ≤ σ (q - 2 * π) := h.antitone hyI.1
      have h3 : σ (q - 2 * π) = q := by
        have := h.add_two_pi (q - 2 * π)
        rw [sub_add_cancel] at this
        linarith
      exact ⟨σ y, ⟨hσp ▸ h1, h3 ▸ h2⟩, Or.inr (h.cis_eq_cis hyx), by rw [hF.glue, hyx]⟩
  have hinj : ∀ u ∈ Icc p q, ∀ v ∈ Icc p q, u < v → F (cis u) ≠ F (cis v) := by
    intro u hu v hv huv huvF
    have key : ∀ t ∈ Ioo u v, t - σ t ≠ π → F (cis t) = F (cis u) := by
      intro t ht htπ
      have htp : p < t := hu.1.trans_lt ht.1
      have htq : t < q := ht.2.trans_le hv.2
      have h1 : σ t < p := hσp ▸ h.strictAnti htp
      have h2 : q - 2 * π < σ t := hσq ▸ h.strictAnti htq
      have h3 := (hF.isExteriorMap h).not_crossing hF.continuousOn (hF.interior_omitted h)
        (θ₁ := σ t) (θ₂ := u) (φ₁ := t) (φ₂ := v) (h1.trans_le hu.1) ht.1 ht.2
        (by linarith [hv.2])
        (zero_notMem_segment_cis (by linarith) (by linarith [hv.2, hv.1]) htπ)
        (hF.glue t) huvF
      rwa [hF.glue] at h3
    obtain ⟨a, b, hab, hsub, hex⟩ : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo u v ∧
        ∀ t ∈ Ioo a b, t - σ t ≠ π := by
      set m := (u + v) / 2 with hm
      have hum : u < m := by rw [hm]; linarith
      have hmv : m < v := by rw [hm]; linarith
      by_cases hc : ∀ t ∈ Ioo u m, t - σ t ≠ π
      · exact ⟨u, m, hum, Ioo_subset_Ioo_right hmv.le, hc⟩
      · push Not at hc
        obtain ⟨t₀, ht₀, he⟩ := hc
        refine ⟨m, v, hmv, Ioo_subset_Ioo_left hum.le, fun t ht ↦ ?_⟩
        have hlt : t₀ < t := ht₀.2.trans ht.1
        have := h.antitone hlt.le
        exact (show π < t - σ t by linarith).ne'
    exact hF.not_eqOn_arc hab (F (cis u)) fun t ht ↦ key t (hsub ht) (hex t ht)
  obtain ⟨u, hu, hcu, hFu⟩ := hred θ
  obtain ⟨v, hv, hcv, hFv⟩ := hred φ
  have huvF : F (cis u) = F (cis v) := by rw [hFu, hFv, hFθ]
  have huv : u = v := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact absurd huvF (hinj u hu v hv hlt)
    · exact heq
    · exact absurd huvF.symm (hinj v hv u hu hgt)
  subst huv
  rcases hcv with hv1 | hv1
  · rcases hcu with hu1 | hu1
    · exact Or.inl (hv1.symm.trans hu1)
    · exact Or.inr (hv1.symm.trans hu1)
  · rcases hcu with hu1 | hu1
    · -- `cis (σ φ) = cis θ`
      have h1 : cis (σ φ) = cis θ := hv1.symm.trans hu1
      exact Or.inr (by rw [← h.cis_eq_cis h1, h.involutive])
    · have h1 : cis (σ φ) = cis (σ θ) := hv1.symm.trans hu1
      have h2 := h.cis_eq_cis h1
      rw [h.involutive, h.involutive] at h2
      exact Or.inl h2

end PolyaTchebotarev
