/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.Fold

/-!
# Fourier coefficients of functions of the argument

The facts on `circleCoeff` that the modules of `Gluing` share: the comparison with the Fourier
coefficients on `AddCircle (2π)`, linearity, Parseval's identity, uniqueness, trigonometric
polynomials and series, and the passage from almost everywhere on a period (or on the circle) to
almost everywhere on the line.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

local instance : Fact ((0 : ℝ) < 2 * π) := ⟨Real.two_pi_pos⟩

local notation "turn" => volume.restrict (Ioc (0 : ℝ) (2 * π))

/-! ### Elementary inequalities -/

/-- `|-(k + 1)| = k + 1` for a natural number `k`. -/
lemma abs_neg_natCast_add_one (k : ℕ) : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = k + 1 := by
  push_cast
  rw [abs_neg, abs_of_nonneg (by positivity)]

/-- `(x + y)² ≤ 2 (x² + y²)` in `ℝ≥0∞`. -/
lemma ennreal_add_sq_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) one_le_two
  norm_num [ENNReal.rpow_two] at h
  exact h

/-- The point `r e^{iθ}` has modulus `r`. -/
lemma norm_ofReal_mul_cis {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * cis θ‖ = r := by
  rw [norm_mul, norm_cis, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- `e^{imθ}` is the `m`-th power of `e^{iθ}`. -/
lemma cis_intCast_mul (m : ℤ) (θ : ℝ) : cis (m * θ) = cis θ ^ m := by
  rw [cis, cis, ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-! ### Passage to the whole line -/

/-- A `2π`-periodic property that holds almost everywhere on a period holds almost everywhere. -/
lemma ae_of_ae_turn {p : ℝ → Prop} (hper : Function.Periodic p (2 * π))
    (h : ∀ᵐ θ ∂turn, p θ) : ∀ᵐ θ, p θ := by
  rw [ae_restrict_iff' measurableSet_Ioc] at h
  have h1 : ∀ k : ℤ, ∀ᵐ θ : ℝ, θ - k * (2 * π) ∈ Ioc 0 (2 * π) → p (θ - k * (2 * π)) := fun k ↦
    (measurePreserving_sub_right volume (k * (2 * π))).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.2 h1] with θ hθ
  have h2 := toIocMod_mem_Ioc Real.two_pi_pos 0 θ
  rw [zero_add, toIocMod, zsmul_eq_mul] at h2
  have h3 := hθ (toIocDiv Real.two_pi_pos 0 θ) h2
  rwa [hper.sub_int_mul_eq] at h3

/-- A property that holds almost everywhere on the circle holds for almost every argument. -/
lemma ae_coe_of_ae_haarAddCircle {p : AddCircle (2 * π) → Prop}
    (h : ∀ᵐ x ∂AddCircle.haarAddCircle, p x) : ∀ᵐ θ : ℝ, p θ := by
  have hv : ∀ᵐ x : AddCircle (2 * π), p x := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure h _
  have h1 := (AddCircle.measurePreserving_mk (2 * π) 0).quasiMeasurePreserving.ae hv
  rw [zero_add] at h1
  refine ae_of_ae_turn (fun θ ↦ ?_) h1
  simp only [AddCircle.coe_add_period]

/-! ### Fourier coefficients -/

/-- `circleCoeff` is the Fourier coefficient on `AddCircle (2π)`. -/
lemma fourierCoeff_eq_circleCoeff (U : AddCircle (2 * π) → ℂ) (n : ℤ) :
    AddCircle.fourierCoeff U n = circleCoeff (fun θ : ℝ ↦ U θ) n := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [AddCircle.fourierCoeff_eq_intervalIntegral U n 0, zero_add, Complex.real_smul, circleCoeff]
  congr 1
  · push_cast
    rw [one_div]
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change AddCircle.fourier (-n) (θ : AddCircle (2 * π)) * U θ = U θ * cis (-(n * θ))
    rw [AddCircle.fourier_coe_apply, cis, mul_comm]
    congr 2
    push_cast
    field_simp

/-- `circleCoeff` is the Fourier coefficient of Mathlib on the interval `[0, 2π]`. -/
lemma circleCoeff_eq_fourierCoeffOn (u : ℝ → ℂ) (n : ℤ) :
    circleCoeff u n = AddCircle.fourierCoeffOn Real.two_pi_pos u n := by
  rw [AddCircle.fourierCoeffOn_eq_integral, circleCoeff, Complex.real_smul]
  congr 1
  · push_cast
    ring
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply, cis]
  congr 2
  push_cast
  field_simp
  ring

/-- Functions that agree almost everywhere on a period have the same coefficients. -/
lemma circleCoeff_congr_ae {u v : ℝ → ℂ} (h : u =ᵐ[turn] v) (n : ℤ) :
    circleCoeff u n = circleCoeff v n := by
  rw [circleCoeff_eq_fourierCoeffOn, circleCoeff_eq_fourierCoeffOn,
    AddCircle.fourierCoeffOn_congr_ae Real.two_pi_pos h]

/-- A function of `L²` on a period is integrable on it. -/
lemma intervalIntegrable_of_memLp_turn {u : ℝ → ℂ} (hu : MemLp u 2 turn) :
    IntervalIntegrable u volume 0 (2 * π) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2 (hu.integrable one_le_two)

/-- A continuous function is in `L²` of a period. -/
lemma memLp_turn_of_continuous {u : ℝ → ℂ} (hu : Continuous u) : MemLp u 2 turn :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2 (hu.norm.pow 2).integrableOn_Ioc

/-- The integral of `‖u‖²` over a period, as a lower integral. -/
lemma lintegral_turn_eNorm_sq {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} (hu : MemLp u 2 turn) :
    ∫⁻ θ in Ioc 0 (2 * π), ‖u θ‖ₑ ^ 2 = ENNReal.ofReal (∫ θ in (0 : ℝ)..2 * π, ‖u θ‖ ^ 2) := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun θ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The integrand of `circleCoeff` is integrable. -/
private lemma intervalIntegrable_mul_cis {u : ℝ → ℂ} (hu : IntervalIntegrable u volume 0 (2 * π))
    (n : ℤ) : IntervalIntegrable (fun θ ↦ u θ * cis (-(n * θ))) volume 0 (2 * π) :=
  hu.mul_continuousOn (continuous_cis.comp (by fun_prop)).continuousOn

/-- The coefficients of a sum. -/
lemma circleCoeff_add {u v : ℝ → ℂ} (hu : IntervalIntegrable u volume 0 (2 * π))
    (hv : IntervalIntegrable v volume 0 (2 * π)) (n : ℤ) :
    circleCoeff (fun θ ↦ u θ + v θ) n = circleCoeff u n + circleCoeff v n := by
  simp only [circleCoeff, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_mul_cis hu n)
    (intervalIntegrable_mul_cis hv n), mul_add]

/-- The coefficients of a difference. -/
lemma circleCoeff_sub {u v : ℝ → ℂ} (hu : IntervalIntegrable u volume 0 (2 * π))
    (hv : IntervalIntegrable v volume 0 (2 * π)) (n : ℤ) :
    circleCoeff (fun θ ↦ u θ - v θ) n = circleCoeff u n - circleCoeff v n := by
  simp only [circleCoeff, sub_mul]
  rw [intervalIntegral.integral_sub (intervalIntegrable_mul_cis hu n)
    (intervalIntegrable_mul_cis hv n), mul_sub]

/-- The coefficients of a multiple. -/
lemma circleCoeff_const_mul (c : ℂ) (u : ℝ → ℂ) (n : ℤ) :
    circleCoeff (fun θ ↦ c * u θ) n = c * circleCoeff u n := by
  simp only [circleCoeff, mul_assoc, intervalIntegral.integral_const_mul]
  ring

/-- The orthogonality of the exponentials on a period. -/
lemma integral_cis_intCast (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cis (m * θ) = if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · simp [hm, cis]
  have h : ∀ θ : ℝ, cis (m * θ) = cexp (((m : ℂ) * I) * θ) := fun θ ↦ by
    rw [cis]
    push_cast
    ring_nf
  have h1 : cexp (m * I * (2 * π : ℝ)) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I m]
    push_cast
    ring_nf
  simp_rw [h]
  rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.2 hm) I_ne_zero), h1]
  simp

/-- The coefficients of a constant. -/
lemma circleCoeff_const (c : ℂ) (n : ℤ) :
    circleCoeff (fun _ ↦ c) n = if n = 0 then c else 0 := by
  have h : ∀ θ : ℝ, cis (-(n * θ)) = cis ((-n : ℤ) * θ) := fun θ ↦ by
    push_cast
    ring_nf
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [circleCoeff, h, intervalIntegral.integral_const_mul, integral_cis_intCast,
    neg_eq_zero]
  split_ifs
  · field_simp
  · simp

/-- The Fourier coefficients of a real function satisfy `c (-n) = conj (c n)`. -/
lemma conj_circleCoeff_ofReal (u : ℝ → ℝ) (n : ℤ) :
    conj (circleCoeff (fun x ↦ u x) n) = circleCoeff (fun x ↦ u x) (-n) := by
  have h1 : conj (2 * π : ℂ)⁻¹ = (2 * π : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, conj_ofReal, map_ofNat]
  rw [circleCoeff, circleCoeff, map_mul, h1, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [map_mul, conj_ofReal, cis, ← exp_conj, map_mul, conj_I, ofReal_neg, ofReal_mul,
    ofReal_intCast, Int.cast_neg, map_neg, map_intCast]
  ring_nf

/-! ### Parseval's identity and uniqueness -/

/-- Parseval's identity. -/
lemma hasSum_sq_circleCoeff {u : ℝ → ℂ} (hu : MemLp u 2 turn) :
    HasSum (fun n ↦ ‖circleCoeff u n‖ ^ 2) ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖u θ‖ ^ 2) := by
  have := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hu
  simpa only [← circleCoeff_eq_fourierCoeffOn, sub_zero, smul_eq_mul] using this

/-- Parseval's identity, polarized. -/
lemma hasSum_conj_circleCoeff_mul {u v : ℝ → ℂ} (hu : MemLp u 2 turn) (hv : MemLp v 2 turn) :
    HasSum (fun n ↦ conj (circleCoeff u n) * circleCoeff v n)
      ((2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, conj (u θ) * v θ) := by
  have hL : ∀ w : ℝ → ℂ, MemLp w 2 turn → ∃ W : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _),
      W =ᵐ[AddCircle.haarAddCircle] AddCircle.liftIoc (2 * π) 0 w ∧
      ∀ n, AddCircle.fourierBasis.repr W n = circleCoeff w n := by
    intro w hw
    have hw' : MemLp w 2 (volume.restrict (Ioc 0 (0 + 2 * π))) := by rwa [zero_add]
    have h := hw'.memLp_liftIoc.haarAddCircle
    refine ⟨h.toLp _, h.coeFn_toLp, fun n ↦ ?_⟩
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_congr_ae h.coeFn_toLp,
      AddCircle.fourierCoeff_liftIoc_eq, circleCoeff_eq_fourierCoeffOn]
    congr 2
    exact zero_add _
  obtain ⟨U, hU, hUc⟩ := hL u hu
  obtain ⟨V, hV, hVc⟩ := hL v hv
  have h := AddCircle.fourierBasis.hasSum_inner_mul_inner U V
  have h1 : ∀ n, inner ℂ U (AddCircle.fourierBasis (T := 2 * π) n) *
      inner ℂ (AddCircle.fourierBasis n) V = conj (circleCoeff u n) * circleCoeff v n := fun n ↦ by
    rw [← inner_conj_symm U, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
      hUc, hVc]
  have h2 : inner ℂ U V = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, conj (u θ) * v θ := by
    have h3 : inner ℂ U V = ∫ x, AddCircle.liftIoc (2 * π) 0 (fun θ ↦ conj (u θ) * v θ) x
        ∂AddCircle.haarAddCircle := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hU, hV] with x h4 h5
      rw [h4, h5, RCLike.inner_apply']
      rfl
    rw [h3, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
      zero_add, Complex.real_smul]
    push_cast
    rfl
  simp_rw [h1] at h
  rwa [h2] at h

/-- Uniqueness: a square integrable function with vanishing Fourier coefficients is zero. -/
lemma ae_eq_zero_of_circleCoeff {u : ℝ → ℂ} (hu : MemLp u 2 turn)
    (h : ∀ n, circleCoeff u n = 0) : u =ᵐ[turn] 0 := by
  have h1 := hasSum_sq_circleCoeff hu
  simp only [h, norm_zero, zero_pow two_ne_zero] at h1
  have h2 : ∫ θ, ‖u θ‖ ^ 2 ∂turn = 0 := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact (mul_eq_zero.1 (hasSum_zero.unique h1).symm).resolve_left
      (inv_ne_zero Real.two_pi_pos.ne')
  have h3 := (integral_eq_zero_iff_of_nonneg (fun θ ↦ sq_nonneg ‖u θ‖)
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu)).1 h2
  filter_upwards [h3] with θ hθ
  simpa using hθ

/-! ### Trigonometric polynomials and series -/

/-- The trigonometric polynomial `∑_{k ∈ G} c_k e^{ikθ}`. -/
def trig (G : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ := ∑ k ∈ G, c k * cis (k * θ)

/-- Trigonometric polynomials are continuous. -/
lemma continuous_trig (G : Finset ℤ) (c : ℤ → ℂ) : Continuous (trig G c) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_cis.comp (by fun_prop))

/-- The Fourier coefficients of a trigonometric polynomial. -/
lemma circleCoeff_trig (G : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    circleCoeff (trig G c) n = if n ∈ G then c n else 0 := by
  have h : ∀ θ : ℝ, trig G c θ * cis (-(n * θ)) = ∑ k ∈ G, c k * cis ((k - n : ℤ) * θ) := by
    intro θ
    rw [trig, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← cis_add]
    push_cast
    ring_nf
  have hi : ∀ k ∈ G, IntervalIntegrable (fun θ : ℝ ↦ c k * cis ((k - n : ℤ) * θ)) volume 0
      (2 * π) := fun k _ ↦
    (continuous_const.mul (continuous_cis.comp (by fun_prop))).intervalIntegrable _ _
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [circleCoeff, h]
  rw [intervalIntegral.integral_finsetSum hi]
  simp only [intervalIntegral.integral_const_mul, integral_cis_intCast, sub_eq_zero, mul_ite,
    mul_zero, Finset.sum_ite_eq']
  split_ifs
  · field_simp
  · rfl

/-- Parseval's identity for a trigonometric polynomial. -/
lemma integral_norm_sq_trig (G : Finset ℤ) (c : ℤ → ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, ‖trig G c θ‖ ^ 2 = 2 * π * ∑ k ∈ G, ‖c k‖ ^ 2 := by
  have h1 : HasSum (fun n ↦ ‖circleCoeff (trig G c) n‖ ^ 2) (∑ k ∈ G, ‖c k‖ ^ 2) := by
    have h : ∑ k ∈ G, ‖c k‖ ^ 2 = ∑ k ∈ G, ‖circleCoeff (trig G c) k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [circleCoeff_trig, ite_eq_left hk]
    rw [h]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [circleCoeff_trig, ite_eq_right hk, norm_zero, zero_pow two_ne_zero]
  rw [h1.unique (hasSum_sq_circleCoeff (memLp_turn_of_continuous (continuous_trig G c))),
    mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- The Fourier coefficients of an absolutely convergent trigonometric series. -/
lemma circleCoeff_tsum {c : ℕ → ℂ} (hc : Summable fun m ↦ ‖c m‖) (k : ℕ → ℤ) (n : ℤ) :
    circleCoeff (fun θ ↦ ∑' m, c m * cis (k m * θ)) n = ∑' m, if k m = n then c m else 0 := by
  have hcis (j : ℝ) : Continuous fun θ : ℝ ↦ cis (j * θ) := continuous_cis.comp (by fun_prop)
  have hsum : HasSum (fun m ↦ ∫ θ in (0 : ℝ)..2 * π, c m * cis (k m * θ) * cis (-(n * θ)))
      (∫ θ in (0 : ℝ)..2 * π, (∑' m, c m * cis (k m * θ)) * cis (-(n * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun m θ ↦ c m * cis (k m * θ) * cis (-(n * θ)))
      (f := fun θ ↦ (∑' m, c m * cis (k m * θ)) * cis (-(n * θ))) (fun m _ ↦ ‖c m‖)
      (fun m ↦ ((continuous_const.mul (hcis _)).mul
        (continuous_cis.comp (by fun_prop))).aestronglyMeasurable)
      (fun m ↦ .of_forall fun θ _ ↦ by simp [norm_cis])
      (.of_forall fun _ _ ↦ hc) intervalIntegrable_const (.of_forall fun θ _ ↦ ?_)
    have h : Summable fun m ↦ c m * cis (k m * θ) :=
      Summable.of_norm (by simpa [norm_cis] using hc)
    exact h.hasSum.mul_right (cis (-(n * θ)))
  have hterm (m : ℕ) : ∫ θ in (0 : ℝ)..2 * π, c m * cis (k m * θ) * cis (-(n * θ)) =
      (2 * π : ℂ) * if k m = n then c m else 0 := by
    have h1 (θ : ℝ) : c m * cis (k m * θ) * cis (-(n * θ)) = c m * cis ((k m - n : ℤ) * θ) := by
      rw [mul_assoc, ← cis_add]
      push_cast
      ring_nf
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, integral_cis_intCast]
    by_cases h : k m = n
    · simp [h, mul_comm]
    · simp [h, sub_eq_zero]
  rw [circleCoeff, ← hsum.tsum_eq]
  simp_rw [hterm]
  rw [tsum_mul_left, inv_mul_cancel_left₀]
  simp [Real.pi_ne_zero]

end PolyaTchebotarev
