/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.CircleFourier
public import PolyaTchebotarev.Welding.Hilbert

/-!
# The composition with a fold in the space `H^{1/2}` of the circle

The functions `u` on the circle with `∑ |n| |û(n)|² < ∞`, modulo constants, are represented by the
sequences `a n = √|n| û(n)` of `ℓ²(ℤ)` with `a 0 = 0`. The composition with a bi-Lipschitz
involution of the circle that reverses the orientation is a bounded operator `C` of this space,
`C² = 1`, and it changes the sign of the form `∑ n û(n) conj(v̂(n))`
(`IsFold.exists_compOperator`).

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The space `ℓ²(ℤ)`. -/
abbrev HalfSeq : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-! ### The sign operator -/

/-- The operator `a n ↦ sign n * a n` of `ℓ²(ℤ)`. -/
theorem exists_halfSign : ∃ J : HalfSeq →L[ℂ] HalfSeq, ∀ (a : HalfSeq) (n : ℤ),
    J a n = (n.sign : ℂ) * a n :=
  ⟨diag (fun k ↦ (k.sign : ℂ)) norm_sign_le, fun _ _ ↦ rfl⟩

/-- The operator `a n ↦ sign n * a n` of `ℓ²(ℤ)`. -/
def halfSign : HalfSeq →L[ℂ] HalfSeq := exists_halfSign.choose

/-- The values of `halfSign a`. -/
@[simp] lemma halfSign_apply (a : HalfSeq) (n : ℤ) : halfSign a n = (n.sign : ℂ) * a n :=
  exists_halfSign.choose_spec a n

local instance : Fact ((0 : ℝ) < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The Lebesgue measure on one period. -/
local notation "turn" => volume.restrict (Ioc (0 : ℝ) (2 * π))

/-- Bessel's inequality, from a bound of the square integral. -/
private lemma sum_sq_circleCoeff_le {u : ℝ → ℂ} (hu : MemLp u 2 turn) (F : Finset ℤ) {B : ℝ}
    (hB : ∫ θ in (0 : ℝ)..2 * π, ‖u θ‖ ^ 2 ≤ 2 * π * B) :
    ∑ n ∈ F, ‖circleCoeff u n‖ ^ 2 ≤ B := by
  refine (sum_le_hasSum F (fun _ _ ↦ sq_nonneg _) (hasSum_sq_circleCoeff hu)).trans ?_
  refine (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq ?_
  rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- On one period, `σ` changes `∫ ‖f‖²` at most by the factor `L`. -/
private lemma IsFold.integral_norm_sq_comp_le {σ : ℝ → ℝ} {L : ℝ≥0} (h : IsFold σ L) {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * π)) (hf : MemLp f 2 turn) :
    ∫ θ in (0 : ℝ)..2 * π, ‖f (σ θ)‖ ^ 2 ≤ L * ∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2 := by
  have h1 := h.lintegral_eNorm_sq_comp_le hper hf.aestronglyMeasurable
  rwa [lintegral_turn_eNorm_sq (h.memLp_comp hper hf), lintegral_turn_eNorm_sq hf,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _))] at h1

/-! ### Trigonometric polynomials and the composition with a fold -/

/-- Trigonometric polynomials have period `2π`. -/
private lemma periodic_trig (G : Finset ℤ) (c : ℤ → ℂ) : Function.Periodic (trig G c) (2 * π) := by
  intro θ
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, cis, cis]
  push_cast
  rw [add_mul, mul_assoc (k : ℂ) (2 * π), exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The bound of a trigonometric polynomial by the sum of its coefficients. -/
private lemma norm_trig_le (G : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ‖trig G c θ‖ ≤ ∑ k ∈ G, ‖c k‖ :=
  norm_sum_le_of_le _ fun k _ ↦ by rw [norm_mul, norm_cis, mul_one]

/-- A trigonometric polynomial composed with a continuous function is in `L²`. -/
private lemma memLp_trig_comp (G : Finset ℤ) (c : ℤ → ℂ) {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp (fun θ ↦ trig G c (g θ)) 2 turn :=
  memLp_turn_of_continuous ((continuous_trig G c).comp hg)

/-- The fundamental theorem of calculus for `cis ∘ g` with `g` Lipschitz. -/
private lemma integral_deriv_mul_cis {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (a b : ℝ) :
    ∫ θ in a..b, ((deriv g θ : ℝ) : ℂ) * I * cis (g θ) = cis (g b) - cis (g a) := by
  have hcos := Real.lipschitzWith_cos.comp hg
  have hsin := Real.lipschitzWith_sin.comp hg
  have hc := (hcos.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hs := (hsin.lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  have hcis : ∀ x : ℝ, cis x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := fun x ↦ by
    rw [cis, exp_mul_I, ofReal_cos, ofReal_sin]
  have h : ∀ᵐ θ, θ ∈ uIoc a b → ((deriv g θ : ℝ) : ℂ) * I * cis (g θ) =
      ((deriv (Real.cos ∘ g) θ : ℝ) : ℂ) + ((deriv (Real.sin ∘ g) θ : ℝ) : ℂ) * I := by
    filter_upwards [hg.ae_differentiableAt_real] with θ hθ _
    rw [hcis]
    have h1 : deriv (Real.cos ∘ g) θ = -Real.sin (g θ) * deriv g θ := hθ.hasDerivAt.cos.deriv
    have h2 : deriv (Real.sin ∘ g) θ = Real.cos (g θ) * deriv g θ := hθ.hasDerivAt.sin.deriv
    rw [h1, h2]
    push_cast
    linear_combination ((deriv g θ : ℝ) : ℂ) * (Complex.sin (g θ)) * I_sq
  have hic : IntervalIntegrable (fun θ ↦ ((deriv (Real.cos ∘ g) θ : ℝ) : ℂ)) volume a b :=
    ⟨Integrable.ofReal hc.intervalIntegrable_deriv.1,
      Integrable.ofReal hc.intervalIntegrable_deriv.2⟩
  have his : IntervalIntegrable (fun θ ↦ ((deriv (Real.sin ∘ g) θ : ℝ) : ℂ)) volume a b :=
    ⟨Integrable.ofReal hs.intervalIntegrable_deriv.1,
      Integrable.ofReal hs.intervalIntegrable_deriv.2⟩
  rw [intervalIntegral.integral_congr_ae h,
    intervalIntegral.integral_add hic (his.mul_const I),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hc.integral_deriv_eq_sub, hs.integral_deriv_eq_sub,
    hcis, hcis]
  simp only [Function.comp_apply]
  push_cast
  ring

/-- The derivative of `trig G c ∘ σ`. -/
private def dtrig (σ : ℝ → ℝ) (G : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ((deriv σ θ : ℝ) : ℂ) * I * trig G (fun k ↦ k * c k) (σ θ)

namespace IsFold

variable {σ : ℝ → ℝ} {L : ℝ≥0}

/-- The bound of the derivative of `trig G c ∘ σ`. -/
private lemma norm_dtrig_le (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    ‖dtrig σ G c θ‖ ≤ L * ‖trig G (fun k ↦ k * c k) (σ θ)‖ := by
  rw [dtrig, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz h.lipschitz) (norm_nonneg _)

/-- The derivative of `trig G c ∘ σ` is in `L²`. -/
private lemma memLp_dtrig (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ) :
    MemLp (dtrig σ G c) 2 turn := by
  have hm : Measurable (dtrig σ G c) :=
    ((measurable_ofReal.comp (measurable_deriv σ)).mul_const I).mul
      ((continuous_trig _ _).comp h.continuous).measurable
  refine MemLp.of_bound hm.aestronglyMeasurable (L * ∑ k ∈ G, ‖(k : ℂ) * c k‖)
    (Eventually.of_forall fun θ ↦ (h.norm_dtrig_le G c θ).trans ?_)
  exact mul_le_mul_of_nonneg_left (norm_trig_le _ _ _) L.coe_nonneg

/-- The coefficients of the derivative of `trig G c ∘ σ`. -/
private lemma circleCoeff_dtrig (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    circleCoeff (dtrig σ G c) n = I * n * circleCoeff (fun θ ↦ trig G c (σ θ)) n := by
  set g : ℤ → ℝ → ℝ := fun k θ ↦ k * σ θ - n * θ with hg
  have hlip : ∀ k : ℤ, LipschitzWith (‖(k : ℝ)‖₊ * L + ‖(n : ℝ)‖₊) (g k) := fun k ↦
    ((lipschitzWith_smul (k : ℝ)).comp h.lipschitz).sub (lipschitzWith_smul (n : ℝ))
  have hint : ∀ k, IntervalIntegrable
      (fun θ ↦ ((deriv (g k) θ : ℝ) : ℂ) * I * cis (g k θ)) volume 0 (2 * π) := by
    intro k
    have hd := ((hlip k).lipschitzOnWith
      (s := uIcc 0 (2 * π))).absolutelyContinuousOnInterval.intervalIntegrable_deriv
    exact ((show IntervalIntegrable (fun θ ↦ ((deriv (g k) θ : ℝ) : ℂ)) volume 0 (2 * π) from
      ⟨Integrable.ofReal hd.1, Integrable.ofReal hd.2⟩).mul_const I).mul_continuousOn
      (continuous_cis.comp (hlip k).continuous).continuousOn
  have hzero : ∀ k, ∫ θ in (0 : ℝ)..2 * π, (((deriv (g k) θ : ℝ) : ℂ)) * I * cis (g k θ) = 0 := by
    intro k
    rw [integral_deriv_mul_cis (hlip k), sub_eq_zero, cis_eq_cis_iff]
    refine ⟨-k - n, ?_⟩
    have := h.add_two_pi 0
    rw [zero_add] at this
    simp only [hg, this]
    push_cast
    ring
  have hae : ∀ᵐ θ, θ ∈ uIoc 0 (2 * π) → dtrig σ G c θ * cis (-(n * θ)) =
      (∑ k ∈ G, c k * ((((deriv (g k) θ : ℝ) : ℂ)) * I * cis (g k θ))) +
        I * n * (trig G c (σ θ) * cis (-(n * θ))) := by
    filter_upwards [h.lipschitz.ae_differentiableAt_real] with θ hθ _
    have hd : ∀ k, deriv (g k) θ = k * deriv σ θ - n := fun k ↦
      (((hθ.hasDerivAt.const_mul (k : ℝ)).sub
        ((hasDerivAt_id θ).const_mul (n : ℝ))).congr_deriv (by ring)).deriv
    have hcis : ∀ k : ℤ, cis (g k θ) = cis (k * σ θ) * cis (-(n * θ)) := fun k ↦ by
      rw [← cis_add, hg]
      ring_nf
    simp only [dtrig, trig, hd, hcis, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hi2 : IntervalIntegrable (fun θ ↦ trig G c (σ θ) * cis (-(n * θ))) volume 0 (2 * π) :=
    (((continuous_trig G c).comp h.continuous).mul
      (continuous_cis.comp (by fun_prop))).intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun θ ↦ ∑ k ∈ G, c k * (((deriv (g k) θ : ℝ) : ℂ) * I * cis (g k θ)))
      volume 0 (2 * π) := by
    simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum G fun k _ ↦ (hint k).const_mul (c k)
  simp only [circleCoeff]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add hi1 (hi2.const_mul _),
    intervalIntegral.integral_finsetSum fun k _ ↦ (hint k).const_mul (c k)]
  simp only [intervalIntegral.integral_const_mul, hzero, mul_zero, Finset.sum_const_zero, zero_add]
  ring

/-! ### The estimate -/

/-- The composition with a fold is bounded on the trigonometric polynomials in `L²`. -/
private lemma sum_coeff_trig_le (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ) (F : Finset ℤ) :
    ∑ n ∈ F, ‖circleCoeff (fun θ ↦ trig G c (σ θ)) n‖ ^ 2 ≤ L * ∑ k ∈ G, ‖c k‖ ^ 2 := by
  have hm : MemLp (trig G c) 2 turn := memLp_trig_comp G c continuous_id
  refine sum_sq_circleCoeff_le (h.memLp_comp (periodic_trig G c) hm) F ?_
  refine (h.integral_norm_sq_comp_le (periodic_trig G c) hm).trans_eq ?_
  rw [integral_norm_sq_trig, mul_left_comm]

/-- The composition with a fold is bounded on the trigonometric polynomials in `H¹`. -/
private lemma sum_deriv_coeff_trig_le (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ)
    (F : Finset ℤ) :
    ∑ n ∈ F, (n : ℝ) ^ 2 * ‖circleCoeff (fun θ ↦ trig G c (σ θ)) n‖ ^ 2 ≤
      (L : ℝ) ^ 3 * ∑ k ∈ G, (k : ℝ) ^ 2 * ‖c k‖ ^ 2 := by
  set d : ℤ → ℂ := fun k ↦ k * c k with hd
  have hm : MemLp (trig G d) 2 turn := memLp_trig_comp G d continuous_id
  have h1 := h.memLp_comp (periodic_trig G d) hm
  have h2 : ∑ n ∈ F, (n : ℝ) ^ 2 * ‖circleCoeff (fun θ ↦ trig G c (σ θ)) n‖ ^ 2 =
      ∑ n ∈ F, ‖circleCoeff (dtrig σ G c) n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [h.circleCoeff_dtrig, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_intCast, mul_pow,
      sq_abs]
  have h3 : ∫ θ in (0 : ℝ)..2 * π, ‖dtrig σ G c θ‖ ^ 2 ≤
      2 * π * ((L : ℝ) ^ 3 * ∑ k ∈ G, ‖d k‖ ^ 2) := by
    have h4 : ∫ θ in (0 : ℝ)..2 * π, ‖dtrig σ G c θ‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..2 * π, (L : ℝ) ^ 2 * ‖trig G d (σ θ)‖ ^ 2 := by
      have hi : ∀ w : ℝ → ℂ, MemLp w 2 turn →
          IntervalIntegrable (fun θ ↦ ‖w θ‖ ^ 2) volume 0 (2 * π) := fun w hw ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).2
          ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw)
      refine intervalIntegral.integral_mono Real.two_pi_pos.le (hi _ (h.memLp_dtrig G c))
        ((hi _ h1).const_mul _) fun θ ↦ ?_
      change ‖dtrig σ G c θ‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖trig G d (σ θ)‖ ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_dtrig_le G c θ) 2
    rw [intervalIntegral.integral_const_mul] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_left (h.integral_norm_sq_comp_le (periodic_trig G d) hm)
      (sq_nonneg _)).trans_eq ?_)
    rw [integral_norm_sq_trig]
    ring
  have h5 : ∑ k ∈ G, (k : ℝ) ^ 2 * ‖c k‖ ^ 2 = ∑ k ∈ G, ‖d k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hd, norm_mul, Complex.norm_intCast, mul_pow, sq_abs]
  rw [h2, h5]
  exact sum_sq_circleCoeff_le (h.memLp_dtrig G c) F h3

/-- The estimate between the two norms: the `K`-functional of the pair `(L², H¹)`. -/
private lemma sum_interp_le (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ) (F : Finset ℤ) (t : ℝ) :
    ∑ n ∈ F, (n : ℝ) ^ 2 / (1 + (n * t) ^ 2) * ‖circleCoeff (fun θ ↦ trig G c (σ θ)) n‖ ^ 2 ≤
      (L + (L : ℝ) ^ 3) * ∑ k ∈ G, (k : ℝ) ^ 2 / (1 + (k * t) ^ 2) * ‖c k‖ ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [mul_zero, zero_pow two_ne_zero, add_zero, div_one]
    refine (h.sum_deriv_coeff_trig_le G c F).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact le_add_of_nonneg_left L.coe_nonneg
  set c₁ : ℤ → ℂ := fun k ↦ ((1 + (k * t) ^ 2)⁻¹ : ℝ) * c k with hc₁
  set c₀ : ℤ → ℂ := fun k ↦ (((k * t) ^ 2 / (1 + (k * t) ^ 2) : ℝ)) * c k with hc₀
  have hsplit : ∀ n, circleCoeff (fun θ ↦ trig G c (σ θ)) n =
      circleCoeff (fun θ ↦ trig G c₀ (σ θ)) n + circleCoeff (fun θ ↦ trig G c₁ (σ θ)) n := by
    intro n
    rw [← circleCoeff_add
      (intervalIntegrable_of_memLp_turn (memLp_trig_comp G c₀ h.continuous))
      (intervalIntegrable_of_memLp_turn (memLp_trig_comp G c₁ h.continuous))]
    congr 1
    funext θ
    simp only [trig, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : (1 : ℂ) + ((k : ℂ) * t) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + (k * t) ^ 2 ≠ 0)
    have h1 : (c₀ k + c₁ k) = c k := by
      simp only [hc₀, hc₁]
      push_cast
      generalize ((k : ℂ) * t) ^ 2 = x at this ⊢
      field_simp
      ring
    rw [← add_mul, h1]
  have hpt : ∀ (n : ℝ) (x y : ℂ), n ^ 2 / (1 + (n * t) ^ 2) * ‖x + y‖ ^ 2 ≤
      (t ^ 2)⁻¹ * ‖x‖ ^ 2 + n ^ 2 * ‖y‖ ^ 2 := by
    intro n x y
    have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    have : 0 ≤ (t ^ 2)⁻¹ * (‖x‖ - (n * t) ^ 2 * ‖y‖) ^ 2 := by positivity
    refine this.trans_eq ?_
    field_simp
    ring
  have h0 := h.sum_coeff_trig_le G c₀ F
  have h1 := h.sum_deriv_coeff_trig_le G c₁ F
  calc _ ≤ ∑ n ∈ F, ((t ^ 2)⁻¹ * ‖circleCoeff (fun θ ↦ trig G c₀ (σ θ)) n‖ ^ 2 +
        (n : ℝ) ^ 2 * ‖circleCoeff (fun θ ↦ trig G c₁ (σ θ)) n‖ ^ 2) :=
        Finset.sum_le_sum fun n _ ↦ by rw [hsplit]; exact hpt _ _ _
    _ ≤ (t ^ 2)⁻¹ * (L * ∑ k ∈ G, ‖c₀ k‖ ^ 2) +
        (L : ℝ) ^ 3 * ∑ k ∈ G, (k : ℝ) ^ 2 * ‖c₁ k‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity)) h1
    _ ≤ _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hn : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * c k‖ = r * ‖c k‖ := fun r hr ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
      simp only [hc₀, hc₁]
      rw [hn _ (by positivity), hn _ (by positivity), ← sub_nonneg]
      have : 0 ≤ ‖c k‖ ^ 2 * (k : ℝ) ^ 2 / (1 + (k * t) ^ 2) ^ 2 *
          ((L : ℝ) ^ 3 * (k * t) ^ 2 + L) := by positivity
      refine this.trans_eq ?_
      field_simp
      ring

/-- `∫₀^∞ n² / (1 + (nt)²) dt = π |n| / 2`. -/
private lemma integral_interp (n : ℝ) :
    IntegrableOn (fun t ↦ n ^ 2 / (1 + (n * t) ^ 2)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), n ^ 2 / (1 + (n * t) ^ 2) = π / 2 * |n| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have he : ∀ t, n ^ 2 / (1 + (n * t) ^ 2) = n ^ 2 * (1 + (|n| * t) ^ 2)⁻¹ := fun t ↦ by
    rw [mul_pow, mul_pow, sq_abs, div_eq_mul_inv]
  simp only [he]
  have hn' : 0 < |n| := abs_pos.2 hn
  refine ⟨(Integrable.integrableOn ?_).const_mul _, ?_⟩
  · exact integrable_inv_one_add_sq.comp_mul_left' hn'.ne'
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x ↦ (1 + x ^ 2)⁻¹) 0 hn', mul_zero,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul, ← sq_abs n]
  field_simp

/-- **The estimate**: the composition with a fold is bounded in `H^{1/2}` on the trigonometric
polynomials. -/
private lemma sum_half_coeff_trig_le (h : IsFold σ L) (G : Finset ℤ) (c : ℤ → ℂ)
    (F : Finset ℤ) :
    ∑ n ∈ F, |(n : ℝ)| * ‖circleCoeff (fun θ ↦ trig G c (σ θ)) n‖ ^ 2 ≤
      (L + (L : ℝ) ^ 3) * ∑ k ∈ G, |(k : ℝ)| * ‖c k‖ ^ 2 := by
  have key : ∀ (s : Finset ℤ) (w : ℤ → ℝ),
      IntegrableOn (fun t : ℝ ↦ ∑ n ∈ s, (n : ℝ) ^ 2 / (1 + (n * t) ^ 2) * w n) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ∑ n ∈ s, (n : ℝ) ^ 2 / (1 + (n * t) ^ 2) * w n =
        π / 2 * ∑ n ∈ s, |(n : ℝ)| * w n := by
    intro s w
    have hi : ∀ n ∈ s, IntegrableOn (fun t : ℝ ↦ (n : ℝ) ^ 2 / (1 + (n * t) ^ 2) * w n) (Ioi 0) :=
      fun n _ ↦ (integral_interp n).1.mul_const _
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    rw [integral_finsetSum _ hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_mul_const, (integral_interp n).2, mul_assoc]
  have h1 := key F fun n ↦ ‖circleCoeff (fun θ ↦ trig G c (σ θ)) n‖ ^ 2
  have h2 := key G fun k ↦ ‖c k‖ ^ 2
  have h3 := integral_mono h1.1 (h2.1.const_mul (L + (L : ℝ) ^ 3))
    fun t ↦ h.sum_interp_le G c F t
  rw [integral_const_mul, h1.2, h2.2, mul_left_comm] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

end IsFold

/-! ### The function of a sequence -/

/-- The function of the argument `∑_{k ≠ 0} |k|^{-1/2} a_k e^{ikθ}`. -/
def halfFun (a : HalfSeq) (θ : ℝ) : ℂ := synth a (θ : AddCircle (2 * π))

/-- `halfFun a` has period `2π`. -/
lemma periodic_halfFun (a : HalfSeq) : Function.Periodic (halfFun a) (2 * π) := fun θ ↦ by
  simp only [halfFun, AddCircle.coe_add_period]

/-- `halfFun a` is square integrable on the circle. -/
lemma memLp_halfFun (a : HalfSeq) : MemLp (halfFun a) 2 turn := by
  have h1 : MemLp (synth a) 2 volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact (Lp.memLp (synth a)).smul_measure ENNReal.ofReal_ne_top
  have h2 := h1.comp_measurePreserving (AddCircle.measurePreserving_mk (2 * π) 0)
  rwa [zero_add] at h2

/-- The Fourier coefficients of `halfFun a`. -/
lemma circleCoeff_halfFun (a : HalfSeq) (k : ℤ) :
    circleCoeff (halfFun a) k = weight k * a k :=
  (fourierCoeff_eq_circleCoeff _ k).symm.trans (fourierCoeff_synth a k)

/-- The `L²` norm of `halfFun a` is at most the norm of `a`. -/
private lemma integral_halfFun_le (a : HalfSeq) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖halfFun a θ‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have ha : HasSum (fun k ↦ ‖a k‖ ^ 2) (‖a‖ ^ 2) := by
    have := lp.hasSum_norm (p := 2) (by norm_num) a
    simpa using this
  refine hasSum_le (fun k ↦ ?_) (hasSum_sq_circleCoeff (memLp_halfFun a)) ha
  rw [circleCoeff_halfFun, norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (norm_weight_le k)) 2

/-- `halfFun` is additive a.e. -/
private lemma halfFun_add (a b : HalfSeq) :
    halfFun (a + b) =ᵐ[volume] fun θ ↦ halfFun a θ + halfFun b θ := by
  have h : synth (a + b) = synth a + synth b := map_add _ _ _
  refine ae_coe_of_ae_haarAddCircle (p := fun x ↦ synth (a + b) x = synth a x + synth b x) ?_
  rw [h]
  exact Lp.coeFn_add _ _

/-- `halfFun` commutes with multiples a.e. -/
private lemma halfFun_smul (z : ℂ) (a : HalfSeq) :
    halfFun (z • a) =ᵐ[volume] fun θ ↦ z * halfFun a θ := by
  have h : synth (z • a) = z • synth a := map_smul _ _ _
  refine ae_coe_of_ae_haarAddCircle (p := fun x ↦ synth (z • a) x = z * synth a x) ?_
  rw [h]
  exact Lp.coeFn_smul _ _

/-- The function of a basis sequence is an exponential. -/
private lemma halfFun_single (k : ℤ) (z : ℂ) :
    halfFun (lp.single 2 k z) =ᵐ[volume] fun θ ↦ weight k * z * cis (k * θ) := by
  have h : synth (lp.single 2 k z) = (weight k * z) • AddCircle.fourierLp 2 k := by
    have h1 : diag weight norm_weight_le (lp.single 2 k z) =
        (weight k * z) • lp.single 2 k (1 : ℂ) := by
      refine lp.ext (funext fun j ↦ ?_)
      rw [diag_apply, lp.coeFn_smul, Pi.smul_apply]
      rcases eq_or_ne j k with rfl | hj
      · rw [lp.single_apply_self, lp.single_apply_self, smul_eq_mul, mul_one]
      · rw [lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, mul_zero, smul_zero]
    change (AddCircle.fourierBasis (T := 2 * π)).repr.symm
      (diag weight norm_weight_le (lp.single 2 k z)) = _
    rw [h1, map_smul, HilbertBasis.repr_symm_single, AddCircle.coe_fourierBasis]
  refine ae_coe_of_ae_haarAddCircle
      (p := fun x ↦ synth (lp.single 2 k z) x = weight k * z * AddCircle.fourier k x) ?_
    |>.mono fun θ hθ ↦ ?_
  · rw [h]
    filter_upwards [Lp.coeFn_smul (weight k * z) (AddCircle.fourierLp (T := 2 * π) 2 k),
      AddCircle.coeFn_fourierLp (T := 2 * π) 2 k] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  · have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hf : AddCircle.fourier k (θ : AddCircle (2 * π)) = cis (k * θ) := by
      rw [AddCircle.fourier_coe_apply, cis]
      congr 1
      push_cast
      field_simp
    rw [halfFun, hθ, hf]

/-- The function of a finite sequence is a trigonometric polynomial. -/
private lemma halfFun_sum (G : Finset ℤ) (a : ℤ → ℂ) :
    halfFun (∑ k ∈ G, lp.single 2 k (a k)) =ᵐ[volume] trig G fun k ↦ weight k * a k := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    have h0 := halfFun_smul 0 0
    simp only [zero_smul, zero_mul] at h0
    filter_upwards [h0] with θ hθ
    simp [trig, hθ]
  | insert j G hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [halfFun_add (lp.single 2 j (a j)) (∑ k ∈ G, lp.single 2 k (a k)),
      halfFun_single j (a j), ih] with θ h1 h2 h3
    rw [h1, h2, h3, trig, trig, Finset.sum_insert hj]

/-! ### The operator -/

namespace IsFold

variable {σ : ℝ → ℝ} {L : ℝ≥0}

/-- `halfFun a ∘ σ` is in `L²`. -/
private lemma memLp_halfFun_comp (h : IsFold σ L) (a : HalfSeq) :
    MemLp (fun θ ↦ halfFun a (σ θ)) 2 turn :=
  h.memLp_comp (periodic_halfFun a) (memLp_halfFun a)

/-- The coefficient of index `n` of the function of `a` composed with `σ`. -/
private def coeffFun (h : IsFold σ L) (n : ℤ) : HalfSeq →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ circleCoeff (fun θ ↦ halfFun a (σ θ)) n
      map_add' := fun a b ↦ by
        rw [← circleCoeff_add (intervalIntegrable_of_memLp_turn (h.memLp_halfFun_comp a))
          (intervalIntegrable_of_memLp_turn (h.memLp_halfFun_comp b))]
        exact circleCoeff_congr_ae (ae_restrict_of_ae (h.ae_comp (halfFun_add a b))) n
      map_smul' := fun z a ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← circleCoeff_const_mul]
        exact circleCoeff_congr_ae (ae_restrict_of_ae (h.ae_comp (halfFun_smul z a))) n }
    (√L) fun a ↦ by
      have h3 : ‖circleCoeff (fun θ ↦ halfFun a (σ θ)) n‖ ^ 2 ≤ L * ‖a‖ ^ 2 := by
        rw [← Finset.sum_singleton (fun m ↦ ‖circleCoeff (fun θ ↦ halfFun a (σ θ)) m‖ ^ 2) n]
        refine sum_sq_circleCoeff_le (h.memLp_halfFun_comp a) _ ?_
        refine (h.integral_norm_sq_comp_le (periodic_halfFun a) (memLp_halfFun a)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          ((inv_mul_le_iff₀ Real.two_pi_pos).1 (integral_halfFun_le a)) L.coe_nonneg
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rwa [mul_pow, Real.sq_sqrt L.coe_nonneg]

/-- The estimate of the composition for every sequence, by density. -/
private lemma sum_sq_coeffFun_le (h : IsFold σ L) (a : HalfSeq) (F : Finset ℤ) :
    ∑ n ∈ F, |(n : ℝ)| * ‖h.coeffFun n a‖ ^ 2 ≤ (L + (L : ℝ) ^ 3) * ‖a‖ ^ 2 := by
  have hlim : Tendsto (fun G : Finset ℤ ↦ ∑ k ∈ G, lp.single 2 k (a k)) atTop (𝓝 a) :=
    lp.hasSum_single (p := 2) (by norm_num) a
  have hcont : Tendsto (fun G : Finset ℤ ↦
      ∑ n ∈ F, |(n : ℝ)| * ‖h.coeffFun n (∑ k ∈ G, lp.single 2 k (a k))‖ ^ 2) atTop
      (𝓝 (∑ n ∈ F, |(n : ℝ)| * ‖h.coeffFun n a‖ ^ 2)) :=
    tendsto_finsetSum _ fun n _ ↦
      ((((h.coeffFun n).continuous.tendsto a).comp hlim).norm.pow 2).const_mul _
  refine le_of_tendsto' hcont fun G ↦ ?_
  have h1 : ∀ n, h.coeffFun n (∑ k ∈ G, lp.single 2 k (a k)) =
      circleCoeff (fun θ ↦ trig G (fun k ↦ weight k * a k) (σ θ)) n := fun n ↦
    circleCoeff_congr_ae (ae_restrict_of_ae (h.ae_comp (halfFun_sum G a))) n
  simp only [h1]
  refine (h.sum_half_coeff_trig_le G _ F).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 : ∀ k ∈ G, |(k : ℝ)| * ‖weight k * a k‖ ^ 2 ≤ ‖a k‖ ^ 2 := by
    intro k _
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk]
    have h3 : ‖weight k‖ ^ 2 = |(k : ℝ)|⁻¹ := by
      rw [weight, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (abs_nonneg _)]
    rw [norm_mul, mul_pow, h3, ← mul_assoc,
      mul_inv_cancel₀ (abs_ne_zero.2 (Int.cast_ne_zero.2 hk)), one_mul]
  refine (Finset.sum_le_sum h2).trans ?_
  have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) a G
  simpa using this

/-- `‖√|n| z‖² = |n| ‖z‖²`. -/
private lemma norm_sqrt_mul_sq (n : ℤ) (z : ℂ) :
    ‖(√|(n : ℝ)| : ℝ) * z‖ ^ 2 = |(n : ℝ)| * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (abs_nonneg _)]

/-- The weighted coefficients of `halfFun a ∘ σ` are in `ℓ²`. -/
private lemma memℓp_comp (h : IsFold σ L) (a : HalfSeq) :
    Memℓp (fun n : ℤ ↦ (√|(n : ℝ)| : ℝ) * h.coeffFun n a) 2 := by
  refine memℓp_gen' (C := (L + (L : ℝ) ^ 3) * ‖a‖ ^ 2) fun F ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_sqrt_mul_sq]
  exact h.sum_sq_coeffFun_le a F

/-- The composition with `σ` in `H^{1/2}`. -/
private def compOp (h : IsFold σ L) : HalfSeq →L[ℂ] HalfSeq :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨_, h.memℓp_comp a⟩
      map_add' := fun a b ↦ lp.ext (funext fun n ↦ by
        change ((√|(n : ℝ)| : ℝ) : ℂ) * h.coeffFun n (a + b) = _
        rw [map_add, mul_add]
        rfl)
      map_smul' := fun z a ↦ lp.ext (funext fun n ↦ by
        change ((√|(n : ℝ)| : ℝ) : ℂ) * h.coeffFun n (z • a) = _
        rw [map_smul, smul_eq_mul, mul_left_comm]
        rfl) }
    (√(L + (L : ℝ) ^ 3)) fun a ↦ by
      refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun F ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ ?_) (h.sum_sq_coeffFun_le a F)
      exact norm_sqrt_mul_sq n _

/-- The values of `compOp a`. -/
private lemma compOp_apply (h : IsFold σ L) (a : HalfSeq) (n : ℤ) :
    h.compOp a n = (√|(n : ℝ)| : ℝ) * circleCoeff (fun θ ↦ halfFun a (σ θ)) n := rfl

/-- If the function of `a` is `u` up to a constant, then `compOp a` is given by the coefficients
of `u ∘ σ`. -/
private lemma compOp_apply_of_coeff (h : IsFold σ L) (u : ℝ → ℂ) (a : HalfSeq)
    (hper : Function.Periodic u (2 * π)) (hu : MemLp u 2 turn)
    (ha : ∀ n : ℤ, n ≠ 0 → weight n * a n = circleCoeff u n) {n : ℤ} (hn : n ≠ 0) :
    h.compOp a n = (√|(n : ℝ)| : ℝ) * circleCoeff (u ∘ σ) n := by
  set κ : ℂ := circleCoeff u 0
  have hconst : ∀ z : ℂ, MemLp (fun _ : ℝ ↦ z) 2 turn := fun z ↦ memLp_const z
  have hd : MemLp (fun θ ↦ halfFun a θ + κ) 2 turn := (memLp_halfFun a).add (hconst κ)
  have hi : ∀ {v : ℝ → ℂ}, MemLp v 2 turn → IntervalIntegrable v volume 0 (2 * π) :=
    intervalIntegrable_of_memLp_turn
  have h0 : (fun θ ↦ u θ - (halfFun a θ + κ)) =ᵐ[turn] 0 := by
    refine ae_eq_zero_of_circleCoeff (hu.sub hd) fun m ↦ ?_
    have h1 : circleCoeff u m = circleCoeff (fun θ ↦ u θ - (halfFun a θ + κ)) m +
        circleCoeff (fun θ ↦ halfFun a θ + κ) m := by
      rw [← circleCoeff_add (u := fun θ ↦ u θ - (halfFun a θ + κ)) (hi (hu.sub hd)) (hi hd)]
      simp only [sub_add_cancel]
    rw [circleCoeff_add (hi (memLp_halfFun a)) (hi (hconst κ)), circleCoeff_halfFun,
      circleCoeff_const] at h1
    rcases eq_or_ne m 0 with rfl | hm
    · rw [ite_eq_left rfl] at h1
      have : weight 0 = 0 := by simp [weight]
      rw [this, zero_mul, zero_add] at h1
      linear_combination -h1
    · rw [ite_eq_right hm, add_zero, ha m hm] at h1
      linear_combination -h1
  have h2 : ∀ᵐ θ, u θ = halfFun a θ + κ := by
    refine ae_of_ae_turn (fun θ ↦ by simp only [hper θ, periodic_halfFun a θ]) ?_
    filter_upwards [h0] with θ hθ
    exact sub_eq_zero.1 hθ
  have h3 : circleCoeff (u ∘ σ) n = circleCoeff (fun θ ↦ halfFun a (σ θ) + κ) n :=
    circleCoeff_congr_ae (ae_restrict_of_ae (h.ae_comp h2)) n
  rw [compOp_apply, h3,
    circleCoeff_add (hi (h.memLp_halfFun_comp a)) (hi (hconst κ)), circleCoeff_const,
    ite_eq_right hn, add_zero]

/-- `C² = 1` on the sequences with `a 0 = 0`. -/
private lemma compOp_compOp (h : IsFold σ L) (a : HalfSeq) (ha : a 0 = 0) :
    h.compOp (h.compOp a) = a := by
  set v : ℝ → ℂ := fun θ ↦ halfFun a (σ θ) with hv
  have hper : Function.Periodic v (2 * π) := fun θ ↦ by
    simp only [hv, h.add_two_pi]
    exact (periodic_halfFun a).sub_eq _
  have hvv : v ∘ σ = halfFun a := by
    funext θ
    simp only [hv, Function.comp_apply, h.involutive θ]
  refine lp.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ha, compOp_apply]
    simp
  rw [h.compOp_apply_of_coeff v (h.compOp a) hper (h.memLp_halfFun_comp a) (fun m hm ↦ ?_) hn,
    hvv, circleCoeff_halfFun, ← mul_assoc, mul_comm _ (weight n), weight_mul_sqrt hn, one_mul]
  rw [compOp_apply, ← mul_assoc, weight_mul_sqrt hm, one_mul]

/-- The integral which appears in Parseval's identity for `⟨J C e_j, C e_k⟩`. -/
private lemma integral_conj_mul_dtrig (h : IsFold σ L) (j k : ℤ) :
    (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
        conj (trig {j} (fun _ ↦ weight j) (σ θ)) * dtrig σ {k} (fun _ ↦ weight k) θ =
      if j = k then -(I * k * (weight k * weight k)) else 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hint : ∀ θ : ℝ, conj (trig {j} (fun _ ↦ weight j) (σ θ)) *
        dtrig σ {k} (fun _ ↦ weight k) θ = weight j * weight k * k *
      (((deriv σ θ : ℝ) : ℂ) * I * cis ((k - j : ℤ) * σ θ)) := by
    intro θ
    have hcis : cis ((k - j : ℤ) * σ θ) = cis (k * σ θ) * conj (cis (j * σ θ)) := by
      rw [cis, cis, cis, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add]
      push_cast
      ring_nf
    have hw : conj (weight j) = weight j := conj_ofReal _
    simp only [dtrig, trig, Finset.sum_singleton, map_mul, hw, hcis]
    ring
  simp only [hint, intervalIntegral.integral_const_mul]
  split_ifs with hjk
  · subst hjk
    have hσ := ((h.lipschitz.lipschitzOnWith
      (s := uIcc 0 (2 * π))).absolutelyContinuousOnInterval).integral_deriv_eq_sub
    have h5 := h.add_two_pi 0
    rw [zero_add] at h5
    have h6 : ∫ θ in (0 : ℝ)..2 * π, ((deriv σ θ : ℝ) : ℂ) = -(2 * π) := by
      rw [intervalIntegral.integral_ofReal, hσ, h5]
      push_cast
      ring
    have h7 : ∀ x : ℝ, cis (((j - j : ℤ) : ℝ) * x) = 1 := fun x ↦ by simp [cis]
    simp only [h7, mul_one, intervalIntegral.integral_mul_const, h6]
    field_simp
  · have h5 := integral_deriv_mul_cis ((lipschitzWith_smul (((k - j : ℤ)) : ℝ)).comp
      h.lipschitz) 0 (2 * π)
    have h6 : ∫ θ in (0 : ℝ)..2 * π, ((deriv σ θ : ℝ) : ℂ) * I * cis ((k - j : ℤ) * σ θ) = 0 := by
      have hm : ((k - j : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hjk))
      have h8 : ((k - j : ℤ) : ℂ) *
          ∫ θ in (0 : ℝ)..2 * π, ((deriv σ θ : ℝ) : ℂ) * I * cis ((k - j : ℤ) * σ θ) = 0 := by
        rw [← intervalIntegral.integral_const_mul]
        have h7 : cis (((k - j : ℤ) : ℝ) * σ (2 * π)) = cis (((k - j : ℤ) : ℝ) * σ 0) := by
          rw [cis_eq_cis_iff]
          refine ⟨-(k - j), ?_⟩
          have := h.add_two_pi 0
          rw [zero_add] at this
          rw [this]
          push_cast
          ring
        simp only [Function.comp_def, smul_eq_mul] at h5
        rw [h7, sub_self] at h5
        rw [← h5]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [deriv_const_mul_field]
        push_cast
        ring
      exact (mul_eq_zero.1 h8).resolve_left hm
    rw [h6, mul_zero, mul_zero]

/-- The form `⟨J C ·, C ·⟩` on the basis vectors. -/
private lemma inner_compOp_single (h : IsFold σ L) (j k : ℤ) :
    ⟪halfSign (h.compOp (lp.single 2 j 1)), h.compOp (lp.single 2 k 1)⟫_ℂ =
      -⟪halfSign (lp.single 2 j 1), lp.single 2 k (1 : ℂ)⟫_ℂ := by
  set e : ℤ → ℝ → ℂ := fun m θ ↦ trig {m} (fun _ ↦ weight m) (σ θ)
  set de : ℝ → ℂ := dtrig σ {k} (fun _ ↦ weight k)
  have hC : ∀ m n : ℤ, h.compOp (lp.single 2 m 1) n = (√|(n : ℝ)| : ℝ) * circleCoeff (e m) n := by
    intro m n
    rw [compOp_apply]
    congr 1
    refine circleCoeff_congr_ae (ae_restrict_of_ae (h.ae_comp (p := fun θ ↦
      halfFun (lp.single 2 m 1) θ = trig {m} (fun _ ↦ weight m) θ) ?_)) n
    filter_upwards [halfFun_single m 1] with θ hθ
    rw [hθ, trig, Finset.sum_singleton, mul_one]
  have hterm : ∀ n, I * ⟪halfSign (h.compOp (lp.single 2 j 1)) n,
        h.compOp (lp.single 2 k 1) n⟫_ℂ =
      conj (circleCoeff (e j) n) * circleCoeff de n := by
    intro n
    have hs : (n.sign : ℂ) * ((√|(n : ℝ)| : ℝ) * (√|(n : ℝ)| : ℝ)) = n := by
      rw [← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), ← Int.cast_abs, ofReal_intCast,
        ← Int.cast_mul, Int.sign_mul_abs]
    have hd : circleCoeff de n = I * n * circleCoeff (e k) n := h.circleCoeff_dtrig _ _ n
    rw [halfSign_apply, hC, hC, hd, RCLike.inner_apply, map_mul, map_mul, conj_ofReal,
      map_intCast]
    linear_combination (I * circleCoeff (e k) n * conj (circleCoeff (e j) n)) * hs
  have h1 := (lp.hasSum_inner (𝕜 := ℂ) (halfSign (h.compOp (lp.single 2 j 1)))
    (h.compOp (lp.single 2 k 1))).mul_left I
  simp only [hterm] at h1
  have h2 := hasSum_conj_circleCoeff_mul (u := e j) (v := de)
    (memLp_trig_comp _ _ h.continuous) (h.memLp_dtrig _ _)
  have h3 := h1.unique h2
  have h4 := h.integral_conj_mul_dtrig j k
  have h8 : ⟪halfSign (lp.single 2 j 1), lp.single 2 k (1 : ℂ)⟫_ℂ =
      if j = k then (k.sign : ℂ) else 0 := by
    rw [lp.inner_single_right, halfSign_apply]
    split_ifs with hjk
    · subst hjk
      simp
    · simp [Ne.symm hjk]
  have h9 : (k : ℂ) * (weight k * weight k) = k.sign := by
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk]
    have h10 : (k.sign : ℂ) * ((√|(k : ℝ)| : ℝ) * (√|(k : ℝ)| : ℝ)) = k := by
      rw [← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), ← Int.cast_abs, ofReal_intCast,
        ← Int.cast_mul, Int.sign_mul_abs]
    conv_lhs => rw [← h10]
    linear_combination (k.sign : ℂ) * (weight k * (√|(k : ℝ)| : ℝ) + 1) * weight_mul_sqrt hk
  refine mul_left_cancel₀ I_ne_zero (h3.trans (h4.trans ?_))
  rw [h8]
  split_ifs
  · rw [← h9]
    ring
  · simp

/-- `C` changes the sign of the form `⟨J ·, ·⟩`. -/
private lemma inner_compOp (h : IsFold σ L) (a b : HalfSeq) :
    ⟪halfSign (h.compOp a), h.compOp b⟫_ℂ = -⟪halfSign a, b⟫_ℂ := by
  set A : HalfSeq →L[ℂ] HalfSeq :=
    (ContinuousLinearMap.adjoint h.compOp).comp (halfSign.comp h.compOp)
  have hAi : ∀ x y, ⟪A x, y⟫_ℂ = ⟪halfSign (h.compOp x), h.compOp y⟫_ℂ := fun x y ↦
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hsum : ∀ x : HalfSeq, HasSum (fun k : ℤ ↦ lp.single 2 k (x k)) x := fun x ↦
    lp.hasSum_single (p := 2) (by norm_num) x
  have hsingle : ∀ (k : ℤ) (z : ℂ), lp.single 2 k z = z • (lp.single 2 k 1 : HalfSeq) :=
    fun k z ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
  have h1 : ∀ j : ℤ, A (lp.single 2 j 1) = -halfSign (lp.single 2 j 1) := by
    intro j
    refine ext_inner_right ℂ fun y ↦ ?_
    have h2 : (innerSL ℂ (A (lp.single 2 j 1))) = innerSL ℂ (-halfSign (lp.single 2 j 1)) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      refine ((hsum x).mapL _).unique (((hsum x).mapL _).congr_fun fun k ↦ ?_)
      rw [hsingle k (x k), map_smul, map_smul, innerSL_apply_apply, innerSL_apply_apply, hAi,
        inner_neg_left, h.inner_compOp_single]
    exact DFunLike.congr_fun h2 y
  have h3 : A = -halfSign := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine ((hsum x).mapL A).unique (((hsum x).mapL (-halfSign)).congr_fun fun k ↦ ?_)
    rw [hsingle k (x k), map_smul, map_smul, h1]
    rfl
  rw [← hAi, h3, neg_apply, inner_neg_left]

end IsFold

/-- The composition with a fold, as an operator `C` of `ℓ²(ℤ)`: if `a n = √|n| û(n)` for `n ≠ 0`,
then `C a n = √|n| (u ∘ σ)^(n)` for `n ≠ 0`. -/
theorem IsFold.exists_compOperator {σ : ℝ → ℝ} {L : ℝ≥0} (h : IsFold σ L) :
    ∃ C : HalfSeq →L[ℂ] HalfSeq, (∀ a, C a 0 = 0) ∧ (∀ a, a 0 = 0 → C (C a) = a) ∧
      (∀ a b, ⟪halfSign (C a), C b⟫_ℂ = -⟪halfSign a, b⟫_ℂ) ∧
      ∀ (u : ℝ → ℂ) (a : HalfSeq), Function.Periodic u (2 * π) →
        MemLp u 2 (volume.restrict (Ioc 0 (2 * π))) →
        (∀ n : ℤ, n ≠ 0 → a n = (√|(n : ℝ)| : ℝ) * circleCoeff u n) →
        ∀ n : ℤ, n ≠ 0 → C a n = (√|(n : ℝ)| : ℝ) * circleCoeff (u ∘ σ) n := by
  refine ⟨h.compOp, fun a ↦ ?_, h.compOp_compOp, h.inner_compOp, fun u a hper hu ha n hn ↦
    h.compOp_apply_of_coeff u a hper hu (fun m hm ↦ ?_) hn⟩
  · rw [h.compOp_apply]
    simp
  · rw [ha m hm, ← mul_assoc, weight_mul_sqrt hm, one_mul]

end PolyaTchebotarev
