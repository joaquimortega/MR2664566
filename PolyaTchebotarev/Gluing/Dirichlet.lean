/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.CircleFourier

/-!
# Dirichlet's principle in a ring

In the coordinate `ζ = x + iy`, `z = e^{iζ}`, the disc is the half plane `y > 0` with period `2π` in
`x`. For a function `Ψ` of class `C¹` that vanishes for `y ≥ Y`:

* `integral_mul_deriv_eq`: Green's formula with the differential of a holomorphic function;
* `sum_abs_mul_sq_circleCoeff_le`: the Dirichlet integral of `Ψ` over `y > η` bounds the norm in
  `H^{1/2}` of its values on the line `y = η`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The gradient of `Ψ` as a complex number, `i ∂ₓΨ - ∂_yΨ`; its modulus is `|∇Ψ|`. -/
def gradC (Ψ : ℂ → ℝ) (ζ : ℂ) : ℂ := (fderiv ℝ Ψ ζ 1 : ℂ) * I - fderiv ℝ Ψ ζ I

/-- The integral over a rectangle of the plane as an iterated integral. -/
private lemma setIntegral_rect_eq {g : ℂ → ℂ} {η Y : ℝ} (hηY : η ≤ Y)
    (hg : ContinuousOn g (Icc 0 (2 * π) ×ℂ Icc η Y)) :
    ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, g ζ =
      ∫ x in (0 : ℝ)..2 * π, ∫ y in η..Y, g (x + y * I) := by
  have hsymm : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = p.1 + p.2 * I := fun p ↦
    mk_eq_add_mul_I p.1 p.2
  have hpre : measurableEquivRealProd.symm ⁻¹' (Ioc 0 (2 * π) ×ℂ Ioc η Y) =
      Ioc 0 (2 * π) ×ˢ Ioc η Y := rfl
  rw [← (volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _), hpre, Measure.volume_eq_prod]
  simp_rw [hsymm]
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.1 + p.2 * I)) (Icc 0 (2 * π) ×ˢ Icc η Y) := by
    refine hg.comp (by fun_prop) fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := mem_prod.1 hp
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, add_im, mul_I_im,
      zero_add]
    exact ⟨h1, h2⟩
  rw [setIntegral_prod _ ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)),
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [intervalIntegral.integral_of_le hηY]

/-- The gradient of a `C¹` function is continuous. -/
lemma continuousOn_gradC {Ψ : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hΨ : ContDiffOn ℝ 1 Ψ O) : ContinuousOn (gradC Ψ) O := by
  have h := hΨ.continuousOn_fderiv_of_isOpen hO le_rfl
  have h1 : ∀ v : ℂ, ContinuousOn (fun ζ ↦ (fderiv ℝ Ψ ζ v : ℂ)) O := fun v ↦
    continuous_ofReal.comp_continuousOn (h.clm_apply continuousOn_const)
  exact ((h1 1).mul continuousOn_const).sub (h1 I)

/-- Green's formula in a rectangle: `∫ Ψ k dx = ∬ (i ∂ₓΨ - ∂_yΨ) k dx dy`, for `k` holomorphic of
period `2π` and `Ψ` of class `C¹`, of period `2π`, zero on the line `y = Y`. -/
theorem integral_mul_deriv_eq {Ψ : ℂ → ℝ} {k : ℂ → ℂ} {η Y : ℝ} (hηY : η ≤ Y) {O : Set ℂ}
    (hO : IsOpen O) (hsub : {ζ : ℂ | η ≤ ζ.im ∧ ζ.im ≤ Y} ⊆ O) (hΨ : ContDiffOn ℝ 1 Ψ O)
    (hk : DifferentiableOn ℂ k O) (hΨp : ∀ ζ : ℂ, Ψ (ζ + (2 * π : ℝ)) = Ψ ζ)
    (hkp : ∀ ζ : ℂ, k (ζ + (2 * π : ℝ)) = k ζ) (hΨ0 : ∀ ζ : ℂ, ζ.im = Y → Ψ ζ = 0) :
    ∫ x in (0 : ℝ)..2 * π, Ψ (x + η * I) * k (x + η * I) =
      ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, gradC Ψ ζ * k ζ := by
  have hR : ∀ ζ : ℂ, ζ.re ∈ Icc 0 (2 * π) → ζ.im ∈ Icc η Y → ζ ∈ O := fun ζ _ h ↦
    hsub ⟨h.1, h.2⟩
  set f : ℂ → ℂ := fun ζ ↦ (Ψ ζ : ℂ) * k ζ with hf
  set f' : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦
    (Ψ ζ : ℂ) • (deriv k ζ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ +
      k ζ • ofRealCLM.comp (fderiv ℝ Ψ ζ)
  have hfc : ContinuousOn f O :=
    (continuous_ofReal.comp_continuousOn hΨ.continuousOn).mul hk.continuousOn
  have hfd : ∀ ζ ∈ O, HasFDerivAt f (f' ζ) ζ := by
    intro ζ hζ
    have h1 : HasFDerivAt (fun ξ ↦ (Ψ ξ : ℂ)) (ofRealCLM.comp (fderiv ℝ Ψ ζ)) ζ :=
      ofRealCLM.hasFDerivAt.comp ζ
        ((hΨ.contDiffAt (hO.mem_nhds hζ)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt k ((deriv k ζ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) ζ :=
      (hk.differentiableAt (hO.mem_nhds hζ)).hasDerivAt.complexToReal_fderiv
    exact h1.mul h2
  have hdbar : ∀ ζ : ℂ, I • f' ζ 1 - f' ζ I = gradC Ψ ζ * k ζ := by
    intro ζ
    have e : ∀ v : ℂ, f' ζ v = (Ψ ζ : ℂ) * (deriv k ζ * v) + k ζ * (fderiv ℝ Ψ ζ v : ℂ) :=
      fun v ↦ rfl
    rw [e, e, gradC]
    linear_combination (Ψ ζ : ℂ) * deriv k ζ * (mul_one I - mul_comm I 1)
  have hgc : ContinuousOn (fun ζ ↦ gradC Ψ ζ * k ζ) (Icc 0 (2 * π) ×ℂ Icc η Y) :=
    ((continuousOn_gradC hO hΨ).mul hk.continuousOn).mono fun ζ hζ ↦ hR ζ hζ.1 hζ.2
  have hrect : (uIcc (⟨0, η⟩ : ℂ).re (⟨2 * π, Y⟩ : ℂ).re ×ℂ
      uIcc (⟨0, η⟩ : ℂ).im (⟨2 * π, Y⟩ : ℂ).im) = Icc 0 (2 * π) ×ℂ Icc η Y := by
    simp only [uIcc_of_le Real.two_pi_pos.le, uIcc_of_le hηY]
  have key := integral_boundary_rect_of_hasFDerivAt_real_off_countable f f' ⟨0, η⟩ ⟨2 * π, Y⟩ ∅
    countable_empty (hrect ▸ hfc.mono fun ζ hζ ↦ hR ζ hζ.1 hζ.2) (by
      rintro ζ ⟨⟨-, hζ⟩, -⟩
      simp only [min_eq_left hηY, max_eq_right hηY] at hζ
      exact hfd ζ (hsub ⟨hζ.1.le, hζ.2.le⟩)) (by
      rw [hrect]
      simp_rw [hdbar]
      exact hgc.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc))
  simp only [hdbar] at key
  have htop : ∫ x in (0 : ℝ)..2 * π, f (x + Y * I) = 0 := by
    have : ∀ x : ℝ, f (x + Y * I) = 0 := fun x ↦ by
      simp only [hf, hΨ0 (x + Y * I) (by simp), ofReal_zero, zero_mul]
    simp only [this, intervalIntegral.integral_zero]
  have hside : ∀ y : ℝ, f ((2 * π : ℝ) + y * I) = f ((0 : ℝ) + y * I) := by
    intro y
    have e : ((2 * π : ℝ) : ℂ) + y * I = ((0 : ℝ) + y * I) + (2 * π : ℝ) := by
      rw [ofReal_zero, zero_add, add_comm]
    simp only [hf, e, hΨp, hkp]
  simp only [htop, hside, sub_zero, add_sub_cancel_right] at key
  rw [setIntegral_rect_eq hηY hgc]
  exact key

/-- The holomorphic function `∑ i n c_n e^{in(ζ - iη)}` used in Dirichlet's principle. -/
private def testFun (c : ℕ → ℂ) (η : ℝ) (s : Finset ℕ) (ζ : ℂ) : ℂ :=
  ∑ n ∈ s, I * n * c n * cexp ((n : ℂ) * I * (ζ - η * I))

/-- `testFun` is entire. -/
private lemma differentiable_testFun (c : ℕ → ℂ) (η : ℝ) (s : Finset ℕ) :
    Differentiable ℂ (testFun c η s) := by
  unfold testFun
  fun_prop

/-- `testFun` has period `2π`. -/
private lemma testFun_periodic (c : ℕ → ℂ) (η : ℝ) (s : Finset ℕ) (ζ : ℂ) :
    testFun c η s (ζ + (2 * π : ℝ)) = testFun c η s ζ := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have e : (n : ℂ) * I * (ζ + (2 * π : ℝ) - η * I) =
      (n : ℂ) * I * (ζ - η * I) + n * (2 * π * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

/-- The square integral of `testFun` over a horizontal period. -/
private lemma integral_norm_sq_testFun (c : ℕ → ℂ) (η : ℝ) (s : Finset ℕ) (y : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, ‖testFun c η s (x + y * I)‖ ^ 2 =
      2 * π * ∑ n ∈ s, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 * Real.exp (-(2 * n) * (y - η)) := by
  have h1 : ∀ x : ℝ, testFun c η s (x + y * I) = trig (s.map Nat.castEmbedding)
      (fun k ↦ I * k * c k.toNat * (Real.exp (-k * (y - η)) : ℂ)) x := by
    intro x
    rw [trig, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast]
    rw [cis, ofReal_exp, mul_assoc _ (cexp _), ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination ((n : ℂ) * (y - η)) * I_sq
  simp_rw [h1]
  rw [integral_norm_sq_trig, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have e : Real.exp (-(2 * n) * (y - η)) = Real.exp (-n * (y - η)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  simp only [Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast]
  rw [e, norm_mul, norm_mul, norm_mul, norm_I, RCLike.norm_natCast, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  ring

/-- `∫_η^Y e^{-a (y - η)} dy ≤ 1 / a`. -/
private lemma integral_exp_neg_le {a η Y : ℝ} (ha : 0 < a) :
    ∫ y in η..Y, Real.exp (-a * (y - η)) ≤ a⁻¹ := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ -a⁻¹ * Real.exp (-a * (y - η)))
      (Real.exp (-a * (y - η))) y := by
    intro y
    have h := ((((hasDerivAt_id y).sub_const η).const_mul (-a)).exp).const_mul (-a⁻¹)
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), sub_self, mul_zero, Real.exp_zero]
  have : 0 ≤ a⁻¹ * Real.exp (-a * (Y - η)) := by positivity
  linarith

/-- The Dirichlet integral of the primitive of `testFun`. -/
private lemma setIntegral_norm_sq_testFun_le (c : ℕ → ℂ) {η Y : ℝ} (hηY : η ≤ Y) {s : Finset ℕ}
    (hs : ∀ n ∈ s, 0 < n) :
    ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, ‖testFun c η s ζ‖ ^ 2 ≤
      π * ∑ n ∈ s, (n : ℝ) * ‖c n‖ ^ 2 := by
  have hcont : Continuous fun ζ ↦ ‖testFun c η s ζ‖ ^ 2 :=
    (differentiable_testFun c η s).continuous.norm.pow 2
  have h1 : ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, ‖testFun c η s ζ‖ ^ 2 =
      ∫ y in η..Y, ∫ x in (0 : ℝ)..2 * π, ‖testFun c η s (x + y * I)‖ ^ 2 := by
    apply ofReal_injective
    have h := setIntegral_rect_eq (g := fun ζ ↦ ((‖testFun c η s ζ‖ ^ 2 : ℝ) : ℂ)) hηY
      (continuous_ofReal.comp hcont).continuousOn
    rw [← integral_complex_ofReal, h]
    simp_rw [intervalIntegral.integral_ofReal]
    refine congrArg ofReal (MeasureTheory.intervalIntegral_intervalIntegral_swap ?_)
    exact ((hcont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1 : ℂ) + p.2 * I)).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [h1]
  simp_rw [integral_norm_sq_testFun]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    fun n _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hs n hn
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_exp_neg_le (by positivity : (0 : ℝ) < 2 * n)) (by positivity))
    Real.two_pi_pos.le).trans_eq ?_
  field_simp

/-- The boundary term of `testFun` is `2π i ∑ n |c_n|²`. -/
private lemma integral_mul_testFun {u : ℝ → ℝ} (hu : Continuous u) (η : ℝ) (s : Finset ℕ) :
    ∫ x in (0 : ℝ)..2 * π,
        (u x : ℂ) * testFun (fun n ↦ circleCoeff (fun x ↦ u x) n) η s (x + η * I) =
      I * (2 * π * ∑ n ∈ s, (n : ℝ) * ‖circleCoeff (fun x ↦ u x) n‖ ^ 2 : ℝ) := by
  set c : ℕ → ℂ := fun n ↦ circleCoeff (fun x ↦ u x) n with hc
  have h1 : ∀ x : ℝ, (u x : ℂ) * testFun c η s (x + η * I) =
      ∑ n ∈ s, I * n * c n * ((u x : ℂ) * cis (-(((-(n : ℤ) : ℤ) : ℝ) * x))) := by
    intro x
    rw [testFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have e : cexp ((n : ℂ) * I * ((x : ℂ) + η * I - η * I)) =
        cis (-(((-(n : ℤ) : ℤ) : ℝ) * x)) := by
      rw [cis]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  have h2 : ∀ n : ℕ, ∫ x in (0 : ℝ)..2 * π, (u x : ℂ) * cis (-(((-(n : ℤ) : ℤ) : ℝ) * x)) =
      2 * π * (starRingEnd ℂ) (c n) := by
    intro n
    rw [hc]
    simp only
    rw [conj_circleCoeff_ofReal, circleCoeff, mul_inv_cancel_left₀]
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold cis
    fun_prop]
  simp_rw [intervalIntegral.integral_const_mul, h2]
  rw [ofReal_mul, ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have e : circleCoeff (fun x ↦ u x) n = c n := rfl
  rw [e, ofReal_mul, ofReal_mul, ofReal_pow, ← mul_conj', ofReal_natCast, ofReal_ofNat]
  ring

/-- The bound of the positive frequencies. -/
private lemma sum_nat_mul_sq_circleCoeff_le {Ψ : ℂ → ℝ} {η Y : ℝ} (hηY : η ≤ Y) {O : Set ℂ}
    (hO : IsOpen O) (hsub : {ζ : ℂ | η ≤ ζ.im ∧ ζ.im ≤ Y} ⊆ O) (hΨ : ContDiffOn ℝ 1 Ψ O)
    (hΨp : ∀ ζ : ℂ, Ψ (ζ + (2 * π : ℝ)) = Ψ ζ) (hΨ0 : ∀ ζ : ℂ, ζ.im = Y → Ψ ζ = 0) {D : ℝ}
    (hD : ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, ‖gradC Ψ ζ‖ ^ 2 ≤ D) {s : Finset ℕ}
    (hs : ∀ n ∈ s, 0 < n) :
    ∑ n ∈ s, (n : ℝ) * ‖circleCoeff (fun x ↦ Ψ (x + η * I)) n‖ ^ 2 ≤ D / (4 * π) := by
  set c : ℕ → ℂ := fun n ↦ circleCoeff (fun x ↦ Ψ (x + η * I)) n with hc
  set S := ∑ n ∈ s, (n : ℝ) * ‖c n‖ ^ 2 with hS
  set R : Set ℂ := Ioc 0 (2 * π) ×ℂ Ioc η Y with hR
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ by positivity
  have hu : Continuous fun x : ℝ ↦ Ψ (x + η * I) :=
    hΨ.continuousOn.comp_continuous (by fun_prop) fun x ↦ hsub (by simpa using hηY)
  have hgreen := integral_mul_deriv_eq (k := testFun c η s) hηY hO hsub hΨ
    (differentiable_testFun c η s).differentiableOn hΨp (testFun_periodic c η s) hΨ0
  rw [hc, integral_mul_testFun hu, ← hc, ← hS, ← hR] at hgreen
  have hKR : IsCompact (Icc 0 (2 * π) ×ℂ Icc η Y) := isCompact_Icc.reProdIm isCompact_Icc
  have hRK : R ⊆ Icc 0 (2 * π) ×ℂ Icc η Y := fun ζ hζ ↦
    ⟨Ioc_subset_Icc_self hζ.1, Ioc_subset_Icc_self hζ.2⟩
  have hKO : Icc 0 (2 * π) ×ℂ Icc η Y ⊆ O := fun ζ hζ ↦ hsub ⟨hζ.2.1, hζ.2.2⟩
  have hLp : ∀ g : ℂ → ℂ, ContinuousOn g O →
      MemLp (fun ζ ↦ ‖g ζ‖) (ENNReal.ofReal 2) (volume.restrict R) := by
    intro g hg
    have : IsFiniteMeasure (volume.restrict R) :=
      isFiniteMeasure_restrict.2 ((measure_mono hRK).trans_lt hKR.measure_lt_top).ne
    have hm : AEStronglyMeasurable (fun ζ ↦ ‖g ζ‖) (volume.restrict R) :=
      (((hg.mono hKO).norm.aestronglyMeasurable hKR.measurableSet).mono_set hRK)
    obtain ⟨C, hC⟩ := hKR.exists_bound_of_continuousOn (hg.mono hKO)
    refine MemLp.of_bound hm C ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet R from
      (measurableSet_Ioc.preimage measurable_re).inter
        (measurableSet_Ioc.preimage measurable_im))] with ζ hζ
    rw [norm_norm]
    exact hC ζ (hRK hζ)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict R)
    Real.HolderConjugate.two_two
    (ae_of_all _ fun ζ ↦ norm_nonneg (gradC Ψ ζ))
    (ae_of_all _ fun ζ ↦ norm_nonneg (testFun c η s ζ))
    (hLp _ (continuousOn_gradC hO hΨ))
    (hLp _ (differentiable_testFun c η s).continuous.continuousOn)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hK : ∫ ζ in R, ‖testFun c η s ζ‖ ^ 2 ≤ π * S := setIntegral_norm_sq_testFun_le c hηY hs
  have hmain : 2 * π * S ≤ √D * √(π * S) := by
    have h1 := congrArg norm hgreen
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by positivity)] at h1
    rw [h1]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_mul]
    exact hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hD) (Real.sqrt_le_sqrt hK)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hD0 : 0 ≤ D := (integral_nonneg fun ζ ↦ sq_nonneg _).trans hD
  have hsq := pow_le_pow_left₀ (by positivity) hmain 2
  rw [mul_pow (√D), Real.sq_sqrt hD0, Real.sq_sqrt (by positivity)] at hsq
  rw [le_div_iff₀ (by positivity)]
  rcases hS0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hD0
  refine le_of_mul_le_mul_left ?_ (mul_pos Real.pi_pos h)
  linear_combination hsq

/-- Dirichlet's principle: the Dirichlet integral bounds `∑ |n| |c_n|²`, where `c_n` are the Fourier
coefficients of the values on the line `y = η`. -/
theorem sum_abs_mul_sq_circleCoeff_le {Ψ : ℂ → ℝ} {η Y : ℝ} (hηY : η ≤ Y) {O : Set ℂ}
    (hO : IsOpen O) (hsub : {ζ : ℂ | η ≤ ζ.im ∧ ζ.im ≤ Y} ⊆ O) (hΨ : ContDiffOn ℝ 1 Ψ O)
    (hΨp : ∀ ζ : ℂ, Ψ (ζ + (2 * π : ℝ)) = Ψ ζ) (hΨ0 : ∀ ζ : ℂ, ζ.im = Y → Ψ ζ = 0) {D : ℝ}
    (hD : ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, ‖gradC Ψ ζ‖ ^ 2 ≤ D) (s : Finset ℤ) :
    ∑ n ∈ s, |(n : ℝ)| * ‖circleCoeff (fun x ↦ Ψ (x + η * I)) n‖ ^ 2 ≤ D / (2 * π) := by
  set c : ℤ → ℂ := fun n ↦ circleCoeff (fun x ↦ Ψ (x + η * I)) n with hc
  set g : ℤ → ℝ := fun n ↦ |(n : ℝ)| * ‖c n‖ ^ 2 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by positivity
  set N := s.sup Int.natAbs
  set P : Finset ℤ := (Finset.Icc 1 N).image fun n : ℕ ↦ (n : ℤ) with hP
  set Q : Finset ℤ := (Finset.Icc 1 N).image fun n : ℕ ↦ -(n : ℤ) with hQ
  have hsPQ : s ⊆ (P ∪ Q) ∪ {0} := by
    intro n hn
    have h1 : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hn
    simp only [hP, hQ, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
    rcases lt_trichotomy n 0 with h | h | h
    · exact Or.inl (Or.inr ⟨n.natAbs, ⟨by omega, h1⟩, by omega⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨n.natAbs, ⟨by omega, h1⟩, by omega⟩)
  have hunion : ∀ A B : Finset ℤ, ∑ n ∈ A ∪ B, g n ≤ ∑ n ∈ A, g n + ∑ n ∈ B, g n := by
    intro A B
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ hg0 n)
  set S := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2
  have hPS : ∑ n ∈ P, g n = S := by
    rw [hP, Finset.sum_image fun a _ b _ h ↦ Int.ofNat_inj.1 h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hg, Int.cast_natCast, Nat.abs_cast]
  have hQS : ∑ n ∈ Q, g n = S := by
    rw [hQ, Finset.sum_image fun a _ b _ h ↦ Int.ofNat_inj.1 (neg_injective h)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have e : ‖c (-n)‖ = ‖c n‖ := by
      simp only [hc]
      rw [← conj_circleCoeff_ofReal (fun x ↦ Ψ (x + η * I)), RCLike.norm_conj]
    simp only [hg, e, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
  have hSD : S ≤ D / (4 * π) :=
    sum_nat_mul_sq_circleCoeff_le hηY hO hsub hΨ hΨp hΨ0 hD
      fun n hn ↦ (Finset.mem_Icc.1 hn).1
  have h0 : ∑ n ∈ ({0} : Finset ℤ), g n = 0 := by simp [hg]
  calc ∑ n ∈ s, g n ≤ ∑ n ∈ (P ∪ Q) ∪ {0}, g n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsPQ fun n _ _ ↦ hg0 n
    _ ≤ (∑ n ∈ P, g n + ∑ n ∈ Q, g n) + ∑ n ∈ ({0} : Finset ℤ), g n :=
        (hunion _ _).trans (add_le_add (hunion _ _) le_rfl)
    _ = 2 * S := by rw [hPS, hQS, h0]; ring
    _ ≤ 2 * (D / (4 * π)) := by linarith
    _ = D / (2 * π) := by ring

end PolyaTchebotarev
