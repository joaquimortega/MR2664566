/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Partition

/-!
# The linear problem of the welding

For every nested partition `P` there is a function `w` on the circle with Fourier series
`e^{-iθ} + ∑_{m ≥ 0} a_m e^{imθ}`, `∑ m |a_m|² < ∞`, which is even with respect to the involution
`τ` of `P` (`exists_boundary_function`). These are the boundary values of the exterior map of
Theorem 2.3 of the paper. The paper obtains them from quasiconformal weldings (Lemmas 3.1 and 3.2);
here they come from an orthogonal projection in `ℓ²(ℤ)`.

The involution is first defined on the line, as `tauLine`, where it preserves Lebesgue measure, and
then transported to the circle `ℝ / 2πℤ`. With `T a = ∑_{k ≠ 0} |k|^{-1/2} a_k e_k` and `J` the
multiplication by the sign of `k`, the space `N` consists of the `a` with `a_0 = 0` such that `T a`
is even, and the key lemma states that a sequence with `a_0 = 0` orthogonal to `J N` belongs to `N`.
The relation `v̂_k = i k Φ̂_k` between a function and its primitive is obtained by Fubini's theorem.

See `blueprint/M02_Hilbert.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `w`, a function of the argument, is square integrable on the circle and has Fourier series
`c e^{-iθ} + ∑_{m ≥ 0} a_m e^{imθ}`. -/
structure HasBoundaryCoeff (w : ℝ → ℂ) (c : ℂ) (a : ℕ → ℂ) : Prop where
  periodic : Function.Periodic w (2 * π)
  memLp : MemLp w 2 (volume.restrict (Ioc 0 (2 * π)))
  coeff_nat : ∀ m : ℕ, (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w θ * cis (-(m * θ)) = a m
  coeff_neg_one : (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w θ * cis θ = c
  coeff_neg : ∀ m : ℕ, 2 ≤ m → ∫ θ in (0 : ℝ)..2 * π, w θ * cis (m * θ) = 0

local instance : Fact ((0 : ℝ) < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The involution on the line and on the circle -/

namespace NestedPartition

variable {n : ℕ} (P : NestedPartition n)

/-- The involution `τ` on arguments: `refl k` on the interval `k`, the identity elsewhere. -/
private def tauLine (θ : ℝ) : ℝ :=
  θ + ∑ k, (P.arc k).indicator (fun t ↦ P.refl k t - t) θ

private lemma tauLine_of_mem {k : Fin (2 * n)} {θ : ℝ} (h : θ ∈ P.arc k) :
    P.tauLine θ = P.refl k θ := by
  rw [tauLine, Finset.sum_eq_single k, indicator_of_mem h]
  · ring
  · intro j _ hj
    exact indicator_of_notMem (fun h' ↦ (P.disjoint_arc hj).le_bot ⟨h', h⟩) _
  · simp

private lemma tauLine_of_notMem {θ : ℝ} (h : θ ∉ ⋃ k, P.arc k) : P.tauLine θ = θ := by
  rw [tauLine, Finset.sum_eq_zero, add_zero]
  exact fun k _ ↦ indicator_of_notMem (fun h' ↦ h (mem_iUnion_of_mem k h')) _

private lemma tauLine_tauLine (θ : ℝ) : P.tauLine (P.tauLine θ) = θ := by
  by_cases h : θ ∈ ⋃ k, P.arc k
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [P.tauLine_of_mem hk, P.tauLine_of_mem (P.refl_mem_arc hk), P.refl_pair, P.refl_refl]
  · rw [P.tauLine_of_notMem h, P.tauLine_of_notMem h]

private lemma measurableSet_arc (k : Fin (2 * n)) : MeasurableSet (P.arc k) := measurableSet_Ioo

private lemma measurable_tauLine : Measurable P.tauLine := by
  refine measurable_id.add (Finset.measurable_sum _ fun k _ ↦ ?_)
  refine Measurable.indicator ?_ (P.measurableSet_arc k)
  unfold refl
  fun_prop

private lemma tauLine_mem_turn {θ : ℝ} (h : θ ∈ Ico (P.cut 0) (P.cut 0 + 2 * π)) :
    P.tauLine θ ∈ Ico (P.cut 0) (P.cut 0 + 2 * π) := by
  by_cases h' : θ ∈ ⋃ k, P.arc k
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    rw [P.tauLine_of_mem hk]
    exact Ioo_subset_Ico_self (P.arc_subset _ (P.refl_mem_arc hk))
  · rwa [P.tauLine_of_notMem h']

private lemma measurePreserving_tauLine : MeasurePreserving P.tauLine volume volume := by
  refine ⟨P.measurable_tauLine, ?_⟩
  have hU : MeasurableSet (⋃ k, P.arc k) := MeasurableSet.iUnion P.measurableSet_arc
  have hdec : (volume : Measure ℝ) =
      volume.restrict (⋃ k, P.arc k)ᶜ + ∑ k, volume.restrict (P.arc k) := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion (fun j k h ↦ P.disjoint_arc h)
      P.measurableSet_arc, add_comm, Measure.restrict_add_restrict_compl hU]
  have h0 : (volume.restrict (⋃ k, P.arc k)ᶜ).map P.tauLine =
      volume.restrict (⋃ k, P.arc k)ᶜ := by
    conv_rhs => rw [← Measure.map_id (μ := volume.restrict (⋃ k, P.arc k)ᶜ)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hU.compl] with θ hθ
    exact P.tauLine_of_notMem hθ
  have h1 : ∀ k, (volume.restrict (P.arc k)).map P.tauLine =
      volume.restrict (P.arc (P.pair k)) := by
    intro k
    have hpre : P.refl k ⁻¹' P.arc (P.pair k) = P.arc k := by
      ext θ
      refine ⟨fun h ↦ ?_, P.refl_mem_arc⟩
      have := P.refl_mem_arc h
      rwa [P.pair_pair, P.refl_pair, P.refl_refl] at this
    have hmp : MeasurePreserving (P.refl k) volume volume :=
      Measure.measurePreserving_sub_left volume _
    have := (hmp.restrict_preimage (P.measurableSet_arc (P.pair k))).map_eq
    rw [hpre] at this
    rw [← this]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem (P.measurableSet_arc k)] with θ hθ
    exact P.tauLine_of_mem hθ
  have hsum : (∑ k, volume.restrict (P.arc k)).map P.tauLine =
      ∑ k, volume.restrict (P.arc k) := by
    rw [← Measure.sum_fintype, Measure.map_sum P.measurable_tauLine.aemeasurable,
      Measure.sum_fintype, Measure.sum_fintype]
    simp_rw [h1]
    exact Equiv.sum_comp (Function.Involutive.toPerm P.pair P.pair_pair)
      (fun k ↦ volume.restrict (P.arc k))
  conv_lhs => rw [hdec]
  rw [Measure.map_add _ _ P.measurable_tauLine, h0, hsum, ← hdec]

private lemma measurePreserving_tauLine_turn :
    MeasurePreserving P.tauLine (volume.restrict (Ico (P.cut 0) (P.cut 0 + 2 * π)))
      (volume.restrict (Ico (P.cut 0) (P.cut 0 + 2 * π))) := by
  have hpre : P.tauLine ⁻¹' Ico (P.cut 0) (P.cut 0 + 2 * π) =
      Ico (P.cut 0) (P.cut 0 + 2 * π) := by
    ext θ
    refine ⟨fun h ↦ ?_, P.tauLine_mem_turn⟩
    have := P.tauLine_mem_turn h
    rwa [P.tauLine_tauLine] at this
  have := P.measurePreserving_tauLine.restrict_preimage
    (measurableSet_Ico (a := P.cut 0) (b := P.cut 0 + 2 * π))
  rwa [hpre] at this

/-- The involution `τ` of the circle `ℝ / 2πℤ`. -/
private def tau (x : AddCircle (2 * π)) : AddCircle (2 * π) :=
  (P.tauLine (AddCircle.equivIco (2 * π) (P.cut 0) x) : AddCircle (2 * π))

private lemma tau_coe {θ : ℝ} (h : θ ∈ Ico (P.cut 0) (P.cut 0 + 2 * π)) :
    P.tau θ = (P.tauLine θ : AddCircle (2 * π)) := by
  rw [tau, AddCircle.equivIco_coe_eq h]

private lemma coe_equivIco (x : AddCircle (2 * π)) :
    ((AddCircle.equivIco (2 * π) (P.cut 0) x : ℝ) : AddCircle (2 * π)) = x :=
  (AddCircle.equivIco (2 * π) (P.cut 0)).symm_apply_apply x

private lemma tau_tau (x : AddCircle (2 * π)) : P.tau (P.tau x) = x := by
  have h := (AddCircle.equivIco (2 * π) (P.cut 0) x).property
  conv_rhs => rw [← P.coe_equivIco x]
  rw [tau, tau, AddCircle.equivIco_coe_eq (P.tauLine_mem_turn h)]
  exact congrArg _ (P.tauLine_tauLine _)

private lemma measurable_tau : Measurable P.tau :=
  AddCircle.measurable_mk'.comp (P.measurable_tauLine.comp
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (2 * π) (P.cut 0)).measurable))

private lemma measurePreserving_coe (a : ℝ) :
    MeasurePreserving ((↑) : ℝ → AddCircle (2 * π)) (volume.restrict (Ico a (a + 2 * π)))
      volume := by
  rw [restrict_Ico_eq_restrict_Ioc]
  exact AddCircle.measurePreserving_mk (2 * π) a

private lemma measurePreserving_tau_volume : MeasurePreserving P.tau volume volume := by
  refine ⟨P.measurable_tau, ?_⟩
  have hc := measurePreserving_coe (P.cut 0)
  conv_lhs => rw [← hc.map_eq]
  rw [Measure.map_map P.measurable_tau hc.measurable]
  have : (volume.restrict (Ico (P.cut 0) (P.cut 0 + 2 * π))).map (P.tau ∘ (↑)) =
      (volume.restrict (Ico (P.cut 0) (P.cut 0 + 2 * π))).map ((↑) ∘ P.tauLine) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    exact P.tau_coe hθ
  rw [this]
  exact (hc.comp P.measurePreserving_tauLine_turn).map_eq

private lemma measurePreserving_tau :
    MeasurePreserving P.tau AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  have h := P.measurePreserving_tau_volume.smul_measure (ENNReal.ofReal (2 * π))⁻¹
  rwa [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel
    (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_smul] at h

end NestedPartition

/-! ### Fourier coefficients -/

private lemma fourier_coe_eq_cis (m : ℤ) (θ : ℝ) :
    AddCircle.fourier m (θ : AddCircle (2 * π)) = cis (m * θ) := by
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [AddCircle.fourier_coe_apply, cis]
  congr 1
  push_cast
  field_simp

private lemma fourierCoeff_eq_integral_cis (f : AddCircle (2 * π) → ℂ) (m : ℤ) :
    AddCircle.fourierCoeff f m = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ * cis (-(m * θ)) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral f m 0, zero_add, Complex.real_smul]
  congr 1
  · push_cast
    rw [one_div]
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    change AddCircle.fourier (-m) (θ : AddCircle (2 * π)) * f θ = f θ * cis (-(m * θ))
    rw [fourier_coe_eq_cis, mul_comm]
    push_cast
    rw [neg_mul]

/-- Fubini's theorem on the triangle: integration by parts for a primitive. -/
private lemma integral_primitive_mul {a b : ℝ} (hab : a ≤ b) {ψ e E : ℝ → ℂ}
    (hψ : IntegrableOn ψ (Ioc a b)) (he : Continuous e) (hE : ∀ x, HasDerivAt E (e x) x) :
    ∫ x in a..b, (∫ t in a..x, ψ t) * e x = ∫ t in a..b, ψ t * (E b - E t) := by
  set μ := volume.restrict (Ioc a b) with hμ
  have hint : Integrable (Function.uncurry fun x t ↦ (Iic x).indicator ψ t * e x) (μ.prod μ) := by
    have h1 : Integrable (fun z : ℝ × ℝ ↦ e z.1 * ψ z.2) (μ.prod μ) :=
      (he.integrableOn_Ioc (a := a) (b := b)).mul_prod hψ
    have h2 : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
      measurableSet_le measurable_snd measurable_fst
    refine (h1.indicator h2).congr (Eventually.of_forall fun z ↦ ?_)
    by_cases h : z.2 ≤ z.1
    · simp [Function.uncurry, indicator, h, mul_comm]
    · simp [Function.uncurry, indicator, h]
  have hL : ∀ x ∈ Ioc a b, (∫ t in a..x, ψ t) * e x = ∫ t, (Iic x).indicator ψ t * e x ∂μ := by
    intro x hx
    rw [integral_mul_const, integral_indicator measurableSet_Iic, hμ,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hx.2,
      intervalIntegral.integral_of_le hx.1.le]
  have hR : ∀ t ∈ Ioc a b, ∫ x, (Iic x).indicator ψ t * e x ∂μ = ψ t * (E b - E t) := by
    intro t ht
    have h1 : (fun x ↦ (Iic x).indicator ψ t * e x) =
        (Ici t).indicator fun x ↦ ψ t * e x := by
      funext x
      by_cases h : t ≤ x
      · simp [indicator, h]
      · simp [indicator, h]
    have h2 : (Ici t ∩ Ioc a b : Set ℝ) = Icc t b := by
      ext x
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ht.1.trans_le h.1, h.2⟩⟩
    rw [h1, integral_indicator measurableSet_Ici, hμ, Measure.restrict_restrict measurableSet_Ici,
      h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hE x)
        (he.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← hμ]
  calc ∫ x, (∫ t in a..x, ψ t) * e x ∂μ
      = ∫ x, ∫ t, (Iic x).indicator ψ t * e x ∂μ ∂μ :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hL)
    _ = ∫ t, ∫ x, (Iic x).indicator ψ t * e x ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ t, ψ t * (E b - E t) ∂μ :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hR)

/-! ### The Hilbert spaces -/

/-- The space `ℓ²(ℤ)` of the coefficients. -/
abbrev Seq : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- The space `L²` of the circle. -/
abbrev Circ : Type := Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _)

/-- The product of a bounded sequence and a sequence of `ℓ²` is in `ℓ²`. -/
lemma memℓp_mul {m : ℤ → ℂ} (hm : ∀ k, ‖m k‖ ≤ 1) (a : Seq) :
    Memℓp (fun k ↦ m k * a k) 2 := by
  refine (lp.memℓp a).mono' fun k ↦ ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm k)

/-- The multiplication of a sequence by a bounded sequence. -/
def diag (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) : Seq →L[ℂ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨fun k ↦ m k * a k, memℓp_mul hm a⟩
      map_add' := fun a b ↦ lp.ext (funext fun k ↦ mul_add (m k) (a k) (b k))
      map_smul' := fun c a ↦ lp.ext (funext fun k ↦ mul_left_comm (m k) c (a k)) } 1 fun a ↦ by
    rw [one_mul]
    refine lp.norm_mono two_ne_zero fun k ↦ ?_
    change ‖m k * a k‖ ≤ ‖a k‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm k)

/-- The values of `diag`. -/
lemma diag_apply (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) (a : Seq) (k : ℤ) :
    diag m hm a k = m k * a k := rfl

/-- The weight `|k|^{-1/2}`, with value `0` at `k = 0`. -/
def weight (k : ℤ) : ℂ := ((√|(k : ℝ)|)⁻¹ : ℝ)

/-- The weight is at most `1`. -/
lemma norm_weight_le (k : ℤ) : ‖weight k‖ ≤ 1 := by
  rw [weight, Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_ne k 0 with h | h
  · simp [h]
  · refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    exact_mod_cast Int.one_le_abs h

/-- The sign of an integer has norm at most `1`. -/
lemma norm_sign_le (k : ℤ) : ‖(k.sign : ℂ)‖ ≤ 1 := by
  rcases lt_trichotomy k 0 with h | h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [h]
  · simp [Int.sign_eq_one_of_pos h]

/-- `|k|^{-1/2} |k|^{1/2} = 1` for `k ≠ 0`. -/
lemma weight_mul_sqrt {k : ℤ} (hk : k ≠ 0) : weight k * (√|(k : ℝ)| : ℝ) = 1 := by
  rw [weight, ← ofReal_mul, inv_mul_cancel₀, ofReal_one]
  exact (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 hk))).ne'

/-- The operator `T` of the blueprint: `a ↦ ∑_{k ≠ 0} |k|^{-1/2} a_k e_k`. -/
def synth : Seq →L[ℂ] Circ :=
  (AddCircle.fourierBasis (T := 2 * π)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (diag weight norm_weight_le)

/-- The Fourier coefficients of `synth a`. -/
lemma fourierCoeff_synth (a : Seq) (k : ℤ) :
    AddCircle.fourierCoeff (synth a) k = weight k * a k := by
  rw [← AddCircle.fourierBasis_repr]
  change (AddCircle.fourierBasis (T := 2 * π)).repr
    ((AddCircle.fourierBasis (T := 2 * π)).repr.symm (diag weight norm_weight_le a)) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, diag_apply]

/-- The sign operator `J`. -/
def signOp : Seq →L[ℂ] Seq := diag (fun k ↦ (k.sign : ℂ)) norm_sign_le

private lemma signOp_apply (a : Seq) (k : ℤ) : signOp a k = (k.sign : ℂ) * a k := rfl

/-- `J² = 1` on the sequences with `a 0 = 0`. -/
lemma signOp_signOp {a : Seq} (ha : a 0 = 0) : signOp (signOp a) = a := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [signOp_apply, signOp_apply]
  rcases lt_trichotomy k 0 with h | h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [h, ha]
  · simp [Int.sign_eq_one_of_pos h]

/-- The composition with `τ`. -/
private def compTau {n : ℕ} (P : NestedPartition n) : Circ →ₗᵢ[ℂ] Circ :=
  Lp.compMeasurePreservingₗᵢ ℂ P.tau P.measurePreserving_tau

private lemma coeFn_compTau {n : ℕ} (P : NestedPartition n) (w : Circ) :
    compTau P w =ᵐ[AddCircle.haarAddCircle] w ∘ P.tau :=
  Lp.coeFn_compMeasurePreserving w P.measurePreserving_tau

private lemma compTau_compTau {n : ℕ} (P : NestedPartition n) (w : Circ) :
    compTau P (compTau P w) = w := by
  refine Lp.ext ?_
  have h := P.measurePreserving_tau.quasiMeasurePreserving.ae_eq_comp (coeFn_compTau P w)
  filter_upwards [coeFn_compTau P (compTau P w), h] with x h1 h2
  rw [h1, h2]
  simp only [Function.comp_apply, P.tau_tau]

/-- The space `N` of the sequences whose function is even with respect to `τ`. -/
private def evenSpace {n : ℕ} (P : NestedPartition n) : Submodule ℂ Seq :=
  (innerSL ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Seq)).ker ⊓
    (((compTau P).toContinuousLinearMap.comp synth) - synth).ker

private lemma inner_single_zero (a : Seq) :
    inner ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Seq) a = a 0 := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

private lemma mem_evenSpace {n : ℕ} (P : NestedPartition n) (a : Seq) :
    a ∈ evenSpace P ↔ a 0 = 0 ∧ compTau P (synth a) = synth a := by
  rw [evenSpace, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  change inner ℂ _ a = 0 ∧ compTau P (synth a) - synth a = 0 ↔ _
  rw [inner_single_zero, sub_eq_zero]

/-- The space `J N`. -/
private def signSpace {n : ℕ} (P : NestedPartition n) : Submodule ℂ Seq :=
  (innerSL ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : Seq)).ker ⊓ (evenSpace P).comap signOp.toLinearMap

private lemma mem_signSpace {n : ℕ} (P : NestedPartition n) (a : Seq) :
    a ∈ signSpace P ↔ a 0 = 0 ∧ signOp a ∈ evenSpace P := by
  rw [signSpace, Submodule.mem_inf, LinearMap.mem_ker]
  change inner ℂ _ a = 0 ∧ signOp a ∈ evenSpace P ↔ _
  rw [inner_single_zero]

private lemma isClosed_signSpace {n : ℕ} (P : NestedPartition n) :
    IsClosed (signSpace P : Set Seq) := by
  refine (ContinuousLinearMap.isClosed_ker _).inter (IsClosed.preimage signOp.continuous ?_)
  exact (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

/-! ### The key lemma -/

/-- A function of `L²` of the circle is integrable along every turn. -/
private lemma integrableOn_coe_turn {V : AddCircle (2 * π) → ℂ}
    (hV : MemLp V 2 AddCircle.haarAddCircle) (α : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ V θ) (Ioc α (α + 2 * π)) := by
  have h1 : Integrable V volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact (hV.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top
  exact (AddCircle.measurePreserving_mk (2 * π) α).integrable_comp_of_integrable h1

/-- If `Φ` is a primitive on the circle of a function `V` with mean zero, then
`V̂_k = i k Φ̂_k`. -/
private lemma fourierCoeff_eq_of_primitive {V : AddCircle (2 * π) → ℂ} {α : ℝ}
    (hψ : IntegrableOn (fun θ : ℝ ↦ V θ) (Ioc α (α + 2 * π)))
    (hzero : ∫ θ in α..α + 2 * π, V θ = 0) (Φ : C(AddCircle (2 * π), ℂ))
    (hΦ' : ∀ θ ∈ Icc α (α + 2 * π), Φ θ = ∫ t in α..θ, V t) (k : ℤ) :
    AddCircle.fourierCoeff V k = I * k * AddCircle.fourierCoeff Φ k := by
  have hle : α ≤ α + 2 * π := by linarith [Real.two_pi_pos]
  set ψ : ℝ → ℂ := fun θ ↦ V θ
  set φ : ℝ → ℂ := fun x ↦ ∫ t in α..x, ψ t
  have hψ' : IntervalIntegrable ψ volume α (α + 2 * π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 hψ
  replace hzero : ∫ θ in α..α + 2 * π, ψ θ = 0 := hzero
  have hV0 : ∀ m : ℤ, AddCircle.fourierCoeff V m =
      (1 / (2 * π)) •
        ∫ θ in α..α + 2 * π, ψ θ * AddCircle.fourier (-m) (θ : AddCircle (2 * π)) := by
    intro m
    rw [AddCircle.fourierCoeff_eq_intervalIntegral V m α]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    rw [hV0]
    simp only [neg_zero, AddCircle.fourier_zero, mul_one, hzero, smul_zero, Int.cast_zero, mul_zero,
      zero_mul]
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  set e : ℝ → ℂ := fun x ↦ AddCircle.fourier (-k) (x : AddCircle (2 * π)) with hedef
  have he : Continuous e := (map_continuous _).comp (AddCircle.continuous_mk' _)
  have hE : ∀ x, HasDerivAt (fun y ↦ I / k * e y) (e x) x := by
    intro x
    have := (AddCircle.hasDerivAt_fourier_neg (2 * π) k x).const_mul (I / k)
    refine this.congr_deriv ?_
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    change _ = AddCircle.fourier (-k) (x : AddCircle (2 * π))
    push_cast
    field_simp
    rw [I_sq]
    ring
  have hper : e (α + 2 * π) = e α := by
    simp only [hedef, AddCircle.coe_add_period]
  have hΦk : AddCircle.fourierCoeff Φ k =
      (1 / (2 * π)) • ∫ θ in α..α + 2 * π, φ θ * e θ := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral Φ k α]
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hle] at hθ
    change e θ * Φ θ = φ θ * e θ
    rw [hΦ' θ hθ, mul_comm]
  have hibp : ∫ θ in α..α + 2 * π, φ θ * e θ =
      -(I / k) * ∫ θ in α..α + 2 * π, ψ θ * e θ := by
    rw [integral_primitive_mul hle hψ he hE]
    have h1 : ∀ t, ψ t * (I / k * e (α + 2 * π) - I / k * e t) =
        ψ t * (I / k * e α) - I / k * (ψ t * e t) := by
      intro t
      rw [hper]
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_sub (hψ'.mul_const _)
      ((hψ'.mul_continuousOn he.continuousOn).const_mul _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hzero]
    ring
  rw [hV0, hΦk, hibp, Complex.real_smul, Complex.real_smul]
  field_simp
  rw [I_sq]
  ring

/-- The primitive of a function which is odd with respect to `τ` is an even continuous function
`Φ` on the circle, and `v̂_k = i k Φ̂_k`. -/
private lemma exists_even_primitive {n : ℕ} (P : NestedPartition n) {V : AddCircle (2 * π) → ℂ}
    (hV : MemLp V 2 AddCircle.haarAddCircle) (hodd : ∀ x, V (P.tau x) = -V x) :
    ∃ Φ : C(AddCircle (2 * π), ℂ), (∀ x, Φ (P.tau x) = Φ x) ∧
      ∀ k : ℤ, AddCircle.fourierCoeff V k = I * k * AddCircle.fourierCoeff Φ k := by
  set α := P.cut 0
  have hπ := Real.two_pi_pos
  have hle : α ≤ α + 2 * π := by linarith
  set ψ : ℝ → ℂ := fun θ ↦ V θ
  have hψ : IntegrableOn ψ (Ioc α (α + 2 * π)) := integrableOn_coe_turn hV α
  have hψ' : IntervalIntegrable ψ volume α (α + 2 * π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 hψ
  have hPodd : P.IsOdd ψ := by
    intro k θ hθ
    have hθ' : θ ∈ Ico α (α + 2 * π) := Ioo_subset_Ico_self (P.arc_subset k hθ)
    change V (P.refl k θ : AddCircle (2 * π)) = -V θ
    rw [← P.tauLine_of_mem hθ, ← P.tau_coe hθ', hodd]
  have hzero : ∫ θ in α..α + 2 * π, ψ θ = 0 := P.integral_eq_zero hψ' hPodd
  set φ : ℝ → ℂ := fun x ↦ ∫ t in α..x, ψ t
  have hφα : φ α = 0 := intervalIntegral.integral_same
  have hφcont : ContinuousOn φ (Icc α (α + 2 * π)) := by
    have := intervalIntegral.continuousOn_primitive_interval' hψ' left_mem_uIcc
    rwa [uIcc_of_le hle] at this
  have hΦc : Continuous (AddCircle.liftIco (2 * π) α φ) :=
    AddCircle.liftIco_continuous (by rw [hφα]; exact hzero.symm) hφcont
  set Φ : C(AddCircle (2 * π), ℂ) := ⟨_, hΦc⟩
  have hΦ : ∀ θ ∈ Ico α (α + 2 * π), Φ θ = φ θ := fun θ hθ ↦ by
    change AddCircle.liftIco (2 * π) α φ θ = φ θ
    exact AddCircle.liftIco_coe_apply hθ
  have hΦ' : ∀ θ ∈ Icc α (α + 2 * π), Φ θ = φ θ := by
    intro θ hθ
    rcases hθ.2.eq_or_lt with h | h
    · rw [h, AddCircle.coe_add_period, hΦ α (left_mem_Ico.2 (by linarith)), hφα]
      exact hzero.symm
    · exact hΦ θ ⟨hθ.1, h⟩
  refine ⟨Φ, fun x ↦ ?_, fourierCoeff_eq_of_primitive hψ hzero Φ hΦ'⟩
  have hθ := (AddCircle.equivIco (2 * π) α x).property
  set θ : ℝ := (AddCircle.equivIco (2 * π) α x : ℝ)
  have hx : (θ : AddCircle (2 * π)) = x := P.coe_equivIco x
  rw [← hx, P.tau_coe hθ, hΦ _ (P.tauLine_mem_turn hθ), hΦ _ hθ]
  by_cases h : θ ∈ ⋃ j, P.arc j
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [P.tauLine_of_mem hj]
    exact P.integral_refl hψ' hPodd j hj
  · rw [P.tauLine_of_notMem h]

/-- The sequence `b_k = |k|^{1/2} Φ̂_k` of an even continuous function `Φ` belongs to `N`, when
`(k Φ̂_k)` is square summable. -/
private lemma exists_mem_evenSpace {n : ℕ} (P : NestedPartition n) (Φ : C(AddCircle (2 * π), ℂ))
    (hΦeven : ∀ x, Φ (P.tau x) = Φ x)
    (hmem : Memℓp (fun k : ℤ ↦ I * k * AddCircle.fourierCoeff Φ k) 2) :
    ∃ b ∈ evenSpace P, b 0 = 0 ∧
      ∀ k : ℤ, b k = (√|(k : ℝ)| : ℝ) * AddCircle.fourierCoeff Φ k := by
  set bf : ℤ → ℂ := fun k ↦ (√|(k : ℝ)| : ℝ) * AddCircle.fourierCoeff Φ k with hbf
  have hb : Memℓp bf 2 := by
    refine hmem.mono' fun k ↦ ?_
    rcases eq_or_ne k 0 with hk | hk
    · simp [hbf, hk]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2 : √|(k : ℝ)| ≤ |(k : ℝ)| :=
      (Real.sqrt_le_left (abs_nonneg _)).2 (le_self_pow₀ h1 two_ne_zero)
    simp only [hbf, norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_intCast,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  set b : Seq := ⟨bf, hb⟩
  have hb0 : b 0 = 0 := by
    change bf 0 = 0
    simp [hbf]
  set ΦL : Circ := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ Φ with hΦL
  set one : Circ := AddCircle.fourierBasis (T := 2 * π) 0 with hone
  have hsynth : synth b = ΦL - AddCircle.fourierCoeff Φ 0 • one := by
    refine (AddCircle.fourierBasis (T := 2 * π)).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [AddCircle.fourierBasis_repr, fourierCoeff_synth, map_sub, map_smul,
      lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, AddCircle.fourierBasis_repr, hone, HilbertBasis.repr_self, hΦL,
      AddCircle.fourierCoeff_toLp]
    change weight k * bf k = _
    rcases eq_or_ne k 0 with hk | hk
    · simp [hbf, hk]
    rw [lp.single_apply_ne _ _ _ hk, smul_zero, sub_zero, hbf, ← mul_assoc, weight_mul_sqrt hk,
      one_mul]
  have hΦτ : compTau P ΦL = ΦL := by
    refine Lp.ext ?_
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle Φ
    have h2 := P.measurePreserving_tau.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [coeFn_compTau P ΦL, h1, h2] with x h3 h4 h5
    rw [h3, hΦL, h5, h4]
    exact hΦeven x
  have honeτ : compTau P one = one := by
    refine Lp.ext ?_
    have h1 : one =ᵐ[AddCircle.haarAddCircle] fun _ ↦ (1 : ℂ) := by
      rw [hone, AddCircle.coe_fourierBasis]
      filter_upwards [AddCircle.coeFn_fourierLp (T := 2 * π) 2 0] with x hx
      rw [hx, AddCircle.fourier_zero]
    have h2 := P.measurePreserving_tau.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [coeFn_compTau P one, h1, h2] with x h3 h4 h5
    rw [h3, h5, h4]
    rfl
  have hbN : b ∈ evenSpace P := by
    rw [mem_evenSpace]
    refine ⟨hb0, ?_⟩
    rw [hsynth, map_sub, map_smul, hΦτ, honeτ]
  exact ⟨b, hbN, hb0, fun _ ↦ rfl⟩

/-- The identity `⟨J b, a⟩ = i ⟨v, T a⟩`, where `v̂_k = i k Φ̂_k` and `b_k = |k|^{1/2} Φ̂_k`. -/
private lemma inner_signOp_eq {a b : Seq} (ha0 : a 0 = 0) {v w : Circ} (hw : w = synth a)
    {c : ℤ → ℂ} (hv : ∀ k, AddCircle.fourierCoeff v k = I * k * c k)
    (hb : ∀ k : ℤ, b k = (√|(k : ℝ)| : ℝ) * c k) :
    inner ℂ (signOp b) a = I * inner ℂ v w := by
  have hsqrt : ∀ k : ℤ, ((√|(k : ℝ)| : ℝ) : ℂ) * (√|(k : ℝ)| : ℝ) = |(k : ℝ)| := fun k ↦ by
    rw [← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
  have hterm : ∀ k, inner ℂ (signOp b k) (a k) =
      I * inner ℂ ((AddCircle.fourierBasis (T := 2 * π)).repr v k)
        ((AddCircle.fourierBasis (T := 2 * π)).repr w k) := by
    intro k
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr, hw, fourierCoeff_synth, hv,
      signOp_apply, hb]
    rcases eq_or_ne k 0 with hk | hk
    · simp [hk, ha0]
    have hak : a k = (√|(k : ℝ)| : ℝ) * (weight k * a k) := by
      rw [← mul_assoc, mul_comm _ (weight k), weight_mul_sqrt hk, one_mul]
    have hsign : (k.sign : ℂ) * |(k : ℝ)| = k := by
      rw [← Int.cast_abs, ofReal_intCast, ← Int.cast_mul, Int.sign_mul_abs]
    simp only [RCLike.inner_apply, map_mul, conj_I, conj_ofReal, map_intCast]
    conv_lhs => rw [hak]
    linear_combination (weight k * a k * (starRingEnd ℂ) (c k)) *
      ((k.sign : ℂ) * hsqrt k + hsign) +
      (k : ℂ) * (weight k * a k * (starRingEnd ℂ) (c k)) * I_sq
  rw [lp.inner_eq_tsum]
  simp_rw [hterm]
  rw [tsum_mul_left, ← lp.inner_eq_tsum, LinearIsometryEquiv.inner_map_map]

/-- **The key lemma**: a sequence with `a_0 = 0` which is orthogonal to `J N` is in `N`. -/
private lemma mem_evenSpace_of_mem_orthogonal {n : ℕ} (P : NestedPartition n) {a : Seq}
    (ha0 : a 0 = 0) (ha : a ∈ (signSpace P)ᗮ) : a ∈ evenSpace P := by
  set w : Circ := synth a with hw
  set v : Circ := w - compTau P w with hv
  set V : AddCircle (2 * π) → ℂ := fun x ↦ w x - w (P.tau x) with hVdef
  have hVv : V =ᵐ[AddCircle.haarAddCircle] v := by
    filter_upwards [Lp.coeFn_sub w (compTau P w), coeFn_compTau P w] with x h1 h2
    rw [hv, h1, Pi.sub_apply, h2]
    rfl
  have hV : MemLp V 2 AddCircle.haarAddCircle := (Lp.memLp v).ae_eq hVv.symm
  have hodd : ∀ x, V (P.tau x) = -V x := fun x ↦ by
    simp only [hVdef, P.tau_tau, neg_sub]
  obtain ⟨Φ, hΦeven, hΦ⟩ := exists_even_primitive P hV hodd
  have hvk : ∀ k, AddCircle.fourierCoeff v k = I * k * AddCircle.fourierCoeff Φ k := fun k ↦ by
    rw [← AddCircle.fourierCoeff_congr_ae hVv, hΦ]
  have hmem : Memℓp (fun k : ℤ ↦ I * k * AddCircle.fourierCoeff Φ k) 2 := by
    have := lp.memℓp ((AddCircle.fourierBasis (T := 2 * π)).repr v)
    simpa only [funext (AddCircle.fourierBasis_repr v), funext hvk] using this
  obtain ⟨b, hbN, hb0, hb⟩ := exists_mem_evenSpace P Φ hΦeven hmem
  have horth : inner ℂ (signOp b) a = (0 : ℂ) := by
    refine Submodule.inner_right_of_mem_orthogonal ((mem_signSpace P _).2 ⟨?_, ?_⟩) ha
    · rw [signOp_apply, hb0, mul_zero]
    · rwa [signOp_signOp hb0]
  have hvw : inner ℂ v w = (0 : ℂ) := by
    rw [inner_signOp_eq ha0 hw hvk hb] at horth
    exact (mul_eq_zero.1 horth).resolve_left I_ne_zero
  have hvw' : inner ℂ v (compTau P w) = (0 : ℂ) := by
    have h1 : compTau P v = -v := by
      rw [hv, map_sub, compTau_compTau, neg_sub]
    rw [← (compTau P).inner_map_map, h1, compTau_compTau, inner_neg_left, hvw, neg_zero]
  have hv0 : v = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    nth_rewrite 2 [hv]
    rw [inner_sub_right, hvw, hvw', sub_zero]
  rw [mem_evenSpace]
  exact ⟨ha0, (sub_eq_zero.1 hv0).symm⟩

/-- The solution of the linear problem, as a sequence. -/
private lemma exists_evenSpace_neg {n : ℕ} (P : NestedPartition n) :
    ∃ x ∈ evenSpace P, ∀ k < 0, x k = if k = -1 then 1 else 0 := by
  set ε : Seq := lp.single 2 (-1 : ℤ) (1 : ℂ) with hε
  have : CompleteSpace (signSpace P) := (isClosed_signSpace P).completeSpace_coe
  obtain ⟨p, hp, u, hu, hpu⟩ := (signSpace P).exists_add_mem_mem_orthogonal ε
  rw [mem_signSpace] at hp
  have hεk : ∀ k, ε k = if k = -1 then 1 else 0 := fun k ↦ by
    rw [hε, lp.single_apply, Pi.single_apply]
  have hsum : ∀ k, ε k = p k + u k := fun k ↦ by
    rw [hpu, lp.coeFn_add, Pi.add_apply]
  have hu0 : u 0 = 0 := by
    have := hsum 0
    rw [hεk, ite_eq_right (by decide), hp.1, zero_add] at this
    exact this.symm
  refine ⟨u - signOp p, Submodule.sub_mem _ (mem_evenSpace_of_mem_orthogonal P hu0 hu) hp.2,
    fun k hk ↦ ?_⟩
  rw [lp.coeFn_sub, Pi.sub_apply, signOp_apply, Int.sign_eq_neg_one_of_neg hk, ← hεk, hsum]
  push_cast
  ring

/-- **The welding problem on the circle.** For every nested partition there is a square integrable
function with Fourier series `e^{-iθ} + ∑_{m ≥ 0} a_m e^{imθ}`, `∑ m |a_m|² < ∞`, even with respect
to the involution. -/
theorem exists_boundary_function {n : ℕ} (P : NestedPartition n) :
    ∃ (w : ℝ → ℂ) (a : ℕ → ℂ), HasBoundaryCoeff w 1 a ∧ Summable (fun m : ℕ ↦ m * ‖a m‖ ^ 2) ∧
      ∀ k, ∀ᵐ θ, θ ∈ P.arc k → w (P.refl k θ) = w θ := by
  obtain ⟨x, hx, hneg⟩ := exists_evenSpace_neg P
  rw [mem_evenSpace] at hx
  set f : Circ := synth x with hf
  have hcoeff : ∀ k : ℤ, (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ * cis (-(k * θ)) =
      weight k * x k := fun k ↦ by
    rw [← fourierCoeff_eq_integral_cis, hf, fourierCoeff_synth]
  have hweight : weight (-1) = 1 := by simp [weight]
  refine ⟨fun θ ↦ f θ, fun m ↦ weight m * x m, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, fun k ↦ ?_⟩
  · intro θ
    change f ((θ + 2 * π : ℝ) : AddCircle (2 * π)) = f θ
    rw [AddCircle.coe_add_period]
  · have h1 : MemLp f 2 volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
    have h2 := AddCircle.measurePreserving_mk (2 * π) 0
    rw [zero_add] at h2
    exact h1.comp_measurePreserving h2
  · exact fun m ↦ hcoeff m
  · have h := hcoeff (-1)
    rw [hweight, one_mul, hneg (-1) (by decide), ite_eq_left rfl] at h
    simpa using h
  · intro m hm
    have h := hcoeff (-m)
    rw [hneg (-m) (by lia), ite_eq_right (by lia), mul_zero, mul_eq_zero] at h
    have h' := h.resolve_left (inv_ne_zero (by simp [Real.pi_ne_zero]))
    simpa using h'
  · have hs : Summable fun k : ℤ ↦ ‖x k‖ ^ 2 := by
      have := (lp.memℓp x).summable (p := 2) (by norm_num)
      simpa using this
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (hs.comp_injective Nat.cast_injective)
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    have hm : (0 : ℝ) < m := by exact_mod_cast h
    rw [Function.comp_apply, norm_mul, mul_pow, weight, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (abs_nonneg _),
      Int.cast_natCast, Nat.abs_cast, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  · have h1 : ∀ᵐ y ∂AddCircle.haarAddCircle, f (P.tau y) = f y := by
      filter_upwards [coeFn_compTau P f] with y hy
      rw [← Function.comp_apply (f := f), ← hy, hx.2]
    have h2 : ∀ᵐ y : AddCircle (2 * π), f (P.tau y) = f y := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.ae_smul_measure h1 _
    have h3 := (NestedPartition.measurePreserving_coe (P.cut 0)).quasiMeasurePreserving.ae h2
    rw [ae_restrict_iff' measurableSet_Ico] at h3
    filter_upwards [h3] with θ hθ hk
    have hθ' : θ ∈ Ico (P.cut 0) (P.cut 0 + 2 * π) := Ioo_subset_Ico_self (P.arc_subset k hk)
    have := hθ hθ'
    rwa [P.tau_coe hθ', P.tauLine_of_mem hk] at this

end PolyaTchebotarev
