/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Partition

/-!
# Bi-Lipschitz involutions of the circle that reverse the orientation

`IsFold σ L`: `σ : ℝ → ℝ` is the lift, on arguments, of an involution of the unit circle that
reverses the orientation and is Lipschitz with constant `L` (so it is bi-Lipschitz). It has two
fixed points on the circle, and it folds the circle onto an arc.

The composition with `σ` preserves the periodic functions of `L²` of the circle
(`IsFold.memLp_comp`).

* `circleCoeff u n`: the Fourier coefficients of a function of the argument.
* `polarMap z₀ a z = 1 / (z - z₀) + ∑ a_m z^m`: functions in the disc with a simple pole at `z₀`.
* `HasPolarCoeff w z₀ a`: `w` is square integrable on the circle and has the Fourier coefficients of
  the boundary values of `polarMap z₀ a`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `σ` is the lift of a Lipschitz involution of the circle that reverses the orientation. -/
structure IsFold (σ : ℝ → ℝ) (L : ℝ≥0) : Prop where
  lipschitz : LipschitzWith L σ
  antitone : Antitone σ
  add_two_pi : ∀ x, σ (x + 2 * π) = σ x - 2 * π
  involutive : ∀ x, σ (σ x) = x

/-- The Fourier coefficient of index `n` of a function of the argument. -/
def circleCoeff (u : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, u θ * cis (-(n * θ))

/-- `1 / (z - z₀) + ∑ a_m z^m`. -/
def polarMap (z₀ : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ := (z - z₀)⁻¹ + ∑' m : ℕ, a m * z ^ m

/-- `w`, a function of the argument, is square integrable on the circle and has the Fourier series
`∑_{n ≥ 0} z₀^n e^{-i(n+1)θ} + ∑_{m ≥ 0} a_m e^{imθ}` of the function `polarMap z₀ a`. -/
structure HasPolarCoeff (w : ℝ → ℂ) (z₀ : ℂ) (a : ℕ → ℂ) : Prop where
  periodic : Function.Periodic w (2 * π)
  memLp : MemLp w 2 (volume.restrict (Ioc 0 (2 * π)))
  coeff_nat : ∀ m : ℕ, circleCoeff w m = a m
  coeff_neg : ∀ n : ℕ, circleCoeff w (-(n + 1)) = z₀ ^ n

/-- A periodic function that is measurable on one period is measurable. -/
lemma aestronglyMeasurable_of_periodic {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    (hp : Function.Periodic u (2 * π))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc 0 (2 * π)))) :
    AEStronglyMeasurable u volume := by
  have hU : ⋃ k : ℤ, Ioc (k • (2 * π)) ((k + 1) • (2 * π)) = univ :=
    iUnion_Ioc_zsmul Real.two_pi_pos
  rw [← Measure.restrict_univ (μ := volume), ← hU, aestronglyMeasurable_iUnion_iff]
  intro k
  have hm : MeasurePreserving (fun θ : ℝ ↦ θ - k • (2 * π))
      (volume.restrict (Ioc (k • (2 * π)) ((k + 1) • (2 * π))))
      (volume.restrict (Ioc 0 (2 * π))) := by
    have h := (measurePreserving_sub_right volume (k • (2 * π))).restrict_preimage
      (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * π))
    have e : (fun θ : ℝ ↦ θ - k • (2 * π)) ⁻¹' Ioc 0 (2 * π)
        = Ioc (k • (2 * π)) ((k + 1) • (2 * π)) := by
      rw [preimage_sub_const_Ioc, zero_add, add_smul, one_smul, add_comm]
    rwa [e] at h
  refine (hu.comp_measurePreserving hm).congr (Eventually.of_forall fun θ ↦ ?_)
  exact hp.sub_zsmul_eq k

namespace IsFold

variable {σ : ℝ → ℝ} {L : ℝ≥0}

/-- A fold is continuous. -/
lemma continuous (h : IsFold σ L) : Continuous σ := h.lipschitz.continuous

/-- A fold is a bijection of the line. -/
lemma bijective (h : IsFold σ L) : Function.Bijective σ :=
  (show Function.Involutive σ from h.involutive).bijective

/-- A fold is strictly decreasing. -/
lemma strictAnti (h : IsFold σ L) : StrictAnti σ :=
  h.antitone.strictAnti_of_injective h.bijective.1

/-- The image of the Lebesgue measure by `σ` is at most `L` times the Lebesgue measure. -/
private lemma map_volume_le (h : IsFold σ L) :
    Measure.map σ volume ≤ (L : ℝ≥0∞) • volume := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hpre : σ ⁻¹' s = σ '' s :=
    (congrFun (Set.image_eq_preimage_of_inverse h.involutive h.involutive) s).symm
  rw [Measure.map_apply h.continuous.measurable hs, hpre, smul_apply, smul_eq_mul,
    ← hausdorffMeasure_real]
  simpa using h.lipschitz.hausdorffMeasure_image_le zero_le_one s

/-- `σ` changes the integrals at most by the factor `L`. -/
lemma lintegral_comp_le (h : IsFold σ L) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (σ x) ≤ L * ∫⁻ x, f x := by
  rw [← lintegral_map hf h.continuous.measurable, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' h.map_volume_le le_rfl

/-- Null sets are preserved by `σ`. -/
lemma ae_comp (h : IsFold σ L) {p : ℝ → Prop} (hp : ∀ᵐ x, p x) : ∀ᵐ x, p (σ x) :=
  ae_of_ae_map h.continuous.measurable.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul h.map_volume_le).ae_le hp)

/-- The composition of a `2π`-periodic function with `σ` is `2π`-periodic. -/
lemma periodic_comp {E : Type*} (h : IsFold σ L) {u : ℝ → E}
    (hp : Function.Periodic u (2 * π)) : Function.Periodic (u ∘ σ) (2 * π) := fun x ↦ by
  rw [Function.comp_apply, h.add_two_pi, hp.sub_eq, Function.comp_apply]

/-- On one period `σ` changes the integrals of periodic functions at most by the factor `L`. -/
lemma lintegral_turn_comp_le (h : IsFold σ L) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f)
    (hper : Function.Periodic f (2 * π)) :
    ∫⁻ θ in Ioc 0 (2 * π), f (σ θ) ≤ L * ∫⁻ θ in Ioc 0 (2 * π), f θ := by
  set S : Set ℝ := Ico (σ 0 - 2 * π) (σ 0)
  have hσ : σ (2 * π) = σ 0 - 2 * π := by rw [← h.add_two_pi, zero_add]
  have h1 : ∫⁻ θ in Ioc 0 (2 * π), f (σ θ) ≤ ∫⁻ θ, S.indicator f (σ θ) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Ioc 0 (2 * π)
    · have hmem : σ x ∈ S := ⟨hσ ▸ h.antitone hx.2, h.strictAnti hx.1⟩
      rw [indicator_of_mem hx, indicator_of_mem hmem]
    · rw [indicator_of_notMem hx]
      exact zero_le
  have h2 : ∫⁻ x in S, f x = ∫⁻ x in Ioc 0 (2 * π), f x := by
    have h3 := (isAddFundamentalDomain_Ioc Real.two_pi_pos (σ 0 - 2 * π)).setLIntegral_eq
      (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) f
      fun g x ↦ hper.map_vadd_zmultiples g x
    rw [sub_add_cancel, zero_add] at h3
    rw [← h3]
    exact setLIntegral_congr Ico_ae_eq_Ioc
  have hg : AEMeasurable (S.indicator f) := hf.indicator measurableSet_Ico
  refine h1.trans ?_
  rw [← h2, ← lintegral_indicator measurableSet_Ico, lintegral_congr_ae (h.ae_comp hg.ae_eq_mk),
    lintegral_congr_ae hg.ae_eq_mk]
  exact h.lintegral_comp_le _ hg.measurable_mk

/-- On one period, `σ` changes the square of the `L²` norm at most by the factor `L`. -/
lemma lintegral_eNorm_sq_comp_le {E : Type*} [NormedAddCommGroup E] (h : IsFold σ L) {u : ℝ → E}
    (hp : Function.Periodic u (2 * π))
    (hu : AEStronglyMeasurable u (volume.restrict (Ioc 0 (2 * π)))) :
    ∫⁻ θ in Ioc 0 (2 * π), ‖u (σ θ)‖ₑ ^ 2 ≤ L * ∫⁻ θ in Ioc 0 (2 * π), ‖u θ‖ₑ ^ 2 :=
  h.lintegral_turn_comp_le (f := fun θ ↦ ‖u θ‖ₑ ^ 2)
    ((aestronglyMeasurable_of_periodic hp hu).eNorm.pow_const 2) fun x ↦ by simp only [hp x]

/-- The composition with `σ` preserves the periodic functions of `L²`. -/
lemma memLp_comp {E : Type*} [NormedAddCommGroup E] (h : IsFold σ L) {u : ℝ → E}
    (hp : Function.Periodic u (2 * π)) (hu : MemLp u 2 (volume.restrict (Ioc 0 (2 * π)))) :
    MemLp (fun θ ↦ u (σ θ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
  have hu' := aestronglyMeasurable_of_periodic hp hu.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun θ ↦ u (σ θ)) (volume.restrict (Ioc 0 (2 * π))) := by
    refine (hu'.stronglyMeasurable_mk.comp_measurable
      h.continuous.measurable).aestronglyMeasurable.congr (ae_restrict_of_ae ?_)
    filter_upwards [h.ae_comp hu'.ae_eq_mk] with x hx
    exact hx.symm
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm]
  have hfin := hu.eLpNorm_lt_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable] at hfin
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hfin ⊢
  exact (h.lintegral_eNorm_sq_comp_le hp hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)

end IsFold

end PolyaTchebotarev
