/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.BrownianStopping

/-!
# The expected exit time of Brownian motion

Lemma 5.3. The exit point of a smaller domain is studied with the mean value property of harmonic
functions and with the function `|w|² - 2 t`, without stochastic integrals.

See `blueprint/M25_ExitTime.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The exit point** of a bounded domain. -/
theorem IsPlanarBrownianMotion.exists_exitPoint {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D U : Set ℂ}
    (hD : IsOpen D) (hbd : Bornology.IsBounded D) (hU : IsOpen U) (hcl : closure D ⊆ U) {z : ℂ}
    (hz : z ∈ D) :
    ∃ X : Ω → ℂ, AEMeasurable X P ∧ (∀ᵐ ω ∂P, X ω ∈ frontier D) ∧
      (∀ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f U → ∫ ω, f (X ω) ∂P = f z) ∧
      ∫⁻ ω, exitTime B z D ω ∂P = 2⁻¹ * ∫⁻ ω, ‖X ω - z‖ₑ ^ 2 ∂P := by
  sorry

/-- The exit times of an increasing exhaustion. -/
theorem IsPlanarBrownianMotion.lintegral_exitTime_iUnion {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : ℕ → Set ℂ}
    (hD : ∀ k, IsOpen (D k)) (hcl : ∀ k, IsCompact (closure (D k)))
    (hmono : ∀ k, closure (D k) ⊆ D (k + 1)) {z : ℂ} (hz : z ∈ D 0) :
    ∫⁻ ω, exitTime B z (⋃ k, D k) ω ∂P = ⨆ k, ∫⁻ ω, exitTime B z (D k) ω ∂P := by
  sorry

/-- Lemma 5.3 in the image of a smaller disc. -/
theorem IsPlanarBrownianMotion.lintegral_exitTime_ball {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hinj : InjOn F (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ ω, exitTime B (F 0) (F '' ball 0 r) ω ∂P =
      2⁻¹ * ∑' n : ℕ, ENNReal.ofReal
        (‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ ^ 2 * r ^ (2 * (n + 1))) := by
  sorry

/-- The expected exit time from a disc. -/
theorem lintegral_exitTime_ball_eq_aux {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ}
    {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫⁻ ω, exitTime B z (ball 0 R) ω ∂P = ENNReal.ofReal ((R ^ 2 - ‖z‖ ^ 2) / 2) := by
  sorry

end PolyaTchebotarev
