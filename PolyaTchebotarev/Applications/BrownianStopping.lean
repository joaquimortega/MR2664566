/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs

/-!
# Optional stopping for planar Brownian motion

The first exit from a bounded open set before the time `t`, for bounded harmonic functions and for
the second moment. The method (dyadic grids) is the one of `UnavoidableBalls/Brownian.lean`, in the
formalization of the paper MR2297888 by the same author.

See `blueprint/M25_ExitTime.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **Optional stopping** at the first exit from `D`, or at the time `t`. -/
theorem IsPlanarBrownianMotion.exists_stopping {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ}
    (hD : IsOpen D) (hbd : Bornology.IsBounded D) {z : ℂ} (hz : z ∈ D) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧
      (∀ᵐ ω ∂P, (S ω : ℝ≥0∞) = min (exitTime B z D ω) t) ∧
      (∀ f : ℂ → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) → InnerProductSpace.HarmonicOnNhd f D →
        ∫ ω, f (z + B (S ω) ω) ∂P = f z) ∧
      ∫⁻ ω, ‖B (S ω) ω‖ₑ ^ 2 ∂P = 2 * ∫⁻ ω, (S ω : ℝ≥0∞) ∂P := by
  sorry

/-- The exit time is measurable. -/
theorem IsPlanarBrownianMotion.aemeasurable_exitTime {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ}
    (hD : IsOpen D) (z : ℂ) : AEMeasurable (exitTime B z D) P := by
  sorry

end PolyaTchebotarev
