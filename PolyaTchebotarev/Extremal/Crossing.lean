/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Partition
public import PolyaTchebotarev.Capacity.Exterior
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Two pairs do not cross

The identifications of the boundary values of a conformal map do not cross, by the Jordan curve
theorem.

See `blueprint/M14_NonCrossing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The pairs are nested.** -/
theorem IsExteriorMap.not_crossing {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (hsphere : F '' sphere 0 1 = omitted F)
    (hint : interior (omitted F) = ∅) {θ₁ θ₂ φ₁ φ₂ : ℝ} (h₁ : θ₁ < θ₂) (h₂ : θ₂ < φ₁)
    (h₃ : φ₁ < φ₂) (h₄ : φ₂ < θ₁ + 2 * π) (h0 : (0 : ℂ) ∉ segment ℝ (cis θ₁) (cis φ₁))
    (heq₁ : F (cis θ₁) = F (cis φ₁)) (heq₂ : F (cis θ₂) = F (cis φ₂)) :
    F (cis θ₁) = F (cis θ₂) := by
  sorry


end PolyaTchebotarev
