/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.LocalModel
public import PolyaTchebotarev.Extremal.Crossing
public import PolyaTchebotarev.Welding.Univalence

/-!
# The partition of an extremal continuum

From the differential equation to the nested partition: the cut points are the points of the circle
that are sent to `E` or to the zeros of `P`.

See `blueprint/M15_Extraction.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The partition of a solution of the differential equation.** -/
theorem IsGoluzinMap.exists_partition {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0})) :
    ∃ (n : ℕ) (Q : NestedPartition n), IsExteriorWelding Q F c ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ((∃ k, ζ = Q.node k) ↔ F ζ ∈ E ∨ P.IsRoot (F ζ))) ∧
      ∀ ζ ∈ Q.leafPoints, F ζ ∈ E ∧ ¬ P.IsRoot (F ζ) := by
  sorry


end PolyaTchebotarev
