/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.QuadraticDifferential
public import PolyaTchebotarev.Capacity.Problems
public import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Weldings are extremal

Comparison of areas in the metric `|q| |dw|²`: an exterior welding has the smallest residue among
the exterior maps that omit the images of its leaves, and it is the only one up to rotations.

See `blueprint/M17_LengthArea.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **Weldings are extremal.** -/
theorem IsExteriorWelding.norm_le {n : ℕ} {P : NestedPartition n} {F G : ℂ → ℂ} {c d : ℂ}
    (hF : IsExteriorWelding P F c) (hG : IsExteriorMap G d)
    (hleaf : F '' P.leafPoints ⊆ omitted G) : ‖c‖ ≤ ‖d‖ := by
  sorry

/-- **Uniqueness of the extremal map.** -/
theorem IsExteriorWelding.exists_rotation_of_norm_eq {n : ℕ} {P : NestedPartition n} {F G : ℂ → ℂ}
    {c d : ℂ} (hF : IsExteriorWelding P F c) (hG : IsExteriorMap G d)
    (hleaf : F '' P.leafPoints ⊆ omitted G) (heq : ‖d‖ = ‖c‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = F (u * z) := by
  sorry


end PolyaTchebotarev
