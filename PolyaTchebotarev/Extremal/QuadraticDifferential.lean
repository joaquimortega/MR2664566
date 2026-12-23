/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Univalence
public import TauCeti.Analysis.Complex.LocalNormalForm

/-!
# The quadratic differential of a welding

The function `q` with `q (F z) (z F' z)² = 1` extends holomorphically to the whole plane without
the images of the leaves.

See `blueprint/M16_QuadraticDifferential.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The quadratic differential of an exterior welding.** -/
theorem IsExteriorWelding.exists_quadraticDifferential {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ}
    {c : ℂ} (h : IsExteriorWelding P F c) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (F '' P.leafPoints)ᶜ ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, q (F z) * (z * deriv F z) ^ 2 = 1 := by
  sorry


end PolyaTchebotarev
