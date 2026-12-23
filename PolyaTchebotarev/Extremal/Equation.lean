/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev

/-!
# The equation of Problem 2

The differential equation (4.1), from Goluzin's equation by the change of variable `w ↦ 1 / w`.

See `blueprint/M20_Equation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The change of variable in the differential equation. -/
theorem IsGoluzinMap.inv_equation {E : Finset ℂ} (h0 : (0 : ℂ) ∉ E) {P : ℂ[X]} {f : ℂ → ℂ} {c : ℂ}
    (hf : IsAdmissibleMap E f)
    (h : IsGoluzinMap (insert 0 (E.image Inv.inv)) P (fun z ↦ (f z)⁻¹) c) :
    ∃ B : Multiset ℂ, B.card + P.rootMultiplicity 0 = E.card - 1 ∧ (0 : ℂ) ∉ B ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
        (z * deriv f z / f z) ^ 2 * (B.map fun b ↦ f z - b).prod =
          (B.map fun b ↦ -b).prod / (∏ a ∈ E, -a) * ∏ a ∈ E, (f z - a) := by
  sorry


end PolyaTchebotarev
