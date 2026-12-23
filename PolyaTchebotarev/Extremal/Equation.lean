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
theorem IsGoluzinMap.inv_equation {E : Finset ℂ} {P : ℂ[X]} {f : ℂ → ℂ} {c : ℂ}
    (hf : IsAdmissibleMap E f)
    (h : IsGoluzinMap (insert 0 (E.image Inv.inv)) P (fun z ↦ (f z)⁻¹) c) :
    ∃ B : Multiset ℂ, B.card + P.rootMultiplicity 0 = E.card - 1 ∧ (0 : ℂ) ∉ B ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
        (z * deriv f z / f z) ^ 2 * (B.map fun b ↦ f z - b).prod =
          (B.map fun b ↦ -b).prod / (∏ a ∈ E, -a) * ∏ a ∈ E, (f z - a) := by
  sorry

/-- Once the derivative at the origin is fixed, the differential equation has only one analytic
solution. -/
theorem eqOn_of_differentialEquation_aux {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hd : deriv f 0 = deriv g 0) (hd0 : deriv f 0 ≠ 0)
    (hfe : ∀ z ∈ ball (0 : ℂ) 1, (z * deriv f z) ^ 2 * (B.map fun b ↦ f z - b).prod *
      (A.map fun a ↦ -a).prod = (B.map fun b ↦ -b).prod * f z ^ 2 * (A.map fun a ↦ f z - a).prod)
    (hge : ∀ z ∈ ball (0 : ℂ) 1, (z * deriv g z) ^ 2 * (B.map fun b ↦ g z - b).prod *
      (A.map fun a ↦ -a).prod = (B.map fun b ↦ -b).prod * g z ^ 2 * (A.map fun a ↦ g z - a).prod) :
    EqOn f g (ball 0 1) := by
  sorry

end PolyaTchebotarev
