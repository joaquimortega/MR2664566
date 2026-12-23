/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Variation

/-!
# Goluzin's differential equation

The exterior map of an extremal continuum satisfies the differential equation of Theorem 1.2, and
the extremal continuum has no interior points.

See `blueprint/M11_Goluzin.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The exterior map `F` satisfies the differential equation of Theorem 1.2 for the points of `E`
and the polynomial `P = ∏ (X - b)`; the omitted set contains `E` and has no interior points. -/
structure IsGoluzinMap (E : Finset ℂ) (P : ℂ[X]) (F : ℂ → ℂ) (c : ℂ) : Prop extends
    IsExteriorMap F c where
  two_le : 2 ≤ E.card
  monic : P.Monic
  natDegree : P.natDegree = E.card - 2
  subset : ↑E ⊆ omitted F
  ode : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∏ a ∈ E, (F z - a) = P.eval (F z) * (z * deriv F z) ^ 2
  interior_eq : interior (omitted F) = ∅

/-- **Goluzin's theorem**: the differential equation for the exterior map of an extremal continuum.
-/
theorem IsExtremalContinuum.exists_isGoluzinMap {E : Finset ℂ} (hE : 2 ≤ E.card) {K : Set ℂ}
    (hK : IsExtremalContinuum E K) {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (hFK : omitted F = TauCeti.filledHull K) :
    ∃ P : ℂ[X], IsGoluzinMap E P F c ∧ K = omitted F := by
  sorry


end PolyaTchebotarev
