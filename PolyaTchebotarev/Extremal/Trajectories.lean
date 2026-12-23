/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Extraction

/-!
# The critical trajectories

The extremal continuum is the union of the closures of the critical trajectories of the quadratic
differential of Goluzin's theorem.

See `blueprint/M19_Trajectories.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A critical trajectory stays in the omitted set. -/
theorem IsGoluzinMap.trajectory_subset {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {γ : ℝ → ℂ} (hγ : IsCriticalTrajectory E B γ) :
    γ '' Ioo 0 1 ⊆ omitted F := by
  sorry

theorem IsGoluzinMap.omitted_eq_iUnion {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) :
    omitted F = ⋃ γ ∈ {γ | IsCriticalTrajectory E B γ}, closure (γ '' Ioo 0 1) := by
  sorry


end PolyaTchebotarev
