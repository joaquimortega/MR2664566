/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Goluzin

/-!
# Continuity up to the circle

A solution of the differential equation of Goluzin is Lipschitz away from the zeros of `P`, so it
extends continuously to the circle.

See `blueprint/M12_BoundaryExtension.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

namespace IsGoluzinMap

variable {E : Finset ℂ} {P : ℂ[X]} {F G : ℂ → ℂ} {c : ℂ}

theorem congr (h : IsGoluzinMap E P F c) (hG : EqOn G F (ball 0 1 \ {0})) :
    IsGoluzinMap E P G c := by
  sorry

theorem exists_continuousOn (h : IsGoluzinMap E P F c) :
    ∃ G, EqOn G F (ball 0 1 \ {0}) ∧ ContinuousOn G (closedBall 0 1 \ {0}) := by
  sorry

theorem image_sphere (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) : F '' sphere 0 1 = omitted F := by
  sorry

end IsGoluzinMap


end PolyaTchebotarev
