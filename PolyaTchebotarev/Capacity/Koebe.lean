/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# The area theorem and Koebe's theorems

The area theorem, Bieberbach's bound of the second coefficient, Koebe's one quarter theorem and the
growth theorem.

See `blueprint/M06_Koebe.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The area theorem**, for the first coefficient: if `c / z + h z` is injective in the punctured
disc then `|h' 0| ≤ |c|`. -/
theorem norm_deriv_le_of_injOn {c : ℂ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hc : c ≠ 0) (hinj : InjOn (fun z ↦ c / z + h z) (ball 0 1 \ {0})) : ‖deriv h 0‖ ≤ ‖c‖ := by
  sorry

/-- **Bieberbach's theorem**: `|a₂| ≤ 2 |a₁|` for an injective holomorphic function. -/
theorem norm_iteratedDeriv_two_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) : ‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖ := by
  sorry

/-- **Koebe's one quarter theorem.** -/
theorem ball_subset_image {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) : ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 := by
  sorry

/-- Koebe's theorem at an arbitrary point of the disc. -/
theorem ball_subset_image_of_mem {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ball (f z) ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ / 4) ⊆ f '' ball 0 1 := by
  sorry

/-- **The growth theorem.** -/
theorem norm_sub_le_growth {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 2 := by
  sorry


end PolyaTchebotarev
