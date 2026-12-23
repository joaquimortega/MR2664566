/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Hilbert

/-!
# Analytic continuation across the intervals

If the boundary values of `F` satisfy `w (s - θ) = w θ` on an arc, then `F z` inside the disc and
`F (e^{is} / z)` outside are analytic continuations of each other across the arc.

See `blueprint/M03_Crossing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The function `c / z + ∑ a_m z^m`. -/
def laurentMap (c : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ := c / z + ∑' m : ℕ, a m * z ^ m

/-- The plane without the origin and without the closed arc of the circle from `β` to `α + 2π`. -/
def crossingDomain (α β : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ∀ θ ∈ Icc β (α + 2 * π), z ≠ cis θ}

lemma isOpen_crossingDomain (α β : ℝ) : IsOpen (crossingDomain α β) := by
  sorry

lemma cis_mem_crossingDomain {α β θ : ℝ} (hβ : β < α + 2 * π) (h : θ ∈ Ioo α β) :
    cis θ ∈ crossingDomain α β := by
  sorry

/-- Analytic continuation across an arc, for square integrable boundary values. -/
theorem exists_crossing {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a) {s α β : ℝ}
    (hαβ : α < β) (hβ : β < α + 2 * π) (hglue : ∀ᵐ θ, θ ∈ Ioo α β → w (s - θ) = w θ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain α β) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = laurentMap c a z) ∧
      ∀ z, 1 < ‖z‖ → G z = laurentMap c a (cis s / z) := by
  sorry

/-- The boundary values of a function which is continuous on the closed disc without the origin. -/
theorem hasBoundaryCoeff_of_continuousOn {F : ℂ → ℂ} {c : ℂ} (hF : HasSimplePole F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) :
    ∃ a, HasBoundaryCoeff (fun θ ↦ F (cis θ)) c a ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = laurentMap c a z := by
  sorry

/-- Analytic continuation across an arc, for continuous boundary values. -/
theorem exists_crossing_of_continuousOn {F : ℂ → ℂ} {c : ℂ} (hF : HasSimplePole F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {s α β : ℝ} (hαβ : α < β)
    (hβ : β < α + 2 * π) (hglue : ∀ θ ∈ Ioo α β, F (cis (s - θ)) = F (cis θ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain α β) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain α β, G z = F z) ∧
      ∀ z ∈ crossingDomain α β, 1 ≤ ‖z‖ → G z = F (cis s / z) := by
  sorry

/-- The same for a function which is holomorphic in the disc, without a pole. -/
theorem exists_crossing_of_differentiableOn {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hcont : ContinuousOn H (closedBall 0 1)) {s α β : ℝ} (hαβ : α < β)
    (hβ : β < α + 2 * π) (hglue : ∀ θ ∈ Ioo α β, H (cis (s - θ)) = H (cis θ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain α β) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain α β, G z = H z) ∧
      ∀ z ∈ crossingDomain α β, 1 ≤ ‖z‖ → G z = H (cis s / z) := by
  sorry


end PolyaTchebotarev
