/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Vertices
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# The glued map is conformal

A glued map is injective in the disc and, on the circle, it identifies only the points that
correspond to each other: the set of the values taken twice is open and closed.

See `blueprint/M05_Univalence.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

namespace IsGluedMap

variable {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}

/-- The analytic continuation of a glued map across the interval `k`. -/
theorem exists_continuation (h : IsGluedMap P F c) (k : Fin (2 * n)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain (P.cut k.castSucc) (P.cut k.succ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain (P.cut k.castSucc) (P.cut k.succ),
        G z = F z) ∧
      ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), 1 ≤ ‖z‖ →
        G z = F (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z) := by
  sorry

/-- The glue identity on the closed intervals. -/
theorem glue_closed (h : IsGluedMap P F c) (k : Fin (2 * n)) {θ : ℝ}
    (hθ : θ ∈ Icc (P.cut k.castSucc) (P.cut k.succ)) :
    F (cis (P.refl k θ)) = F (cis θ) := by
  sorry

theorem injOn (h : IsGluedMap P F c) : InjOn F (ball 0 1 \ {0}) := by
  sorry

theorem isExteriorWelding (h : IsGluedMap P F c) : IsExteriorWelding P F c := by
  sorry

/-- On the open intervals the glued map only identifies `θ` and `τ θ`. -/
theorem eq_or_eq_refl (h : IsGluedMap P F c) {j k : Fin (2 * n)} {θ φ : ℝ} (hθ : θ ∈ P.arc j)
    (hφ : φ ∈ P.arc k) (heq : F (cis θ) = F (cis φ)) :
    (j = k ∧ θ = φ) ∨ (k = P.pair j ∧ φ = P.refl j θ) := by
  sorry

theorem node_ne (h : IsGluedMap P F c) (j : Fin (2 * n)) {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) : F (P.node j) ≠ F (cis θ) := by
  sorry

/-- The complement of the image of the disc is the image of the circle. -/
theorem image_sphere (h : IsGluedMap P F c) : F '' sphere 0 1 = omitted F := by
  sorry

/-- The boundary values are real analytic, with derivative different from zero, on the open
intervals. -/
theorem exists_analytic (h : IsGluedMap P F c) (k : Fin (2 * n)) :
    AnalyticOnNhd ℝ (fun θ ↦ F (cis θ)) (P.arc k) ∧
      ∀ θ ∈ P.arc k, deriv (fun θ ↦ F (cis θ)) θ ≠ 0 := by
  sorry

/-- The image of the circle has measure zero. -/
theorem volume_omitted (h : IsGluedMap P F c) : volume (omitted F) = 0 := by
  sorry

/-- The complement of the image of the disc has no interior points. -/
theorem interior_omitted (h : IsGluedMap P F c) : interior (omitted F) = ∅ := by
  sorry

/-- **Uniqueness.** Two glued maps for the same partition differ by an affine map. -/
theorem unique {G : ℂ → ℂ} {d : ℂ} (hF : IsGluedMap P F c) (hG : IsGluedMap P G d) :
    ∃ b : ℂ, ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, G z = d / c * F z + b := by
  sorry

end IsGluedMap

lemma IsExteriorWelding.isGluedMap {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsExteriorWelding P F c) : IsGluedMap P F c := by
  sorry


end PolyaTchebotarev
