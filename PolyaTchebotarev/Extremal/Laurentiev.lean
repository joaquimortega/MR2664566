/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Extraction
public import PolyaTchebotarev.Extremal.LengthArea

/-!
# Laurentiev's theorem

The extremal continua are exactly the omitted sets of the exterior weldings whose leaves are sent to
the given points, and they are unique.

See `blueprint/M18_Laurentiev.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The structure of an extremal continuum. -/
theorem IsExtremalContinuum.exists_isExteriorWelding {E K : Set ℂ} (hE : E.Finite)
    (hn : E.Nontrivial) (hK : IsExtremalContinuum E K) {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (hFK : omitted F = TauCeti.filledHull K) :
    K = omitted F ∧ ∃ (n : ℕ) (P : NestedPartition n) (G : ℂ → ℂ),
      EqOn G F (ball 0 1 \ {0}) ∧ IsExteriorWelding P G c ∧
      (∀ a ∈ E, ∃ j, G (P.node j) = a) ∧
      (∀ j, G (P.node j) ∈ E ∨ 3 ≤ {i | G (P.node i) = G (P.node j)}.ncard) ∧
      ∀ ζ ∈ P.leafPoints, G ζ ∈ E := by
  sorry

/-- An exterior welding whose leaves are sent to points of `E` is extremal for `E`. -/
theorem IsExteriorWelding.isExtremalContinuum {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsExteriorWelding P F c) {E : Set ℂ} (hsub : E ⊆ omitted F)
    (hleaf : ∀ ζ ∈ P.leafPoints, F ζ ∈ E) : IsExtremalContinuum E (omitted F) := by
  sorry

/-- **Uniqueness of the extremal continuum.** -/
theorem IsExtremalContinuum.unique {E K L : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    (hK : IsExtremalContinuum E K) (hL : IsExtremalContinuum E L) : K = L := by
  sorry

/-- From a welding map `f` with `f 0 = 0` to the exterior welding `1 / f`. -/
theorem IsWelding.exists_isExteriorWelding {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) (h0 : f 0 = 0) :
    ∃ F, IsExteriorWelding P F (deriv f 0)⁻¹ ∧ (∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = (f z)⁻¹) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (fb ζ = OnePoint.infty ↔ F ζ = 0) ∧
        ∀ w : ℂ, fb ζ = (w : OnePoint ℂ) ↔ w ≠ 0 ∧ F ζ = w⁻¹ := by
  sorry

/-- From an exterior welding `F` to the welding map `1 / (F - b)`, `b` in the omitted set. -/
theorem IsExteriorWelding.exists_isWelding {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsExteriorWelding P F c) {b : ℂ} (hb : b ∈ omitted F) :
    ∃ f fb, IsWelding P f fb ∧ f 0 = 0 ∧ deriv f 0 = c⁻¹ ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, f z = (F z - b)⁻¹) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (F ζ = b → fb ζ = OnePoint.infty) ∧
        (F ζ ≠ b → fb ζ = ((F ζ - b)⁻¹ : ℂ)) := by
  sorry

/-- The image of the circle by a welding map is made of analytic arcs, if one of the cut points is
sent to infinity. -/
theorem IsWelding.hasAnalyticArcs {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) (hj : ∃ j, fb (P.node j) = OnePoint.infty) :
    HasAnalyticArcs P fb := by
  sorry

/-- The complement of the image of a welding map is its boundary, and the image of the circle. -/
theorem IsWelding.compl_image {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb) :
    (f '' ball 0 1)ᶜ = frontier (f '' ball 0 1) ∧
      frontier (f '' ball 0 1) = {w : ℂ | ∃ ζ ∈ sphere (0 : ℂ) 1, fb ζ = (w : OnePoint ℂ)} := by
  sorry


end PolyaTchebotarev
