/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# The domains of Proposition 5.4

The map `φ` sends the disc of radius `R³` to the complement, in the Riemann sphere, of a segment
which is contained in the extremal continuum; the domain `D` is a cube root.

See `blueprint/M27_SixPoints.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `φ` is a conformal map of the disc of radius `R³` onto the complement, in the Riemann sphere, of
a segment contained in `(0, 1)`. -/
theorem phi_bijOn {R : ℝ} (hR : 2 < R) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
      BijOn (phi R) (ball 0 (R ^ 3) \ {0}) ((fun x : ℝ ↦ (x : ℂ)) '' Icc s t)ᶜ := by
  sorry

/-- An extremal continuum which is symmetric with respect to the real axis and contains `0` and `1`
contains the segment between them. -/
theorem segment_subset {R : ℝ} (hR : 2 < R) {z₁ z₂ : ℂ} {K : Set ℂ}
    (hK : IsExtremalContinuum (sixPoints R z₁ z₂) K) : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ K := by
  sorry

/-- The cube root of a conformal map onto a domain with `ω D = D`. -/
theorem exists_cube_root {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hinj : InjOn g (ball 0 1)) (h0 : g 0 = 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z ^ 3 = g (z ^ 3) := by
  sorry


end PolyaTchebotarev
