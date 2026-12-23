/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.Bessel
public import PolyaTchebotarev.Applications.Makai
public import TauCeti.Analysis.Complex.Conformal.Area

/-!
# An upper bound of the first eigenvalue

Lemma 5.2: the first eigenfunction of the disc, transplanted by the conformal map, is a test
function for the first eigenvalue of the domain.

See `blueprint/M24_TestFunction.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A radial function `G (‖z‖²)` of the disc, with `G` smooth and zero near `1`, transplanted by
`F`, is a test function. -/
theorem dirichletEigenvalue_mul_le_of_radial {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) {G : ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {r : ℝ} (hr : r < 1) (hGr : ∀ t, r ≤ t → G t = 0)
    (hG0 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0) :
    dirichletEigenvalue D *
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (G (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) ≤
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((2 * ‖z‖ * deriv G (‖z‖ ^ 2)) ^ 2) := by
  sorry

/-- Integration in polar coordinates of a radial weight against `|F'|²`. -/
theorem lintegral_radial_mul_deriv_sq {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (g ‖z‖ ^ 2 * ‖deriv F z‖ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (2 * π * n ^ 2 * ‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 *
        ∫ r in (0 : ℝ)..1, g r ^ 2 * r ^ (2 * n - 1)) := by
  sorry


end PolyaTchebotarev
