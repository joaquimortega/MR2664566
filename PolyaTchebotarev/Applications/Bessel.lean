/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs

/-!
# The Bessel function of order zero

The function `J₀`: it solves Bessel's equation, it has a smallest positive zero `j₀`, and
`u z = J₀ (j₀ |z|)` satisfies `∫ |∇u|² = j₀² ∫ u²` in the unit disc.

See `blueprint/M23_Bessel.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

theorem contDiff_besselJZero {n : ℕ∞} : ContDiff ℝ n besselJZero := by
  sorry

/-- `J₀ x` is a smooth function of `x²`. -/
theorem exists_besselJZero_eq :
    ∃ H : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ x, besselJZero x = H (x ^ 2) := by
  sorry

/-- **Bessel's equation.** -/
theorem besselJZero_ode (x : ℝ) :
    x * deriv (deriv besselJZero) x + deriv besselJZero x + x * besselJZero x = 0 := by
  sorry

theorem isLeast_besselZero_aux : IsLeast {x : ℝ | 0 < x ∧ besselJZero x = 0} besselZero := by
  sorry

/-- The energy of the first eigenfunction of the disc, in polar coordinates. -/
theorem integral_deriv_besselJZero_sq :
    ∫ r in (0 : ℝ)..1, deriv besselJZero (besselZero * r) ^ 2 * r =
      ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r := by
  sorry


end PolyaTchebotarev
