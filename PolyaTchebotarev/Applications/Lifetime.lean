/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.Makai
public import PolyaTchebotarev.Applications.TestFunction

/-!
# The coefficients and the inradius

The analytic part of (5.2): `∑ |a_n|² ≤ 64 R_D²` for a conformal map of the disc onto `D`.

See `blueprint/M26_Lifetime.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- Koebe's theorem bounds the derivative by the inradius, and the hyperbolic distance bounds the
euclidean one. -/
theorem norm_sub_le_log {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) (hD : inradius D ≠ ⊤) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z - F 0‖ ≤ 2 * (inradius D).toReal * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  sorry

theorem tsum_coeff_sq_le {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) :
    ∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ₑ ^ 2 ≤ 64 * inradius D ^ 2 := by
  sorry


end PolyaTchebotarev
