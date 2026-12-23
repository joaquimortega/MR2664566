/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Koebe
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# The theorem of Makai and Hayman

Koebe's theorem in terms of the inradius, Hardy's inequality in the disc, and Theorem 5.1 with the
constant `1 / 16`.

See `blueprint/M22_Makai.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- Every simply connected domain which is not the plane is the image of a conformal map, and the
origin can be sent to any point. -/
theorem exists_conformal {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) (hne : D ≠ univ)
    {z : ℂ} (hz : z ∈ D) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ BijOn F (ball 0 1) D ∧ F 0 = z := by
  sorry

/-- The image of a conformal map contains discs of radius `(1 - |z|²) |F' z| / 4`. -/
theorem ofReal_le_inradius {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv F z‖ / 4) ≤ inradius D := by
  sorry

/-- **Conformal invariance of the energy.** -/
theorem lintegral_fderiv_comp_sq {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ D) :
    ∫⁻ z, ‖fderiv ℝ ((ball (0 : ℂ) 1).indicator (u ∘ F)) z‖ₑ ^ 2 = ∫⁻ w, ‖fderiv ℝ u w‖ₑ ^ 2 := by
  sorry

/-- A test function of `D`, transplanted to the disc, is a test function. -/
theorem contDiff_indicator_comp {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ D) :
    ContDiff ℝ (⊤ : ℕ∞) ((ball (0 : ℂ) 1).indicator (u ∘ F)) ∧
      HasCompactSupport ((ball (0 : ℂ) 1).indicator (u ∘ F)) ∧
      tsupport ((ball (0 : ℂ) 1).indicator (u ∘ F)) ⊆ ball 0 1 := by
  sorry

/-- **Hardy's inequality in the disc.** -/
theorem lintegral_hardy_disc {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ ball 0 1) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖u z‖ₑ ^ 2 / ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) ≤
      ∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  sorry

theorem dirichletEigenvalue_ge {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
    (1 / 16 : ℝ≥0∞) / inradius D ^ 2 ≤ dirichletEigenvalue D := by
  sorry

end PolyaTchebotarev
