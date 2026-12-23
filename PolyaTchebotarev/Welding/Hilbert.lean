/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Partition

/-!
# The linear problem of the welding

The boundary values `w` of the exterior map: a function on the circle with Fourier series `e^{-iθ} +
∑_{m ≥ 0} a_m e^{imθ}`, `∑ m |a_m|² < ∞`, which is even with respect to `τ`. It is found with the
orthogonal projection in a Hilbert space. This replaces the quasiconformal maps of the paper.

See `blueprint/M02_Hilbert.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `w`, a function of the argument, is square integrable on the circle and has Fourier series
`c e^{-iθ} + ∑_{m ≥ 0} a_m e^{imθ}`. -/
structure HasBoundaryCoeff (w : ℝ → ℂ) (c : ℂ) (a : ℕ → ℂ) : Prop where
  periodic : Function.Periodic w (2 * π)
  memLp : MemLp w 2 (volume.restrict (Ioc 0 (2 * π)))
  coeff_nat : ∀ m : ℕ, (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w θ * cis (-(m * θ)) = a m
  coeff_neg_one : (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w θ * cis θ = c
  coeff_neg : ∀ m : ℕ, 2 ≤ m → ∫ θ in (0 : ℝ)..2 * π, w θ * cis (m * θ) = 0

/-- **The welding problem on the circle.** For every nested partition there is a square integrable
function with Fourier series `e^{-iθ} + ∑_{m ≥ 0} a_m e^{imθ}`, `∑ m |a_m|² < ∞`, even with respect
to the involution. -/
theorem exists_boundary_function {n : ℕ} (P : NestedPartition n) :
    ∃ (w : ℝ → ℂ) (a : ℕ → ℂ), HasBoundaryCoeff w 1 a ∧ Summable (fun m : ℕ ↦ m * ‖a m‖ ^ 2) ∧
      ∀ k, ∀ᵐ θ, θ ∈ P.arc k → w (P.refl k θ) = w θ := by
  sorry


end PolyaTchebotarev
