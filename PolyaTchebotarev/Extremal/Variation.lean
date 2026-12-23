/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Problems

/-!
# The variation of the capacity

The first variation of the capacity of a continuum `K` when it is moved by the maps `w ↦ w + ε
ρ(w)`, `ρ` holomorphic in a neighbourhood of `K` and zero at the given points. This is the method of
inner variations of Goluzin.

See `blueprint/M10_Variation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **Vanishing of the first variation.** Let `K` be a continuum that contains `E`, `F` the exterior
map of its unbounded complementary component, and suppose that no continuum that contains `E` has
smaller capacity. If `ρ` is holomorphic in a neighbourhood of `K` and vanishes on `E`, then the
integral of `ρ (F z) / (z² F' z)` along the circles near the unit circle is zero. -/
theorem circleIntegral_eq_zero_of_extremal {E K N : Set ℂ} (hK : IsContinuum K) (hE : E ⊆ K)
    {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c) (hFK : omitted F = TauCeti.filledHull K)
    (hmin : ∀ K', IsContinuum K' → E ⊆ K' → ‖c‖ ≤ logCapacity K') (hN : IsOpen N) (hKN : K ⊆ N)
    {ρ : ℂ → ℂ} (hρ : DifferentiableOn ℂ ρ N) (hρE : ∀ a ∈ E, ρ a = 0) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), (∮ z in C(0, t), ρ (F z) / (z ^ 2 * deriv F z)) = 0 := by
  sorry


end PolyaTchebotarev
