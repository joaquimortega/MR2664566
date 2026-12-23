/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Exterior

/-!
# Capacity and conformal radius

The logarithmic capacity (Chebyshev constant) of the omitted set of an exterior map is the modulus
of the residue. The upper bound uses the Faber polynomials.

See `blueprint/M08_Capacity.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

lemma logCapacity_nonneg (K : Set ℂ) : 0 ≤ logCapacity K := by
  sorry

lemma logCapacity_mono {K L : Set ℂ} (hL : IsCompact L) (hK : K.Nonempty) (h : K ⊆ L) :
    logCapacity K ≤ logCapacity L := by
  sorry

lemma logCapacity_singleton (a : ℂ) : logCapacity {a} = 0 := by
  sorry

lemma logCapacity_filledHull {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    logCapacity (TauCeti.filledHull K) = logCapacity K := by
  sorry

/-- **Capacity and conformal radius.** -/
theorem IsExteriorMap.logCapacity_omitted {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) :
    logCapacity (omitted F) = ‖c‖ := by
  sorry

lemma logCapacity_pos {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial) :
    0 < logCapacity K := by
  sorry

theorem logCapacity_eq_conformalRadius_aux {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial)
    (hc : IsConnected Kᶜ) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f Kᶜ ∧ BijOn f Kᶜ {w | logCapacity K < ‖w‖} ∧
      ∃ c₀, Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀)) ∧
    ∀ (f g : ℂ → ℂ) (R S : ℝ) (c₀ c₁ : ℂ), DifferentiableOn ℂ f Kᶜ → BijOn f Kᶜ {w | R < ‖w‖} →
      DifferentiableOn ℂ g Kᶜ → BijOn g Kᶜ {w | S < ‖w‖} → 0 < R → 0 < S →
      Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀) →
      Tendsto (fun z ↦ g z - z) (Bornology.cobounded ℂ) (𝓝 c₁) → R = S ∧ EqOn f g Kᶜ := by
  sorry


end PolyaTchebotarev
