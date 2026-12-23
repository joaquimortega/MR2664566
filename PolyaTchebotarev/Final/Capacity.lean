/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Chebyshev

/-!
# The capacity and the conformal radius of a continuum

The statement of p. 153 of the paper for an arbitrary continuum with more than one point. The
complement of its filled hull is the unbounded component of the complement, the filled hull has the
same capacity, and the case of a connected complement is in `PolyaTchebotarev.Capacity.Chebyshev`.
-/

open Complex Metric Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The unbounded component of the complement of a continuum with more than one point is connected:
it is the complement of the filled hull. -/
lemma isConnected_compl_filledHull {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial) :
    IsConnected (TauCeti.filledHull K)ᶜ := by
  obtain ⟨F, c, -, hF, hO⟩ := exists_isExteriorMap hK hn
  rw [← hO, omitted, compl_compl]
  exact hF.isConnected_image

/-- The capacity of a continuum with more than one point is the conformal radius of the unbounded
component `Ω` of its complement. -/
theorem logCapacity_eq_conformalRadius_component {K Ω : Set ℂ} (hK : IsContinuum K)
    (hn : K.Nontrivial) (hΩ : Ω = {z | ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)}) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ BijOn f Ω {w | logCapacity K < ‖w‖} ∧
      ∃ c₀, Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀)) ∧ 0 < logCapacity K ∧
    ∀ (f g : ℂ → ℂ) (R S : ℝ) (c₀ c₁ : ℂ), DifferentiableOn ℂ f Ω → BijOn f Ω {w | R < ‖w‖} →
      DifferentiableOn ℂ g Ω → BijOn g Ω {w | S < ‖w‖} → 0 < R → 0 < S →
      Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀) →
      Tendsto (fun z ↦ g z - z) (Bornology.cobounded ℂ) (𝓝 c₁) → R = S ∧ EqOn f g Ω := by
  have h1 : Ω = (TauCeti.filledHull K)ᶜ := by
    ext z
    rw [hΩ, mem_compl_iff, TauCeti.mem_filledHull_iff, mem_ofPred_eq]
  have h := logCapacity_eq_conformalRadius_aux (isContinuum_filledHull hK)
    (hn.mono TauCeti.subset_filledHull) (isConnected_compl_filledHull hK hn)
  rw [logCapacity_filledHull hK.isCompact hK.isConnected.nonempty, ← h1] at h
  exact ⟨h.1, logCapacity_pos hK hn, h.2⟩

end PolyaTchebotarev
