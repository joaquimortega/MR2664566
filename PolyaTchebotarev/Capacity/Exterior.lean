/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Koebe
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import TauCeti.Topology.FilledHull

/-!
# Exterior maps

Exterior maps `F z = c / z + h z` of the disc and the continua `omitted F`: every continuum with
more than one point is, after filling its holes, the omitted set of an exterior map.

See `blueprint/M07_Exterior.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

namespace IsExteriorMap

variable {F G : ℂ → ℂ} {c d : ℂ}

theorem differentiableOn (h : IsExteriorMap F c) : DifferentiableOn ℂ F (ball 0 1 \ {0}) := by
  sorry

theorem deriv_ne_zero (h : IsExteriorMap F c) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    deriv F z ≠ 0 := by
  sorry

theorem tendsto_zero (h : IsExteriorMap F c) : Tendsto F (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
  sorry

theorem isContinuum_omitted (h : IsExteriorMap F c) : IsContinuum (omitted F) := by
  sorry

theorem nontrivial_omitted (h : IsExteriorMap F c) : (omitted F).Nontrivial := by
  sorry

theorem isConnected_image (h : IsExteriorMap F c) : IsConnected (F '' (ball 0 1 \ {0})) := by
  sorry

theorem filledHull_omitted (h : IsExteriorMap F c) :
    TauCeti.filledHull (omitted F) = omitted F := by
  sorry

/-- The values near the circle are near the frontier of the omitted set. -/
theorem exists_forall_mem (h : IsExteriorMap F c) {U : Set ℂ} (hU : IsOpen U)
    (hf : frontier (omitted F) ⊆ U) : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z, r < ‖z‖ → ‖z‖ < 1 → F z ∈ U := by
  sorry

/-- Points that leave every compact subset of the image come from points that tend to the circle. -/
theorem exists_forall_lt_norm (h : IsExteriorMap F c) {r : ℝ} (hr : r < 1) :
    ∃ U, IsOpen U ∧ omitted F ⊆ U ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z ∈ U → r < ‖z‖ := by
  sorry

/-- If the omitted set has no interior points and `F` is continuous on the closed disc, the omitted
set is the image of the circle. -/
theorem image_sphere (h : IsExteriorMap F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    (hint : interior (omitted F) = ∅) : F '' sphere 0 1 = omitted F := by
  sorry

/-- **Schwarz's lemma** for exterior maps. -/
theorem norm_le_of_omitted_subset (hF : IsExteriorMap F c) (hG : IsExteriorMap G d)
    (hsub : omitted G ⊆ omitted F) : ‖d‖ ≤ ‖c‖ := by
  sorry

/-- The exterior map is determined by the omitted set, up to a rotation. -/
theorem exists_rotation (hF : IsExteriorMap F c) (hG : IsExteriorMap G d)
    (h : omitted G = omitted F) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = F (u * z) := by
  sorry

end IsExteriorMap

/-- **The Riemann mapping theorem for the exterior of a continuum.** -/
theorem exists_isExteriorMap {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial) :
    ∃ (F : ℂ → ℂ) (c : ℝ), 0 < c ∧ IsExteriorMap F c ∧ omitted F = TauCeti.filledHull K := by
  sorry

lemma isContinuum_filledHull {K : Set ℂ} (hK : IsContinuum K) :
    IsContinuum (TauCeti.filledHull K) := by
  sorry

lemma frontier_filledHull_subset {K : Set ℂ} (hK : IsContinuum K) :
    frontier (TauCeti.filledHull K) ⊆ K := by
  sorry

lemma IsAdmissibleMap.zero_notMem {E : Set ℂ} {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    (0 : ℂ) ∉ E := by
  sorry

/-- A competitor of Problem 2 gives an exterior map. -/
theorem IsAdmissibleMap.isExteriorMap_inv {E : Set ℂ} {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    IsExteriorMap (fun z ↦ (f z)⁻¹) (deriv f 0)⁻¹ ∧
      insert 0 (Inv.inv '' E) ⊆ omitted fun z ↦ (f z)⁻¹ := by
  sorry

/-- An exterior map that omits `0` and the points `1 / a`, `a ∈ E`, gives a competitor of
Problem 2. -/
theorem IsExteriorMap.isAdmissibleMap_inv {E : Set ℂ} {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (h0 : (0 : ℂ) ∉ E) (hE : insert 0 (Inv.inv '' E) ⊆ omitted F) :
    IsAdmissibleMap E (fun z ↦ if z = 0 then 0 else (F z)⁻¹) ∧
      deriv (fun z ↦ if z = 0 then 0 else (F z)⁻¹) 0 = c⁻¹ := by
  sorry


end PolyaTchebotarev
