/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev

/-!
# Continuous dependence on the points

Remark 4.1: the extremal map depends continuously on the given points. The capacity is upper
semicontinuous, the rest is a normal families argument and the uniqueness of the extremal map.

See `blueprint/M21_Continuity.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **Upper semicontinuity of the capacity.** -/
theorem eventually_logCapacity_cthickening_lt {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {x : ℝ} (hx : logCapacity K < x) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), logCapacity (cthickening δ K) < x := by
  sorry

theorem tendsto_isExtremalMap_aux {m : ℕ} (hm : 0 < m) {a : Fin m → ℂ} {ak : ℕ → Fin m → ℂ}
    (ha : ∀ j, a j ≠ 0) (hak : ∀ k j, ak k j ≠ 0) (hlim : Tendsto ak atTop (𝓝 a))
    {f : ℂ → ℂ} {fk : ℕ → ℂ → ℂ} (hf : IsExtremalMap (range a) f)
    (hfk : ∀ k, IsExtremalMap (range (ak k)) (fk k)) :
    Tendsto (fun k ↦ ‖deriv (fk k) 0‖) atTop (𝓝 ‖deriv f 0‖) := by
  sorry


end PolyaTchebotarev
