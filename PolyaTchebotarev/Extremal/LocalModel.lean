/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.BoundaryExtension

/-!
# The local model of the boundary

Near each point `w₀` of the plane there is a holomorphic function `S`, a square of `∫ √q dw`, with
`S (F z) = (log (z / ζ₀))²` near each point `ζ₀` of the circle with `F ζ₀ = w₀`.

See `blueprint/M13_LocalModel.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The order of the zero of `S` at `w`: two plus the order of `P / ∏ (X - a)`. It is the number of
arcs that end at `w`. -/
def localOrder (E : Finset ℂ) (P : ℂ[X]) (w : ℂ) : ℕ :=
  P.rootMultiplicity w + 2 - if w ∈ E then 1 else 0

/-- The function `S`: it solves `S'² ∏ (w - a) = 4 P S`. -/
theorem exists_localCoordinate (E : Finset ℂ) {P : ℂ[X]} (hP : P ≠ 0) (w₀ : ℂ) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S w₀ ∧ S w₀ = 0 ∧ analyticOrderAt S w₀ = localOrder E P w₀ ∧
      ∀ᶠ w in 𝓝 w₀, deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w := by
  sorry

lemma localOrder_eq_one_iff {E : Finset ℂ} {P : ℂ[X]} (hP : P ≠ 0) {w : ℂ} :
    localOrder E P w = 1 ↔ w ∈ E ∧ ¬ P.IsRoot w := by
  sorry

namespace IsGoluzinMap

variable {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}

theorem eventually_eq_log_sq (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1) {S : ℂ → ℂ}
    (hS : AnalyticAt ℂ S (F ζ₀)) (hS0 : S (F ζ₀) = 0)
    (hSo : analyticOrderAt S (F ζ₀) = localOrder E P (F ζ₀))
    (hSd : ∀ᶠ w in 𝓝 (F ζ₀), deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w) :
    ∀ᶠ z in 𝓝[closedBall 0 1] ζ₀, S (F z) = log (z / ζ₀) ^ 2 := by
  sorry

/-- Each value is taken finitely many times on the circle. -/
theorem finite_preimage (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (w : ℂ) :
    {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}.Finite := by
  sorry

/-- A point of the circle where `F` is not in `E` nor a root of `P` has exactly one partner, and the
identification near these two points reverses the orientation and preserves the length. -/
theorem exists_partner (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {θ : ℝ} (hE : F (cis θ) ∉ E)
    (hP : ¬ P.IsRoot (F (cis θ))) :
    ∃ φ : ℝ, cis φ ≠ cis θ ∧ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = F (cis θ)} = {cis θ, cis φ} ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), F (cis (θ + t)) = F (cis (φ - t)) := by
  sorry

/-- The number of points of the circle with a given value. -/
theorem ncard_preimage (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w : ℂ} (hw : w ∈ omitted F) :
    {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}.ncard = localOrder E P w := by
  sorry

/-- If `F` is even near a point of the circle, only one arc ends at its value there. -/
theorem localOrder_eq_one_of_even (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1)
    (heven : ∀ᶠ t in 𝓝 (0 : ℝ), F (ζ₀ * cis t) = F (ζ₀ * cis (-t))) :
    localOrder E P (F ζ₀) = 1 := by
  sorry

end IsGoluzinMap


end PolyaTchebotarev
