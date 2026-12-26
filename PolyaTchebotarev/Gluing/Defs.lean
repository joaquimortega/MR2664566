/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import PolyaTchebotarev.Defs

/-!
# Identifications of adjacent arcs: definitions for Lemmas 3.1 and 3.2

Two adjacent arcs of the unit circle with the common end point `cis α` are written
`I = {cis (α + x) | 0 ≤ x ≤ ℓ}` and `J = {cis (α - y) | 0 ≤ y ≤ m}`. A homeomorphism `τ : I → J`
that fixes the common point is `τ (cis (α + x)) = cis (α - s x)`, with `s` an increasing
homeomorphism of `[0, ℓ]` onto `[0, m]`.

* `IsArcIdentification ℓ m s`: `s` is such a homeomorphism, and the arcs do not overlap.
* `IsQuasisymmetricOn s A`, `IsBiLipschitzOn s A`: `s` is quasisymmetric, bi-Lipschitz on `A`.
* `IsArcWelding`, `IsDiscWelding`: the conclusions of Lemmas 3.2 and 3.1.
-/

@[expose] public noncomputable section

open Set

namespace PolyaTchebotarev

/-- `s` is an increasing homeomorphism of `[0, ℓ]` onto `[0, m]`: it describes the identification
`cis (α + x) ~ cis (α - s x)` of two adjacent arcs of the circle, of lengths `ℓ` and `m`, that fixes
their common end point `cis α`. The arcs do not overlap: `ℓ + m ≤ 2π`. -/
structure IsArcIdentification (ℓ m : ℝ) (s : ℝ → ℝ) : Prop where
  length_pos : 0 < ℓ
  add_le : ℓ + m ≤ 2 * Real.pi
  continuousOn : ContinuousOn s (Icc 0 ℓ)
  strictMonoOn : StrictMonoOn s (Icc 0 ℓ)
  map_zero : s 0 = 0
  map_length : s ℓ = m

/-- `s` is quasisymmetric on `A`: the ratio of the distances from a point to two others is
controlled, after the map, by a function `η` of the ratio before the map, where `η` is continuous
and strictly increasing on `[0, ∞)` with `η 0 = 0`. (One may take `η` unbounded, so a homeomorphism
of `[0, ∞)`: replace `η t` by `η t + t`.) -/
def IsQuasisymmetricOn (s : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∃ η : ℝ → ℝ, ContinuousOn η (Ici 0) ∧ StrictMonoOn η (Ici 0) ∧ η 0 = 0 ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ t : ℝ, 0 ≤ t → |x - y| ≤ t * |x - z| →
      |s x - s y| ≤ η t * |s x - s z|

/-- `s` is bi-Lipschitz on `A`. -/
def IsBiLipschitzOn (s : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∃ L : ℝ, ∀ x ∈ A, ∀ y ∈ A, |s x - s y| ≤ L * |x - y| ∧ |x - y| ≤ L * |s x - s y|

/-- The conclusion of Lemma 3.2 for two arcs that cover the circle, `α` being the argument of one of
their common end points and `α + ℓ` the argument of the other one: `f` is a conformal map of the
disc into the plane, `f 0 = 0`; it extends continuously to the closed disc, with values `fb` in the
Riemann sphere; the common end points are sent to `1` and to `∞`; and `fb` takes the same value at
`cis (α + x)` and `cis (α - s x)`. -/
structure IsArcWelding (α ℓ : ℝ) (s : ℝ → ℝ) (f : ℂ → ℂ) (fb : ℂ → OnePoint ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (Metric.ball 0 1)
  injOn : InjOn f (Metric.ball 0 1)
  map_zero : f 0 = 0
  continuousOn : ContinuousOn fb (Metric.closedBall 0 1)
  eq_coe : ∀ z ∈ Metric.ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ)
  map_start : fb (cis α) = ((1 : ℂ) : OnePoint ℂ)
  map_end : fb (cis (α + ℓ)) = OnePoint.infty
  glue : ∀ x ∈ Icc 0 ℓ, fb (cis (α + x)) = fb (cis (α - s x))

/-- The conclusion of Lemma 3.1 for two adjacent arcs of lengths `ℓ` and `m`, `α` being the argument
of their common end point: `f` is continuous on the closed disc, conformal in the open disc,
`f 0 = 0`; it sends the rest of the circle to the circle and the other end points of the arcs
to `1`; and it takes the same value at `cis (α + x)` and `cis (α - s x)`. The condition on the rest
of the circle says that the arc of the lemma is the image of the two arcs, and not larger; without
it the map is not unique. -/
structure IsDiscWelding (α ℓ m : ℝ) (s : ℝ → ℝ) (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f (Metric.closedBall 0 1)
  differentiableOn : DifferentiableOn ℂ f (Metric.ball 0 1)
  injOn : InjOn f (Metric.ball 0 1)
  map_zero : f 0 = 0
  norm_eq : ∀ θ ∈ Icc (α + ℓ) (α + 2 * Real.pi - m), ‖f (cis θ)‖ = 1
  map_end : f (cis (α + ℓ)) = 1
  glue : ∀ x ∈ Icc 0 ℓ, f (cis (α + x)) = f (cis (α - s x))

end PolyaTchebotarev
