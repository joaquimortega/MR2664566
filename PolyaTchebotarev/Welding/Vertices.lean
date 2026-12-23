/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Crossing

/-!
# Continuity at the cut points

The solution of the linear problem extends continuously to the cut points: a length-area argument
with the short images of the circular arcs centred at the cut points.

See `blueprint/M04_Vertices.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `F` has a simple pole at the origin, is continuous up to the circle and even with respect to the
involution of `P`. (An exterior welding before one knows that it is injective.) -/
structure IsGluedMap {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (c : ℂ) : Prop where
  hasSimplePole : HasSimplePole F c
  continuousOn : ContinuousOn F (closedBall 0 1 \ {0})
  glue : ∀ k, ∀ θ ∈ P.arc k, F (cis (P.refl k θ)) = F (cis θ)

/-- A compact subset of the plane with finite frontier is finite. -/
lemma finite_of_finite_frontier {A : Set ℂ} (hA : IsCompact A) (h : (frontier A).Finite) :
    A.Finite := by
  sorry

/-- **Projection lemma.** If the frontier of a compact set `A` is covered by finitely many sets `S
i` of diameter at most `d i`, every connected subset of `A` has diameter at most `2 ∑ d i`: each
line that meets `A` meets its frontier. -/
lemma dist_le_of_frontier_subset {A C : Set ℂ} (hA : IsCompact A) (hC : IsPreconnected C)
    (hCA : C ⊆ A) {ι : Type*} [Fintype ι] {S : ι → Set ℂ} {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y ≤ d i) (h : frontier A ⊆ ⋃ i, S i) {x y : ℂ}
    (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ 2 * ∑ i, d i := by
  sorry

/-- **Existence of the glued map.** -/
theorem exists_isGluedMap {n : ℕ} (P : NestedPartition n) : ∃ F, IsGluedMap P F 1 := by
  sorry


end PolyaTchebotarev
