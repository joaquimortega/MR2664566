/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Chebyshev
public import TauCeti.Analysis.Complex.Conformal.Hurwitz
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# The two problems

Existence of the extremal map of Problem 2 by normal families, equivalence of the two problems, and
existence of the extremal continuum of Problem 1.

See `blueprint/M09_Problems.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The derivatives at the origin of the competitors are bounded. -/
lemma IsAdmissibleMap.norm_deriv_le {E : Set ℂ} {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) {a : ℂ}
    (ha : a ∈ E) : ‖deriv f 0‖ ≤ 4 * ‖a‖ := by
  sorry

/-- **Compactness.** A sequence of conformal maps with `f 0 = 0`, `|f' 0| ≤ M`, has a subsequence
that converges locally uniformly in the disc, and the derivatives at `0` converge. -/
theorem exists_subseq_tendsto {f : ℕ → ℂ → ℂ} (hf : ∀ k, IsAdmissibleMap ∅ (f k)) {M : ℝ}
    (hM : ∀ k, ‖deriv (f k) 0‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop (ball 0 1) ∧
      Tendsto (fun k ↦ deriv (f (φ k)) 0) atTop (𝓝 (deriv g 0)) := by
  sorry

/-- A limit of competitors, for sets of points that converge, is a competitor if its derivative at
the origin is not zero. -/
theorem isAdmissibleMap_of_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {E : Set ℂ} {Ek : ℕ → Set ℂ}
    (hf : ∀ k, IsAdmissibleMap (Ek k) (f k)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hlim : TendstoLocallyUniformlyOn f g atTop (ball 0 1)) (hg' : deriv g 0 ≠ 0)
    (hE : ∀ a ∈ E, ∃ ak : ℕ → ℂ, (∀ k, ak k ∈ Ek k) ∧ Tendsto ak atTop (𝓝 a)) :
    IsAdmissibleMap E g := by
  sorry

theorem exists_isExtremalMap_aux {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    (h0 : (0 : ℂ) ∉ E) : ∃ f, IsExtremalMap E f := by
  sorry

/-- **Equivalence of Problems 1 and 2.** -/
theorem isExtremalMap_iff_aux {E : Set ℂ} (hne : E.Nonempty)
    (h0 : (0 : ℂ) ∉ E) {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    IsExtremalMap E f ↔
      IsExtremalContinuum (insert 0 (Inv.inv '' E)) (omitted fun z ↦ (f z)⁻¹) := by
  sorry

theorem exists_isExtremalContinuum {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty) :
    ∃ K, IsExtremalContinuum E K := by
  sorry

/-- For an extremal continuum with more than one point: it has an exterior map, whose residue is
minimal. -/
theorem IsExtremalContinuum.exists_isExteriorMap {E K : Set ℂ} (hK : IsExtremalContinuum E K)
    (hE : E.Nontrivial) : ∃ (F : ℂ → ℂ) (c : ℝ), 0 < c ∧ IsExteriorMap F c ∧
      omitted F = TauCeti.filledHull K ∧ logCapacity K = c := by
  sorry

/-- An exterior map with minimal residue gives an extremal continuum. -/
theorem IsExteriorMap.isExtremalContinuum {E : Set ℂ} (hE : E.Nontrivial) {F : ℂ → ℂ} {c : ℂ}
    (hF : IsExteriorMap F c) (hsub : E ⊆ omitted F)
    (hmin : ∀ G d, IsExteriorMap G d → E ⊆ omitted G → ‖c‖ ≤ ‖d‖) :
    IsExtremalContinuum E (omitted F) := by
  sorry


end PolyaTchebotarev
