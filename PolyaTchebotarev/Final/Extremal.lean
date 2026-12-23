/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Problems
public import PolyaTchebotarev.Extremal.Laurentiev
public import PolyaTchebotarev.Welding.Univalence

/-!
# Lemmas for Theorem 1.1 and Remark 2.4

The extremal maps of Problem 2 are the welding maps of the properly nested partitions whose leaves
are sent to the points of the problem or to infinity (`IsExtremalMap.exists_isWelding`,
`IsWelding.isExtremalMap_of_leafPoints`), and they are unique up to a rotation of the disc
(`IsExtremalMap.exists_rotation`). Both directions pass through the exterior welding `1 / f` and the
results on extremal continua of `Extremal/Laurentiev.lean`. These are the facts used for
Theorem 1.1 and Remark 2.4 of the paper of Ortega-Cerdà and Pridhnani.
-/

open Complex Metric Set Filter
open scoped Real Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {n : ℕ}

/-- The extremal map of Problem 2 is unique up to a rotation of the disc. -/
theorem IsExtremalMap.exists_rotation {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    {f g : ℂ → ℂ} (hf : IsExtremalMap E f) (hg : IsExtremalMap E g) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = f (u * z) := by
  have hKf := (isExtremalMap_iff_aux hne hf.toIsAdmissibleMap).1 hf
  have hKg := (isExtremalMap_iff_aux hne hg.toIsAdmissibleMap).1 hg
  have ho := IsExtremalContinuum.unique ((hE.image _).insert 0) (insert_nonempty _ _) hKg hKf
  obtain ⟨u, hu, h⟩ := hf.toIsAdmissibleMap.isExteriorMap_inv.1.exists_rotation
    hg.toIsAdmissibleMap.isExteriorMap_inv.1 ho
  refine ⟨u, hu, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [mul_zero, hg.map_zero, hf.map_zero]
  exact inv_injective (h z ⟨hz, hz0⟩)

/-- A rotation does not change the image of the disc. -/
lemma image_ball_of_rotation {f g : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, g z = f (u * z)) : g '' ball 0 1 = f '' ball 0 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hm : ∀ z ∈ ball (0 : ℂ) 1, u * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    simpa [hu] using hz
  have hm' : ∀ z ∈ ball (0 : ℂ) 1, u⁻¹ * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    simpa [hu] using hz
  apply Subset.antisymm
  · rintro w ⟨z, hz, rfl⟩
    exact ⟨u * z, hm z hz, (h z hz).symm⟩
  · rintro w ⟨z, hz, rfl⟩
    refine ⟨u⁻¹ * z, hm' z hz, ?_⟩
    rw [h _ (hm' z hz), mul_inv_cancel_left₀ hu0]

/-- An admissible welding map whose leaves are sent to `E` or to infinity is extremal. -/
theorem IsWelding.isExtremalMap_of_leafPoints {E : Set ℂ} (hne : E.Nonempty) {f : ℂ → ℂ}
    (hf : IsAdmissibleMap E f) {P : NestedPartition n} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb)
    (hl : ∀ ζ ∈ P.leafPoints, fb ζ = OnePoint.infty ∨ ∃ a ∈ E, fb ζ = (a : OnePoint ℂ)) :
    IsExtremalMap E f := by
  rw [isExtremalMap_iff_aux hne hf]
  obtain ⟨F, hF, hFf, hFb⟩ := h.exists_isExteriorWelding hf.map_zero
  have ho : omitted (fun z ↦ (f z)⁻¹) = omitted F := omitted_congr fun z hz ↦ (hFf z hz).symm
  rw [ho]
  refine hF.isExtremalContinuum (ho ▸ hf.isExteriorMap_inv.2) fun ζ hζ ↦ ?_
  have hs := mem_sphere_of_mem_leafPoints hζ
  rcases hl ζ hζ with h1 | ⟨a, ha, h1⟩
  · exact Or.inl ((hFb ζ hs).1.1 h1)
  · exact Or.inr ⟨a, ha, (((hFb ζ hs).2 a).1 h1).2.symm⟩

/-- At least one leaf of a welding map is sent to a finite point. -/
lemma IsWelding.nonempty_leafValues {P : NestedPartition n} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb) (h0 : f 0 = 0) :
    {a : ℂ | ∃ ζ ∈ P.leafPoints, fb ζ = (a : OnePoint ℂ)}.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨F, hF, -, hFb⟩ := h.exists_isExteriorWelding h0
  have hz : ∀ ζ ∈ P.leafPoints, F ζ = 0 := by
    intro ζ hζ
    refine (hFb ζ (mem_sphere_of_mem_leafPoints hζ)).1.1 ?_
    rcases hx : fb ζ with _ | a
    · rfl
    · exact absurd (show a ∈ {a : ℂ | ∃ ζ ∈ P.leafPoints, fb ζ = (a : OnePoint ℂ)} from
        ⟨ζ, hζ, hx⟩) (by simp [hne])
  obtain ⟨ζ, hζ⟩ := P.leafPoints_nonempty
  have hmem : (0 : ℂ) ∈ omitted F := by
    rw [← IsGluedMap.image_sphere hF.isGluedMap]
    exact ⟨ζ, mem_sphere_of_mem_leafPoints hζ, hz ζ hζ⟩
  have hext := hF.isExtremalContinuum (E := {0}) (by simpa using hmem) (by simpa using hz)
  have := hext.logCapacity_le {0} ⟨isCompact_singleton, isConnected_singleton⟩ subset_rfl
  rw [logCapacity_singleton, hF.toIsExteriorMap.logCapacity_omitted] at this
  exact hF.hasSimplePole.1 (norm_le_zero_iff.1 this)

/-- A welding map is extremal for the set of the finite values of its leaves. -/
theorem IsWelding.isExtremalMap_leafValues {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) (h0 : f 0 = 0) :
    IsExtremalMap {a : ℂ | ∃ ζ ∈ P.leafPoints, fb ζ = (a : OnePoint ℂ)} f := by
  obtain ⟨F, hF, hFf, hFb⟩ := h.exists_isExteriorWelding h0
  have hw : ∀ ζ ∈ P.leafPoints, ∀ a : ℂ, fb ζ = a → a ≠ 0 ∧ F ζ = a⁻¹ :=
    fun ζ hζ a ha ↦ ((hFb ζ (mem_sphere_of_mem_leafPoints hζ)).2 a).1 ha
  refine h.isExtremalMap_of_leafPoints (h.nonempty_leafValues h0)
    ⟨h.differentiableOn, h.injOn, ?_, h0⟩ fun ζ hζ ↦ ?_
  · rintro z hz ⟨ζ, hζ, h1⟩
    obtain ⟨h2, h3⟩ := hw ζ hζ _ h1
    have hz0 : z ≠ 0 := by rintro rfl; exact h2 h0
    have : F ζ ∈ omitted F := by
      rw [← IsGluedMap.image_sphere hF.isGluedMap]
      exact ⟨ζ, mem_sphere_of_mem_leafPoints hζ, rfl⟩
    exact this ⟨z, ⟨hz, hz0⟩, by rw [h3, hFf z ⟨hz, hz0⟩]⟩
  · rcases hx : fb ζ with _ | a
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ⟨ζ, hζ, hx⟩, rfl⟩

/-- The structure of the extremal domain of Problem 2: the extremal map is a welding map. -/
theorem IsExtremalMap.exists_isWelding {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    {f : ℂ → ℂ} (hf : IsExtremalMap E f) :
    ∃ (n : ℕ) (P : NestedPartition n) (fb : ℂ → OnePoint ℂ), IsWelding P f fb ∧
      (∃ j, fb (P.node j) = OnePoint.infty) ∧
      (∀ a ∈ E, ∃ j, fb (P.node j) = (a : OnePoint ℂ)) ∧
      (∀ j, fb (P.node j) = OnePoint.infty ∨ (∃ a ∈ E, fb (P.node j) = (a : OnePoint ℂ)) ∨
        3 ≤ {i | fb (P.node i) = fb (P.node j)}.ncard) ∧
      ∀ ζ ∈ P.leafPoints, fb ζ = OnePoint.infty ∨ ∃ a ∈ E, fb ζ = (a : OnePoint ℂ) := by
  have h0 : (0 : ℂ) ∉ E := hf.toIsAdmissibleMap.zero_notMem
  have hK := (isExtremalMap_iff_aux hne hf.toIsAdmissibleMap).1 hf
  obtain ⟨hX, hsub⟩ := hf.toIsAdmissibleMap.isExteriorMap_inv
  have hnt : (insert 0 (Inv.inv '' E) : Set ℂ).Nontrivial := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨0, by simp, a⁻¹, by simp [ha], fun h ↦ h0 (by simpa [← inv_eq_zero.1 h.symm] using ha)⟩
  obtain ⟨-, n, P, G, hGF, hG, hnodes, h3, hleaf⟩ := hK.exists_isExteriorWelding
    ((hE.image _).insert 0) hnt hX hX.filledHull_omitted.symm
  have ho : omitted G = omitted fun z ↦ (f z)⁻¹ := omitted_congr hGF
  obtain ⟨g, fb, hg, hg0, -, hgG, hfb⟩ := hG.exists_isWelding (b := 0) (ho ▸ hsub (by simp))
  have hgf : ∀ z ∈ ball (0 : ℂ) 1, g z = f z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hg0, hf.map_zero]
    · rw [hgG z ⟨hz, hz0⟩, hGF ⟨hz, hz0⟩]; simp
  have hw : IsWelding P f fb :=
    ⟨hg.differentiableOn.congr fun z hz ↦ (hgf z hz).symm,
      fun x hx y hy hxy ↦ hg.injOn hx hy (by rw [hgf x hx, hgf y hy, hxy]), hg.continuousOn,
      fun z hz ↦ by rw [hg.eq_coe z hz, hgf z hz], hg.glue⟩
  have hn1 : ∀ j, P.node j ∈ sphere (0 : ℂ) 1 := fun j ↦ by simp [NestedPartition.node, norm_cis]
  have conv : ∀ ζ ∈ sphere (0 : ℂ) 1, G ζ ∈ insert 0 (Inv.inv '' E) →
      fb ζ = OnePoint.infty ∨ ∃ a ∈ E, fb ζ = (a : OnePoint ℂ) := by
    rintro ζ hζ (h | ⟨a, ha, h⟩)
    · exact Or.inl ((hfb ζ hζ).1 h)
    · have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
      refine Or.inr ⟨a, ha, ?_⟩
      rw [(hfb ζ hζ).2 (by rw [← h]; exact inv_ne_zero ha0), ← h]; simp
  refine ⟨n, P, fb, hw, ?_, fun a ha ↦ ?_, fun j ↦ ?_,
    fun ζ hζ ↦ conv ζ (mem_sphere_of_mem_leafPoints hζ) (hleaf ζ hζ)⟩
  · obtain ⟨j, hj⟩ := hnodes 0 (by simp)
    exact ⟨j, (hfb _ (hn1 j)).1 hj⟩
  · have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    obtain ⟨j, hj⟩ := hnodes a⁻¹ (by simp [ha])
    refine ⟨j, ?_⟩
    rw [(hfb _ (hn1 j)).2 (by rw [hj]; exact inv_ne_zero ha0), hj]; simp
  · rcases h3 j with h | h
    · rcases conv _ (hn1 j) h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (h.trans (ncard_le_ncard (fun i hi ↦ ?_) (toFinite _))))
      have hi : G (P.node i) = G (P.node j) := hi
      change fb (P.node i) = fb (P.node j)
      by_cases h : G (P.node j) = 0
      · rw [(hfb _ (hn1 j)).1 h, (hfb _ (hn1 i)).1 (hi.trans h)]
      · rw [(hfb _ (hn1 j)).2 h, (hfb _ (hn1 i)).2 (hi ▸ h), hi]

end PolyaTchebotarev
