/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Chebyshev

/-!
# The inverse of an exterior map

The inverse `Ψ` of an exterior map on its image, and the function `ψ z / z`, `ψ = Ψ_G ∘ F`, for
two exterior maps `F`, `G`. Used in `blueprint/M10_Variation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The inverse of an exterior map on the complement of the omitted set. -/
def extInv (F : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn F (ball 0 1 \ {0})

variable {F G : ℂ → ℂ} {c d : ℂ}

theorem isOpen_compl_omitted (h : IsExteriorMap F c) : IsOpen (omitted F)ᶜ :=
  h.isContinuum_omitted.isCompact.isClosed.isOpen_compl

theorem extInv_spec {w : ℂ} (hw : w ∈ (omitted F)ᶜ) :
    extInv F w ∈ ball (0 : ℂ) 1 \ {0} ∧ F (extInv F w) = w := by
  rw [omitted, compl_compl] at hw
  exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩

theorem apply_mem_compl_omitted {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    F z ∈ (omitted F)ᶜ := by
  rw [omitted, compl_compl]
  exact mem_image_of_mem F hz

theorem extInv_apply (h : IsExteriorMap F c) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    extInv F (F z) = z :=
  h.injOn.leftInvOn_invFunOn hz

/-- The inverse of an exterior map is holomorphic, with the expected derivative. -/
theorem hasDerivAt_extInv (h : IsExteriorMap F c) {w : ℂ} (hw : w ∈ (omitted F)ᶜ) :
    HasDerivAt (extInv F) (deriv F (extInv F w))⁻¹ w := by
  obtain ⟨hz, hFz⟩ := extInv_spec hw
  set z := extInv F w
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hs : HasStrictDerivAt F (deriv F z) z :=
    (h.differentiableOn.analyticAt (hDo.mem_nhds hz)).hasStrictDerivAt
  have hne := h.deriv_ne_zero hz
  have hinv := hs.to_localInverse hne
  rw [hFz] at hinv
  have hleft : hs.localInverse F (deriv F z) z hne w = z := by
    rw [← hFz]
    exact HasStrictFDerivAt.localInverse_apply_image _
  have hright : ∀ᶠ y in 𝓝 w, F (hs.localInverse F (deriv F z) z hne y) = y := by
    have := HasStrictFDerivAt.eventually_right_inverse (hs.hasStrictFDerivAt_equiv hne)
    rwa [hFz] at this
  have hmem : ∀ᶠ y in 𝓝 w, hs.localInverse F (deriv F z) z hne y ∈ ball (0 : ℂ) 1 \ {0} :=
    hinv.hasDerivAt.continuousAt.eventually_mem (by rw [hleft]; exact hDo.mem_nhds hz)
  refine hinv.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [hright, hmem] with y hy1 hy2
  rw [← extInv_apply h hy2, hy1]

theorem differentiableOn_extInv (h : IsExteriorMap F c) :
    DifferentiableOn ℂ (extInv F) (omitted F)ᶜ :=
  fun _ hw ↦ (hasDerivAt_extInv h hw).differentiableAt.differentiableWithinAt

/-- Large values of an exterior map are only taken near the origin. -/
theorem exists_forall_norm_lt (h : IsExteriorMap F c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ u ∈ ball (0 : ℂ) 1 \ {0}, R < ‖F u‖ → ‖u‖ < δ := by
  obtain ⟨hc, k, hk, hFk⟩ := h.hasSimplePole
  have hk0 : AnalyticAt ℂ k 0 := hk.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  set g : ℂ → ℂ := fun u ↦ u / (c + u * k u) with hg
  have hden : c + 0 * k 0 ≠ 0 := by simpa using hc
  have hks : HasStrictDerivAt k (deriv k 0) 0 := hk0.hasStrictDerivAt
  have hgs : HasStrictDerivAt g c⁻¹ 0 := by
    have := (hasStrictDerivAt_id (0 : ℂ)).div
      (((hasStrictDerivAt_id (0 : ℂ)).mul hks).const_add c) hden
    refine this.congr_deriv ?_
    simp
    field_simp
  have hmap := hgs.map_nhds_eq (inv_ne_zero hc)
  have hV : {u : ℂ | ‖u‖ < δ ∧ ‖u‖ < 1 ∧ c + u * k u ≠ 0} ∈ 𝓝 (0 : ℂ) := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ < min δ 1 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hδ one_pos)] with u hu
      exact mem_ball_zero_iff.1 hu
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), c + u * k u ≠ 0 :=
      (continuousAt_const.add (continuousAt_id.mul hk0.continuousAt)).eventually_ne hden
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1.trans_le (min_le_left _ _), hu1.trans_le (min_le_right _ _), hu2⟩
  have himg := image_mem_map (m := g) hV
  rw [hmap] at himg
  have hg0 : g 0 = 0 := by simp [hg]
  rw [hg0, Metric.mem_nhds_iff] at himg
  obtain ⟨η, hη, hsub⟩ := himg
  refine ⟨η⁻¹, fun u hu hlarge ↦ ?_⟩
  have hw0 : F u ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hη).trans hlarge)
  have hwη : (F u)⁻¹ ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hη hlarge
  obtain ⟨v, ⟨hvδ, hv1, -⟩, hgv⟩ := hsub hwη
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [hg0] at hgv
    exact inv_ne_zero hw0 hgv.symm
  have hvD : v ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 hv1, hv0⟩
  have hFv : F v = F u := by
    have hgv' : (g v)⁻¹ = F u := by rw [hgv, inv_inv]
    rw [hFk v hvD, ← hgv']
    simp only [hg, inv_div]
    field_simp
  rwa [← h.injOn hvD hu hFv]

/-- For an exterior map, `z * F z` tends to the residue. -/
theorem tendsto_mul_self (h : IsExteriorMap F c) :
    Tendsto (fun z ↦ z * F z) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨-, k, hk, hFk⟩ := h.hasSimplePole
  have hk0 : ContinuousAt k 0 :=
    (hk.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  have h1 : Tendsto (fun z ↦ c + z * k z) (𝓝[≠] 0) (𝓝 c) := by
    have : ContinuousAt (fun z ↦ c + z * k z) 0 :=
      continuousAt_const.add (continuousAt_id.mul hk0)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz0 hz1
  rw [hFk z ⟨hz1, hz0⟩, mul_add, mul_div_cancel₀ _ (show z ≠ 0 from hz0)]

/-- **The function `ψ z / z`.** If the values of the exterior map `F` near the origin are values of
the exterior map `G`, then `ψ = G⁻¹ ∘ F` extends holomorphically with `ψ 0 = 0` and
`ψ' 0 = d / c`, and it has no other zero. -/
theorem exists_quotient (hF : IsExteriorMap F c) (hG : IsExteriorMap G d) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (hmem : ∀ z ∈ ball (0 : ℂ) R \ {0}, F z ∈ (omitted G)ᶜ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) ∧
      g 0 = d / c ∧ ∀ z ∈ ball (0 : ℂ) R \ {0}, z * g z = extInv G (F z) := by
  set ψ : ℂ → ℂ := fun z ↦ extInv G (F z)
  set φ : ℂ → ℂ := Function.update ψ 0 0
  have hDR : ball (0 : ℂ) R \ {0} ⊆ ball (0 : ℂ) 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball hR1)
  have hψd : DifferentiableOn ℂ ψ (ball 0 R \ {0}) :=
    (differentiableOn_extInv hG).comp (hF.differentiableOn.mono hDR) hmem
  have hmemev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) R \ {0} := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hR)] with z hz0 hz1
    exact ⟨hz1, hz0⟩
  have hψ0 : Tendsto ψ (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_forall_norm_lt hG hδ
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), M < ‖F z‖ :=
      (tendsto_norm_cobounded_atTop.comp hF.tendsto_zero).eventually_gt_atTop M
    filter_upwards [h1, hmemev] with z hz hzm
    obtain ⟨hu, hGu⟩ := extInv_spec (hmem z hzm)
    rw [dist_zero_right]
    exact hM _ hu (by rwa [hGu])
  have hφψ : ∀ z, z ≠ 0 → φ z = ψ z := fun z hz ↦ Function.update_of_ne hz _ _
  have hφ0 : φ 0 = 0 := Function.update_self _ _ _
  have hφc : ContinuousAt φ 0 := continuousAt_update_same.2 hψ0
  have hφd : DifferentiableOn ℂ φ (ball 0 R) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds (0 : ℂ) hR)).1 ⟨?_, hφc⟩
    exact hψd.congr fun z hz ↦ hφψ z hz.2
  set g := dslope φ 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) hR)).2 hφd
  have hgne : ∀ z, z ≠ 0 → g z = ψ z / z := by
    intro z hz
    rw [hg, dslope_of_ne _ hz, slope_def_field, hφ0, hφψ z hz, sub_zero, sub_zero]
  have hmul : ∀ z ∈ ball (0 : ℂ) R \ {0}, z * g z = ψ z := by
    intro z hz
    rw [hgne z hz.2, mul_div_cancel₀ _ (show z ≠ 0 from hz.2)]
  have hg0 : g 0 = d / c := by
    have h1 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      (hgd.differentiableAt (ball_mem_nhds (0 : ℂ) hR)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hψ0' : Tendsto ψ (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hψ0, ?_⟩
      filter_upwards [hmemev] with z hzm
      exact (extInv_spec (hmem z hzm)).1.2
    have h2 : Tendsto (fun z ↦ (ψ z * G (ψ z)) / (z * F z)) (𝓝[≠] 0) (𝓝 (d / c)) :=
      ((tendsto_mul_self hG).comp hψ0').div (tendsto_mul_self hF) hF.hasSimplePole.1
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hmemev, (tendsto_mul_self hF).eventually_ne hF.hasSimplePole.1] with z hzm hzF
    have hz0 : z ≠ 0 := hzm.2
    have hFz : F z ≠ 0 := right_ne_zero_of_mul hzF
    rw [hgne z hz0, show G (ψ z) = F z from (extInv_spec (hmem z hzm)).2]
    field_simp
  refine ⟨g, hgd, fun z hz ↦ ?_, hg0, hmul⟩
  by_cases hz0 : z = 0
  · rw [hz0, hg0]
    exact div_ne_zero hG.hasSimplePole.1 hF.hasSimplePole.1
  · rw [hgne z hz0]
    exact div_ne_zero (extInv_spec (hmem z ⟨hz, hz0⟩)).1.2 hz0

end PolyaTchebotarev
