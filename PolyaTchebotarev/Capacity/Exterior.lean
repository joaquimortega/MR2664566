/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Koebe
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import TauCeti.Topology.FilledHull
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents

/-!
# Exterior maps

Exterior maps `F z = c / z + h z` of the disc and the continua `omitted F`: every continuum with
more than one point is, after filling its holes, the omitted set of an exterior map
(`exists_isExteriorMap`). The exterior map is determined by the omitted set up to a rotation
(`IsExteriorMap.exists_rotation`). The competitors of Problem 2 correspond to exterior maps by
`f ↦ 1 / f`.

See `blueprint/M07_Exterior.md`.

## Implementation notes

* One helper gives the holomorphic injection `1 / (F - a)` of the whole disc for an omitted value
  `a`. It is used for the connectedness of the omitted set, for Schwarz's lemma (where the map
  `G⁻¹ ∘ F` is read through `1 / (F - a)` and `1 / (G - a)`) and for Problem 2.
* `exists_forall_mem`: the compact set of the values outside `U` that lie in a large disc is
  covered by the open sets `F ({0 < ‖z‖ < r})`.
* `exists_isExteriorMap`: the map is `a + 1 / f`, with `f` the Riemann map of the disc onto the
  inversion `{0} ∪ {1 / (w - a) | w ∉ filledHull K}`. That set is simply connected because a
  bounded component of its complement would give a relatively clopen proper subset of the hull.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The punctured unit disc is connected. -/
private lemma isConnected_punctured : IsConnected (ball (0 : ℂ) 1 \ {0}) := by
  refine ⟨⟨2⁻¹, by norm_num⟩, ?_⟩
  rw [← closedBall_zero]
  exact TauCeti.Complex.isPreconnected_ball_diff_closedBall le_rfl 1

/-- An injective holomorphic function on a bounded open set is not onto the plane. -/
private lemma image_ne_univ_of_isBounded {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    f '' U ≠ univ := by
  intro h
  set g := Function.invFunOn f U
  have hgd : Differentiable ℂ g := by
    rw [← differentiableOn_univ, ← h]
    exact DifferentiableOn.invFunOn hf hU hinj
  have hgm (w : ℂ) : g w ∈ U ∧ f (g w) = w :=
    Function.invFunOn_pos (show w ∈ f '' U from h.symm ▸ mem_univ w)
  have hgb : Bornology.IsBounded (range g) :=
    hb.subset (range_subset_iff.2 fun w ↦ (hgm w).1)
  have h01 := hgd.apply_eq_apply_of_bounded hgb 0 1
  have := congrArg f h01
  rw [(hgm 0).2, (hgm 1).2] at this
  exact zero_ne_one this

/-- If `f` is holomorphic and injective in the disc and `f 0 = 0`, then `1 / f + a` has a simple
pole at the origin and is injective in the punctured disc. -/
private lemma isExteriorMap_inv_add {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (h0 : f 0 = 0) (a : ℂ) :
    IsExteriorMap (fun z ↦ (f z)⁻¹ + a) (deriv f 0)⁻¹ := by
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hz0
  set m := dslope f 0
  have hmd : DifferentiableOn ℂ m (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hf
  have hfm (z : ℂ) : z * m z = f z := by
    have := sub_smul_dslope f 0 z
    rwa [sub_zero, smul_eq_mul, h0, sub_zero] at this
  have hm0 : m 0 = deriv f 0 := dslope_same f 0
  have hmne : ∀ z ∈ ball (0 : ℂ) 1, m z ≠ 0 := by
    intro z hz h
    by_cases hz' : z = 0
    · rw [hz', hm0] at h
      exact hd h
    · have h1 := hfm z
      rw [h, mul_zero] at h1
      exact hz' (hinj hz hz0 (h1.symm.trans h0.symm))
  set k := fun z ↦ (m z)⁻¹ with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := hmd.inv hmne
  refine ⟨⟨inv_ne_zero hd, fun z ↦ dslope k 0 z + a,
    ((differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hkd).add_const a, fun z hz ↦ ?_⟩, ?_⟩
  · have hz' : z ≠ 0 := hz.2
    have h1 := sub_smul_dslope k 0 z
    rw [sub_zero, smul_eq_mul] at h1
    have h2 : (f z)⁻¹ = k z / z := by rw [← hfm z, mul_inv, hk, div_eq_inv_mul]
    have h3 : k 0 = (deriv f 0)⁻¹ := by rw [hk]; exact congrArg _ hm0
    have h4 : dslope k 0 z = k z / z - (deriv f 0)⁻¹ / z := by
      rw [← h3, ← sub_div, ← h1, mul_div_cancel_left₀ _ hz']
    simp only [h2, h4]
    ring
  · intro x hx y hy hxy
    exact hinj hx.1 hy.1 (inv_injective (add_right_cancel hxy))

namespace IsExteriorMap

variable {F G : ℂ → ℂ} {c d : ℂ}

/-- An exterior map is holomorphic in the punctured disc. -/
theorem differentiableOn (h : IsExteriorMap F c) : DifferentiableOn ℂ F (ball 0 1 \ {0}) := by
  obtain ⟨-, H, hH, heq⟩ := h.hasSimplePole
  exact (((differentiableOn_const c).div differentiableOn_id
    fun z (hz : z ∈ ball (0 : ℂ) 1 \ {0}) ↦ hz.2).add (hH.mono sdiff_subset)).congr heq

/-- The derivative of an exterior map does not vanish. -/
theorem deriv_ne_zero (h : IsExteriorMap F c) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    deriv F z ≠ 0 := by
  exact TauCeti.deriv_ne_zero_of_injOn h.differentiableOn
    (isOpen_ball.sdiff isClosed_singleton) h.injOn hz

/-- An exterior map tends to infinity at the origin. -/
theorem tendsto_zero (h : IsExteriorMap F c) : Tendsto F (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
  obtain ⟨hc, H, hH, heq⟩ := h.hasSimplePole
  refine (tendsto_div_add_cobounded (hH.continuousOn.continuousAt (ball_mem_nhds 0 one_pos))
    hc).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
    with z hz1 hz0
  exact (heq z ⟨hz1, hz0⟩).symm

/-- The image of an open subset of the punctured disc is open. -/
private lemma isOpen_image (h : IsExteriorMap F c) {s : Set ℂ} (hs : IsOpen s)
    (hsub : s ⊆ ball 0 1 \ {0}) : IsOpen (F '' s) := by
  have hD : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  rcases (h.differentiableOn.analyticOnNhd hD).is_constant_or_isOpen
    isConnected_punctured.isPreconnected with ⟨w, hw⟩ | ho
  · have h2 : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by norm_num
    have h4 : (4⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by norm_num
    have := h.injOn h2 h4 ((hw _ h2).trans (hw _ h4).symm)
    norm_num at this
  · exact ho s hsub hs

private lemma isOpen_image_punctured_ball (h : IsExteriorMap F c) {r : ℝ} (hr : r ≤ 1) :
    IsOpen (F '' (ball 0 r \ {0})) :=
  h.isOpen_image (isOpen_ball.sdiff isClosed_singleton)
    (sdiff_subset_sdiff_left (ball_subset_ball hr))

/-- Every punctured neighbourhood of the origin is mapped onto a neighbourhood of infinity. -/
lemma exists_forall_mem_image (h : IsExteriorMap F c) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → w ∈ F '' (ball 0 r \ {0}) := by
  obtain ⟨hc, H, hH, heq⟩ := h.hasSimplePole
  set g : ℂ → ℂ := fun z ↦ z / (c + z * H z) with hg
  have hHa : AnalyticAt ℂ H 0 := hH.analyticAt (ball_mem_nhds 0 one_pos)
  have hga : AnalyticAt ℂ g 0 :=
    analyticAt_id.div (analyticAt_const.add (analyticAt_id.mul hHa)) (by simpa using hc)
  have hgd : deriv g 0 = c⁻¹ := by
    have d := (hasDerivAt_id (0 : ℂ)).div
      (((hasDerivAt_id (0 : ℂ)).mul hHa.differentiableAt.hasDerivAt).const_add c)
      (by simpa using hc)
    refine (d.congr_deriv ?_).deriv
    simp only [Pi.mul_apply, id_eq, zero_mul, add_zero, sub_zero, one_mul]
    rw [sq, div_mul_cancel_left₀ hc]
  have hmap := hga.hasStrictDerivAt.map_nhds_eq (hgd ▸ inv_ne_zero hc)
  have h1 : g '' ball 0 (min r 1) ∈ 𝓝 (0 : ℂ) := by
    have : g 0 = 0 := by simp [hg]
    rw [← this, ← hmap, this]
    exact image_mem_map (ball_mem_nhds (0 : ℂ) (lt_min hr one_pos))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨δ⁻¹, fun w hw ↦ ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans hw)
  have hwδ : w⁻¹ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hδ hw
  obtain ⟨z, hz, hgz⟩ := hδsub hwδ
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [hg, zero_div] at hgz
    exact inv_ne_zero hw0 hgz.symm
  refine ⟨z, ⟨ball_subset_ball (min_le_left _ _) hz, hz0⟩, ?_⟩
  rw [heq z ⟨ball_subset_ball (min_le_right _ _) hz, hz0⟩]
  have e : c / z + H z = (g z)⁻¹ := by
    rw [hg, inv_div]
    field_simp
  rw [e, hgz, inv_inv]

/-- Large values of an exterior map are only taken near the origin. -/
theorem exists_forall_norm_lt (h : IsExteriorMap F c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ u ∈ ball (0 : ℂ) 1 \ {0}, R < ‖F u‖ → ‖u‖ < δ := by
  obtain ⟨R, hR⟩ := h.exists_forall_mem_image (lt_min hδ one_pos)
  refine ⟨R, fun u hu hlarge ↦ ?_⟩
  obtain ⟨v, hv, hvu⟩ := hR _ hlarge
  have := h.injOn ⟨ball_subset_ball (min_le_right _ _) hv.1, hv.2⟩ hu hvu
  exact this ▸ (mem_ball_zero_iff.1 hv.1).trans_le (min_le_left _ _)

private lemma isClosed_omitted (h : IsExteriorMap F c) : IsClosed (omitted F) :=
  (h.isOpen_image_punctured_ball le_rfl).isClosed_compl

private lemma isBounded_omitted (h : IsExteriorMap F c) : Bornology.IsBounded (omitted F) := by
  obtain ⟨R, hR⟩ := h.exists_forall_mem_image one_pos
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact not_lt.1 fun hlt ↦ hw (hR w hlt)

private lemma nonempty_omitted (h : IsExteriorMap F c) : (omitted F).Nonempty := by
  rw [omitted, nonempty_compl]
  exact image_ne_univ_of_isBounded (isOpen_ball.sdiff isClosed_singleton)
    (isBounded_ball.subset sdiff_subset) h.differentiableOn h.injOn

/-- For an omitted value `a`, the function `1 / (F - a)` is holomorphic and injective in the whole
disc. -/
private lemma exists_inv_sub (h : IsExteriorMap F c) {a : ℂ} (ha : a ∈ omitted F) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      HasDerivAt f c⁻¹ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, f z = (F z - a)⁻¹ := by
  obtain ⟨hc, H, hH, heq⟩ := h.hasSimplePole
  set f : ℂ → ℂ := fun z ↦ z / (c + z * (H z - a))
  have hfF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, f z = (F z - a)⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have e : F z - a = (c + z * (H z - a)) / z := by
      rw [heq z hz]
      field_simp
      ring
    rw [e, inv_div]
  have hf0 : f 0 = 0 := by simp [f]
  have hFa : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z - a ≠ 0 := fun z hz h0 ↦
    ha ⟨z, hz, sub_eq_zero.1 h0⟩
  have hden : ∀ z ∈ ball (0 : ℂ) 1, c + z * (H z - a) ≠ 0 := by
    intro z hz h0
    by_cases hz0 : z = 0
    · rw [hz0, zero_mul, add_zero] at h0
      exact hc h0
    · have h1 := hfF z ⟨hz, hz0⟩
      simp only [f, h0, div_zero] at h1
      exact inv_ne_zero (hFa z ⟨hz, hz0⟩) h1.symm
  refine ⟨f, differentiableOn_id.div
    ((differentiableOn_id.mul (hH.sub_const a)).const_add c) hden, ?_, hf0, ?_, hfF⟩
  · have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := fun z hz hz0 ↦ by
      rw [hfF z ⟨hz, hz0⟩]
      exact inv_ne_zero (hFa z ⟨hz, hz0⟩)
    intro x hx y hy hxy
    by_cases hx0 : x = 0
    · by_contra hxy'
      refine hne y hy (fun hy0 ↦ hxy' (hx0.trans hy0.symm)) ?_
      rw [← hxy, hx0, hf0]
    by_cases hy0 : y = 0
    · exact absurd (hxy.trans (by rw [hy0, hf0])) (hne x hx hx0)
    rw [hfF x ⟨hx, hx0⟩, hfF y ⟨hy, hy0⟩] at hxy
    exact h.injOn ⟨hx, hx0⟩ ⟨hy, hy0⟩ (sub_left_injective (inv_injective hxy))
  · have d := (hasDerivAt_id (0 : ℂ)).div
      (((hasDerivAt_id (0 : ℂ)).mul
        ((hH.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.sub_const a)).const_add c)
      (by simpa using hc)
    refine d.congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, zero_mul, add_zero, sub_zero, one_mul]
    rw [sq, div_mul_cancel_left₀ hc]

/-- The omitted set of an exterior map is a continuum. -/
theorem isContinuum_omitted (h : IsExteriorMap F c) : IsContinuum (omitted F) := by
  have hcpt : IsCompact (omitted F) :=
    Metric.isCompact_of_isClosed_isBounded h.isClosed_omitted h.isBounded_omitted
  refine ⟨hcpt, h.nonempty_omitted, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed h.isClosed_omitted]
  intro u v hu hv hsub huv
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨b, hb, hbu⟩, a, ha, hav⟩ := hcon
  have hbv : b ∈ v := (hsub hb).resolve_left hbu
  obtain ⟨f, hfd, hfinj, hf0, -, hfF⟩ := h.exists_inv_sub ha
  set D' := f '' ball 0 1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected (nonempty_ball.2 one_pos)
  have hD'sc : IsSimplyConnected D' :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hsc hfd hfinj
  have hD'o : IsOpen D' := by
    rcases (hfd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    · have h2 : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
      have := hfinj h2 h0 ((hw _ h2).trans (hw _ h0).symm)
      norm_num at this
    · exact ho _ subset_rfl isOpen_ball
  -- the complement of `D'` consists of the `u ≠ 0` with `a + u⁻¹` omitted
  have hcompl (x : ℂ) : x ∉ D' ↔ x ≠ 0 ∧ a + x⁻¹ ∈ omitted F := by
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun e ↦ hx ⟨0, h0, hf0.trans e.symm⟩
      refine ⟨hx0, fun ⟨z, hz, hFz⟩ ↦ hx ⟨z, hz.1, ?_⟩⟩
      rw [hfF z hz, hFz, add_sub_cancel_left, inv_inv]
    · rintro ⟨hx0, hx⟩ ⟨z, hz, rfl⟩
      have hz0 : z ≠ 0 := fun e ↦ hx0 (by rw [e, hf0])
      refine hx ⟨z, ⟨hz, hz0⟩, ?_⟩
      rw [hfF z ⟨hz, hz0⟩, inv_inv, add_sub_cancel]
  set K2 := (fun w ↦ (w - a)⁻¹) '' (omitted F ∩ v)
  have haK : ∀ w ∈ omitted F ∩ v, w - a ≠ 0 := fun w hw e ↦
    hav ((sub_eq_zero.1 e) ▸ hw.2)
  have hK2c : IsCompact K2 :=
    (hcpt.inter_right hv).image_of_continuousOn
      ((continuousOn_id.sub continuousOn_const).inv₀ haK)
  set C1 := {x : ℂ | x ≠ 0 ∧ a + x⁻¹ ∈ omitted F ∩ u}
  have hC1c : IsClosed C1 := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    have hxD : x ∉ D' := by
      have : closure C1 ⊆ D'ᶜ :=
        closure_minimal (fun y hy ↦ (hcompl y).2 ⟨hy.1, hy.2.1⟩) hD'o.isClosed_compl
      exact this hx
    have hx0 := ((hcompl x).1 hxD).1
    refine ⟨hx0, ?_⟩
    have hcont : ContinuousAt (fun y : ℂ ↦ a + y⁻¹) x :=
      continuousAt_const.add (continuousAt_inv₀ hx0)
    have := hcont.continuousWithinAt.mem_closure (t := omitted F ∩ u) hx fun y hy ↦ hy.2
    rwa [(h.isClosed_omitted.inter hu).closure_eq] at this
  have hK2C1 : K2 ⊆ C1ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    have := hmem.2.2
    rw [inv_inv, add_sub_cancel] at this
    exact disjoint_left.1 huv this hw.2
  obtain ⟨W, hWo, hKW, hWC, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK2c hC1c.isOpen_compl hK2C1
  have hfrW : frontier W ⊆ D' := by
    intro x hx
    by_contra hxD
    obtain ⟨hx0, hxO⟩ := (hcompl x).1 hxD
    rcases hsub hxO with hxu | hxv
    · exact hWC (frontier_subset_closure hx) ⟨hx0, hxO, hxu⟩
    · rw [hWo.frontier_eq] at hx
      refine hx.2 (hKW ⟨a + x⁻¹, ⟨hxO, hxv⟩, ?_⟩)
      simp only [add_sub_cancel_left, inv_inv]
  have hbK : (b - a)⁻¹ ∈ K2 := ⟨b, ⟨hb, hbv⟩, rfl⟩
  have hbD : (b - a)⁻¹ ∈ D' := by
    refine hD'sc.filledHull_subset hD'o (TauCeti.filledHull_mono hfrW ?_)
    exact TauCeti.subset_filledHull_of_frontier_subset (hWc.isBounded.subset subset_closure)
      subset_rfl (hKW hbK)
  have hba : b - a ≠ 0 := haK b ⟨hb, hbv⟩
  refine ((hcompl _).2 ⟨inv_ne_zero hba, ?_⟩) hbD
  rwa [inv_inv, add_sub_cancel]

/-- The omitted set of an exterior map has more than one point. -/
theorem nontrivial_omitted (h : IsExteriorMap F c) : (omitted F).Nontrivial := by
  obtain ⟨a, ha⟩ := h.nonempty_omitted
  refine (nontrivial_iff_ne_singleton ha).2 fun hO ↦ ?_
  obtain ⟨f, hfd, hfinj, hf0, -, hfF⟩ := h.exists_inv_sub ha
  refine image_ne_univ_of_isBounded isOpen_ball isBounded_ball hfd hfinj
    (eq_univ_of_forall fun x ↦ ?_)
  by_cases hx : x = 0
  · exact ⟨0, mem_ball_self one_pos, hf0.trans hx.symm⟩
  have hmem : a + x⁻¹ ∉ omitted F := by
    rw [hO, mem_singleton_iff, add_eq_left]
    exact inv_ne_zero hx
  obtain ⟨z, hz, hFz⟩ := not_not.1 hmem
  refine ⟨z, hz.1, ?_⟩
  rw [hfF z hz, hFz, add_sub_cancel_left, inv_inv]

/-- The image of an exterior map is connected. -/
theorem isConnected_image (h : IsExteriorMap F c) : IsConnected (F '' (ball 0 1 \ {0})) :=
  isConnected_punctured.image F h.differentiableOn.continuousOn

/-- The complement of the omitted set of an exterior map has no bounded component. -/
theorem filledHull_omitted (h : IsExteriorMap F c) :
    TauCeti.filledHull (omitted F) = omitted F := by
  refine Subset.antisymm (fun x hx ↦ ?_) TauCeti.subset_filledHull
  by_contra hxO
  have hcompl : (omitted F)ᶜ = F '' (ball 0 1 \ {0}) := compl_compl _
  rw [TauCeti.mem_filledHull_iff] at hx
  have hsub : (omitted F)ᶜ ⊆ connectedComponentIn (omitted F)ᶜ x :=
    (hcompl ▸ h.isConnected_image.isPreconnected).subset_connectedComponentIn hxO subset_rfl
  have : Bornology.IsBounded (univ : Set ℂ) := by
    rw [← union_compl_self (omitted F)]
    exact h.isBounded_omitted.union (hx.subset hsub)
  exact NormedSpace.unbounded_univ ℂ ℂ this

/-- The values near the circle are near the frontier of the omitted set. -/
theorem exists_forall_mem (h : IsExteriorMap F c) {U : Set ℂ} (hU : IsOpen U)
    (hf : frontier (omitted F) ⊆ U) : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z, r < ‖z‖ → ‖z‖ < 1 → F z ∈ U := by
  obtain ⟨R, hR⟩ := h.exists_forall_mem_image (r := 2⁻¹) (by norm_num)
  -- the values outside `U` and inside a big disc form a compact subset of the image
  set T := closure (omitted F)ᶜ ∩ Uᶜ ∩ closedBall (0 : ℂ) R
  have hTc : IsCompact T :=
    (isCompact_closedBall 0 R).inter_left (isClosed_closure.inter hU.isClosed_compl)
  have hTsub : T ⊆ ⋃ r : Ioo (0 : ℝ) 1, F '' (ball 0 r \ {0}) := by
    rintro w ⟨⟨hw1, hwU⟩, -⟩
    have hwO : w ∉ omitted F := fun hwO ↦ by
      refine hwU (hf ?_)
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hwO, hw1⟩
    obtain ⟨z, hz, rfl⟩ := not_not.1 hwO
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
    have hr : (‖z‖ + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [norm_nonneg z], by linarith⟩
    refine mem_iUnion.2 ⟨⟨_, hr⟩, z, ⟨?_, hz.2⟩, rfl⟩
    rw [mem_ball_zero_iff]
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨2⁻¹, by norm_num⟩⟩
  obtain ⟨⟨r, hr⟩, hrsub⟩ := hTc.elim_directed_cover _
    (fun r : Ioo (0 : ℝ) 1 ↦ h.isOpen_image_punctured_ball r.property.2.le) hTsub
    (Monotone.directed_le fun r s hrs ↦
      image_mono (sdiff_subset_sdiff_left (ball_subset_ball (show (r : ℝ) ≤ s from hrs))))
  refine ⟨max r 2⁻¹, ⟨lt_max_of_lt_left hr.1, max_lt hr.2 (by norm_num)⟩, fun z hzr hz1 ↦ ?_⟩
  by_contra hzU
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((lt_max_of_lt_left hr.1).trans hzr)
  have hzD : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 hz1, hz0⟩
  -- a point of a smaller punctured disc with the same value is `z` itself
  have key (s : ℝ) (hs : s ≤ 1) (hzs : s < ‖z‖) : F z ∉ F '' (ball 0 s \ {0}) := by
    rintro ⟨y, hy, hyz⟩
    have := h.injOn ⟨ball_subset_ball hs hy.1, hy.2⟩ hzD hyz
    exact lt_asymm hzs (mem_ball_zero_iff.1 (this ▸ hy.1))
  have hzT : F z ∈ T := by
    refine ⟨⟨subset_closure fun hO ↦ hO ⟨z, hzD, rfl⟩, hzU⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 fun hlt ↦
      key 2⁻¹ (by norm_num) ((le_max_right _ _).trans_lt hzr) (hR _ hlt)
  exact key r hr.2.le ((le_max_left _ _).trans_lt hzr) (hrsub hzT)

/-- Points that leave every compact subset of the image come from points that tend to the circle. -/
theorem exists_forall_lt_norm (h : IsExteriorMap F c) {r : ℝ} (hr : r < 1) :
    ∃ U, IsOpen U ∧ omitted F ⊆ U ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z ∈ U → r < ‖z‖ := by
  have hsub : closedBall (0 : ℂ) r \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (closedBall_subset_ball hr)
  have hclosed : IsClosed (F '' (closedBall 0 r \ {0})) :=
    isClosed_image_sdiff_zero (isCompact_closedBall 0 r)
      (h.differentiableOn.continuousOn.mono hsub) h.tendsto_zero
  refine ⟨(F '' (closedBall 0 r \ {0}))ᶜ, hclosed.isOpen_compl, ?_, fun z hz hzU ↦ ?_⟩
  · refine compl_subset_compl.2 (image_mono (sdiff_subset_sdiff_left ?_))
    exact closedBall_subset_ball hr
  · exact not_le.1 fun hle ↦ hzU ⟨z, ⟨mem_closedBall_zero_iff.2 hle, hz.2⟩, rfl⟩

/-- If the omitted set has no interior points and `F` is continuous on the closed disc, the omitted
set is the image of the circle. -/
theorem image_sphere (h : IsExteriorMap F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    (hint : interior (omitted F) = ∅) : F '' sphere 0 1 = omitted F := by
  have hsph : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} := fun ζ hζ ↦
    ⟨sphere_subset_closedBall hζ, fun h0 ↦ by
      rw [mem_singleton_iff] at h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hζ
      exact zero_ne_one hζ⟩
  refine Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨ζ, hζ, rfl⟩ ⟨z₀, hz₀, hz⟩
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀.1
    set r := (‖z₀‖ + 1) / 2 with hr
    have hr1 : r < 1 := by linarith
    have hz₀r : z₀ ∈ ball (0 : ℂ) r \ {0} := ⟨by rw [mem_ball_zero_iff]; linarith, hz₀.2⟩
    have hV := (h.isOpen_image_punctured_ball hr1.le).mem_nhds ⟨z₀, hz₀r, hz⟩
    have h1 := (hcont ζ (hsph hζ)).preimage_mem_nhdsWithin hV
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact sphere_subset_closedBall hζ
    obtain ⟨y, hy1, hyd⟩ := Metric.mem_closure_iff.1 hcl (min δ (1 - r))
      (lt_min hδ (sub_pos.2 hr1))
    have hyr : r < ‖y‖ := by
      have h2 := norm_le_norm_add_norm_sub' ζ y
      rw [← dist_eq_norm] at h2
      linarith [hyd.trans_le (min_le_right _ _)]
    have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [norm_nonneg z₀]) hyr)
    have hyV : F y ∈ F '' (ball 0 r \ {0}) := by
      refine hδsub ⟨?_, ball_subset_closedBall hy1, hy0⟩
      rw [mem_ball, dist_comm]
      exact hyd.trans_le (min_le_left _ _)
    obtain ⟨x, hx, hxy⟩ := hyV
    have := h.injOn ⟨ball_subset_ball hr1.le hx.1, hx.2⟩ ⟨hy1, hy0⟩ hxy
    exact lt_asymm hyr (mem_ball_zero_iff.1 (this ▸ hx.1))
  · have hcl : IsClosed (F '' (closedBall 0 1 \ {0})) :=
      isClosed_image_sdiff_zero (isCompact_closedBall 0 1) hcont h.tendsto_zero
    have hwcl : w ∈ closure (F '' (ball 0 1 \ {0})) := by
      by_contra hcon
      have : (closure (F '' (ball 0 1 \ {0})))ᶜ ⊆ interior (omitted F) :=
        interior_maximal (compl_subset_compl.2 subset_closure) isClosed_closure.isOpen_compl
      rw [hint] at this
      exact this hcon
    obtain ⟨z, hz, rfl⟩ : w ∈ F '' (closedBall 0 1 \ {0}) :=
      closure_minimal (image_mono (sdiff_subset_sdiff_left ball_subset_closedBall)) hcl hwcl
    refine ⟨z, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 hz.1) (not_lt.1 fun hlt ↦ hw ?_)
    exact ⟨z, ⟨mem_ball_zero_iff.2 hlt, hz.2⟩, rfl⟩

/-- If `G` omits less than `F`, then `F = G ∘ φ` with `φ` a self-map of the disc fixing the
origin; here stated for the functions `1 / (F - a)` and `1 / (G - a)`. -/
private lemma exists_transition (hF : IsExteriorMap F c) (hG : IsExteriorMap G d)
    (hsub : omitted G ⊆ omitted F) {a : ℂ} (ha : a ∈ omitted G) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1) ∧ φ 0 = 0 ∧
      deriv φ 0 = d / c ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, φ z ≠ 0 ∧ G (φ z) = F z := by
  obtain ⟨f, hfd, -, hf0, hf', hfF⟩ := hF.exists_inv_sub (hsub ha)
  obtain ⟨g, hgd, hginj, hg0, hg', hgG⟩ := hG.exists_inv_sub ha
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ g '' ball 0 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · exact ⟨0, h0, by rw [hz0, hf0, hg0]⟩
    have hFz : F z ∈ G '' (ball 0 1 \ {0}) := by
      by_contra hcon
      exact hsub hcon ⟨z, ⟨hz, hz0⟩, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hFz
    exact ⟨y, hy.1, by rw [hgG y hy, hfF z ⟨hz, hz0⟩, hyz]⟩
  set φ := Function.invFunOn g (ball 0 1) ∘ f
  have hφm : MapsTo φ (ball 0 1) (ball 0 1) := fun z hz ↦ Function.invFunOn_mem (hfg z hz)
  have hgφ : ∀ z ∈ ball (0 : ℂ) 1, g (φ z) = f z := fun z hz ↦ Function.invFunOn_eq (hfg z hz)
  have hφd : DifferentiableOn ℂ φ (ball 0 1) :=
    (DifferentiableOn.invFunOn hgd isOpen_ball hginj).comp hfd hfg
  have hφ0 : φ 0 = 0 := hginj (hφm h0) h0 (by rw [hgφ 0 h0, hf0, hg0])
  refine ⟨φ, hφd, hφm, hφ0, ?_, fun z hz ↦ ?_⟩
  · have dφ := (hφd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    have dg : HasDerivAt g d⁻¹ (φ 0) := by rwa [hφ0]
    have e : g ∘ φ =ᶠ[𝓝 0] f := eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) hgφ
    have h1 := ((dg.comp 0 dφ).congr_of_eventuallyEq e.symm).unique hf'
    have hd : d ≠ 0 := hG.hasSimplePole.1
    rw [div_eq_mul_inv, ← h1, mul_inv_cancel_left₀ hd]
  · have hne : φ z ≠ 0 := by
      intro e
      have h1 := hgφ z hz.1
      rw [e, hg0, hfF z hz, eq_comm, inv_eq_zero, sub_eq_zero] at h1
      exact hsub ha ⟨z, hz, h1⟩
    refine ⟨hne, ?_⟩
    have h1 := hgφ z hz.1
    rw [hgG _ ⟨hφm hz.1, hne⟩, hfF z hz] at h1
    exact sub_left_injective (inv_injective h1)

/-- **Schwarz's lemma** for exterior maps. -/
theorem norm_le_of_omitted_subset (hF : IsExteriorMap F c) (hG : IsExteriorMap G d)
    (hsub : omitted G ⊆ omitted F) : ‖d‖ ≤ ‖c‖ := by
  obtain ⟨a, ha⟩ := hG.nonempty_omitted
  obtain ⟨φ, hφd, hφm, hφ0, hφ', -⟩ := hF.exists_transition hG hsub ha
  have h1 : ‖deriv φ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hφd ?_ one_pos
    rw [hφ0]
    exact hφm.mono_right ball_subset_closedBall
  rwa [hφ', norm_div, div_le_one (norm_pos_iff.2 hF.hasSimplePole.1)] at h1

/-- The exterior map is determined by the omitted set, up to a rotation. -/
theorem exists_rotation (hF : IsExteriorMap F c) (hG : IsExteriorMap G d)
    (h : omitted G = omitted F) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = F (u * z) := by
  obtain ⟨a, ha⟩ := hG.nonempty_omitted
  obtain ⟨φ, hφd, hφm, hφ0, hφ', hφF⟩ := hF.exists_transition hG h.subset ha
  have hc : c ≠ 0 := hF.hasSimplePole.1
  have hdc : ‖d‖ = ‖c‖ :=
    le_antisymm (hF.norm_le_of_omitted_subset hG h.subset)
      (hG.norm_le_of_omitted_subset hF h.symm.subset)
  set u := d / c with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, hdc, div_self (norm_ne_zero_iff.2 hc)]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- equality in Schwarz's lemma
  obtain ⟨C, -, hC⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    (f := φ) (c := 0) (R₁ := 1) (R₂ := 1) hφd
    (by rw [hφ0]; exact hφm.mono_right ball_subset_closedBall)
    ⟨0, h0, by rw [dslope_same, hφ', hu1, div_one]⟩
  have hφu : ∀ z ∈ ball (0 : ℂ) 1, φ z = u * z := by
    have hCu : C = u := by
      have e : φ =ᶠ[𝓝 0] fun z ↦ z * C := by
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
        simpa [hφ0] using hC hz
      have d1 : HasDerivAt (fun z : ℂ ↦ z * C) C 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const C
      rw [← hφ', e.deriv_eq, d1.deriv]
    intro z hz
    have := hC hz
    simpa [hφ0, hCu, mul_comm] using this
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hu1.symm ▸ one_pos)
  refine ⟨u⁻¹, by rw [norm_inv, hu1, inv_one], fun z hz ↦ ?_⟩
  have hz' : u⁻¹ * z ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, mul_ne_zero (inv_ne_zero hu0) hz.2⟩
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hu1, inv_one, one_mul]
    exact mem_ball_zero_iff.1 hz.1
  have h1 := (hφF _ hz').2
  rwa [hφu _ hz'.1, mul_inv_cancel_left₀ hu0] at h1

end IsExteriorMap

/-- The filled hull of a continuum is a continuum. -/
lemma isContinuum_filledHull {K : Set ℂ} (hK : IsContinuum K) :
    IsContinuum (TauCeti.filledHull K) := by
  have hKc : IsClosed K := hK.isCompact.isClosed
  refine ⟨Metric.isCompact_of_isClosed_isBounded hKc.isClosed_filledHull
    (TauCeti.isBounded_filledHull.2 hK.isCompact.isBounded),
    hK.isConnected.nonempty.mono TauCeti.subset_filledHull, ?_⟩
  obtain ⟨k₀, hk₀⟩ := hK.isConnected.nonempty
  refine isPreconnected_of_forall k₀ fun x hx ↦ ?_
  by_cases hxK : x ∈ K
  · exact ⟨K, TauCeti.subset_filledHull, hk₀, hxK, hK.isConnected.isPreconnected⟩
  set C := connectedComponentIn Kᶜ x
  have hxC : x ∈ C := mem_connectedComponentIn hxK
  have hCH : C ⊆ TauCeti.filledHull K := fun y hy ↦
    (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hy).2 hx
  have hCc : closure C ⊆ TauCeti.filledHull K :=
    closure_minimal hCH hKc.isClosed_filledHull
  -- the closure of the bounded component meets `K`
  have hmeet : (K ∩ closure C).Nonempty := by
    by_contra hcon
    have h1 : closure C ⊆ C :=
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure hxC) fun y hy hyK ↦ hcon ⟨y, hyK, hy⟩
    have h2 : IsClopen C :=
      ⟨closure_subset_iff_isClosed.1 h1, hKc.isOpen_compl.connectedComponentIn⟩
    have h3 : k₀ ∈ C := by
      rw [h2.eq_univ ⟨x, hxC⟩]
      exact mem_univ _
    exact connectedComponentIn_subset _ _ h3 hk₀
  exact ⟨K ∪ closure C, union_subset TauCeti.subset_filledHull hCc, Or.inl hk₀,
    Or.inr (subset_closure hxC),
    hK.isConnected.isPreconnected.union' hmeet isPreconnected_connectedComponentIn.closure⟩

/-- The frontier of the filled hull of a continuum lies in the continuum. -/
lemma frontier_filledHull_subset {K : Set ℂ} (hK : IsContinuum K) :
    frontier (TauCeti.filledHull K) ⊆ K := by
  intro x hx
  have hKc : IsClosed K := hK.isCompact.isClosed
  rw [hKc.isClosed_filledHull.frontier_eq] at hx
  by_contra hxK
  exact hx.2 (interior_maximal sdiff_subset hKc.isOpen_filledHull_sdiff ⟨hx.1, hxK⟩)

/-- Membership in the inversion `{0} ∪ {1 / (w - a) | w ∉ H}` of the complement of `H`. -/
private lemma mem_insert_zero_image_inv_sub {H : Set ℂ} {a u : ℂ} :
    u ∈ insert 0 ((fun w ↦ (w - a)⁻¹) '' Hᶜ) ↔ u = 0 ∨ a + u⁻¹ ∉ H := by
  refine or_congr_right' fun hu ↦ ⟨?_, fun h ↦ ⟨a + u⁻¹, h, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [inv_inv, add_sub_cancel]
  · simp only [add_sub_cancel_left, inv_inv]

/-- The inversion of the complement of a compact set, with `0` added, is open. -/
private lemma isOpen_insert_zero_image_inv_sub {H : Set ℂ} (hH : IsCompact H) (a : ℂ) :
    IsOpen (insert 0 ((fun w ↦ (w - a)⁻¹) '' Hᶜ)) := by
  have hmem (u : ℂ) := mem_insert_zero_image_inv_sub (H := H) (a := a) (u := u)
  obtain ⟨R, hR0, hR⟩ := (hH.isBounded.subset_ball_lt 0 a)
  rw [isOpen_iff_mem_nhds]
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    refine mem_of_superset (ball_mem_nhds 0 (inv_pos.2 hR0)) fun v hv ↦ (hmem v).2 ?_
    refine or_iff_not_imp_left.2 fun hv0 hvH ↦ ?_
    have h1 := hR hvH
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_inv] at h1
    rw [mem_ball_zero_iff] at hv
    exact lt_asymm h1 ((lt_inv_comm₀ (norm_pos_iff.2 hv0) hR0).1 hv)
  have h1 : ContinuousAt (fun v : ℂ ↦ a + v⁻¹) u := continuousAt_const.add (continuousAt_inv₀ hu0)
  have h2 := h1.preimage_mem_nhds (hH.isClosed.isOpen_compl.mem_nhds
    (((hmem u).1 hu).resolve_left hu0))
  exact mem_of_superset h2 fun v hv ↦ (hmem v).2 (Or.inr hv)

/-- The inversion of the complement of a filled continuum, with `0` added, is connected. -/
private lemma isConnected_insert_zero_image_inv_sub {K : Set ℂ} (hK : IsCompact K) {a : ℂ}
    (ha : a ∈ TauCeti.filledHull K) :
    IsConnected (insert 0 ((fun w ↦ (w - a)⁻¹) '' (TauCeti.filledHull K)ᶜ)) := by
  set H := TauCeti.filledHull K
  set S := (fun w ↦ (w - a)⁻¹) '' Hᶜ
  have hsub_ne : ∀ w ∈ Hᶜ, w - a ≠ 0 := fun w hw e ↦ hw ((sub_eq_zero.1 e) ▸ ha)
  obtain ⟨R, -, hR⟩ :=
    ((TauCeti.isBounded_filledHull.2 hK.isBounded).subset_ball_lt 0 a)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have h1 : IsConnected S :=
    (TauCeti.isConnected_compl_filledHull hrank hK.isBounded).image _
      ((continuousOn_id.sub continuousOn_const).inv₀ hsub_ne)
  have h2 : (0 : ℂ) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set w : ℂ := a + ((max R ε⁻¹ + 1 : ℝ) : ℂ) with hw
    have hpos : 0 < max R ε⁻¹ + 1 := by positivity
    have hwn : ‖w - a‖ = max R ε⁻¹ + 1 := by
      rw [hw, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hwH : w ∈ Hᶜ := fun h ↦ by
      have h1 := hR h
      rw [mem_ball, dist_eq_norm, hwn] at h1
      linarith [le_max_left R ε⁻¹]
    refine ⟨_, ⟨w, hwH, rfl⟩, ?_⟩
    rw [dist_zero_left, norm_inv, hwn]
    exact inv_lt_of_inv_lt₀ hε ((le_max_right R ε⁻¹).trans_lt (lt_add_one _))
  exact ⟨⟨0, mem_insert _ _⟩, h1.isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset h2 subset_closure)⟩

/-- The inversion of the complement of a filled continuum, with `0` added, is simply connected. -/
private lemma isSimplyConnected_insert_zero_image_inv_sub {H : Set ℂ} (hHc : IsContinuum H)
    {a : ℂ} (haH : a ∈ H) (hD'o : IsOpen (insert 0 ((fun w ↦ (w - a)⁻¹) '' Hᶜ)))
    (hD'c : IsConnected (insert 0 ((fun w ↦ (w - a)⁻¹) '' Hᶜ))) :
    IsSimplyConnected (insert 0 ((fun w ↦ (w - a)⁻¹) '' Hᶜ)) := by
  set D' : Set ℂ := insert 0 ((fun w ↦ (w - a)⁻¹) '' Hᶜ)
  have hmem (u : ℂ) : u ∈ D' ↔ u = 0 ∨ a + u⁻¹ ∉ H := mem_insert_zero_image_inv_sub
  refine TauCeti.isSimplyConnected_of_filledHull_subset hD'o hD'c fun x hx ↦ ?_
  by_contra hxD
  have hQ : IsCompact (connectedComponentIn D'ᶜ x) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (TauCeti.mem_filledHull_iff.1 hx)
    refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hxD))
      (closure_minimal (connectedComponentIn_subset _ _) hD'o.isClosed_compl)
  obtain ⟨V, hVo, hQV, hVc, hVF⟩ :=
    hD'o.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hQ
  have hxV : x ∈ V := hQV (mem_connectedComponentIn hxD)
  have hx0 : x ≠ 0 := fun e ↦ hxD (e ▸ mem_insert _ _)
  have hxH : a + x⁻¹ ∈ H := by
    by_contra h
    exact hxD ((hmem x).2 (Or.inr h))
  set u : Set ℂ := {w | w ≠ a ∧ (w - a)⁻¹ ∈ V}
  have huo : IsOpen u := by
    have h1 : ContinuousOn (fun w ↦ (w - a)⁻¹) {a}ᶜ :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦ sub_ne_zero.2 hw
    exact h1.isOpen_inter_preimage isOpen_compl_singleton hVo
  obtain ⟨M, hM0, hM⟩ := (hVc.isBounded.subset subset_closure).exists_pos_norm_le
  have hcl : closure u ∩ H ⊆ u := by
    rintro w ⟨hw, hwH⟩
    have hwa : w ≠ a := by
      have h1 : closure u ⊆ {w | M⁻¹ ≤ ‖w - a‖} := by
        refine closure_minimal (fun v hv ↦ ?_) (isClosed_le continuous_const (by fun_prop))
        have h2 := hM _ hv.2
        rw [norm_inv] at h2
        exact (inv_le_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 hv.1)) hM0).1 h2
      intro e
      have h3 := h1 hw
      rw [mem_ofPred_eq, e, sub_self, norm_zero] at h3
      exact (inv_pos.2 hM0).not_ge h3
    refine ⟨hwa, ?_⟩
    have hcont : ContinuousAt (fun v : ℂ ↦ (v - a)⁻¹) w :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hwa)
    have h1 : (w - a)⁻¹ ∈ closure V :=
      hcont.continuousWithinAt.mem_closure hw fun v hv ↦ hv.2
    have h2 : (w - a)⁻¹ ∉ D' := by
      rw [hmem, inv_inv, add_sub_cancel, not_or, not_not]
      exact ⟨inv_ne_zero (sub_ne_zero.2 hwa), hwH⟩
    by_contra h3
    exact disjoint_left.1 hVF (hVo.frontier_eq ▸ ⟨h1, h3⟩) h2
  have hHu : H ⊆ u := by
    refine hHc.isConnected.isPreconnected.subset_of_closure_inter_subset huo ?_ hcl
    refine ⟨a + x⁻¹, hxH, ?_, ?_⟩
    · rw [Ne, add_eq_left, inv_eq_zero]
      exact hx0
    · rwa [add_sub_cancel_left, inv_inv]
  exact (hHu haH).1 rfl

/-- **The Riemann mapping theorem for the exterior of a continuum.** -/
theorem exists_isExteriorMap {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial) :
    ∃ (F : ℂ → ℂ) (c : ℝ), 0 < c ∧ IsExteriorMap F c ∧ omitted F = TauCeti.filledHull K := by
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  set H := TauCeti.filledHull K
  have hHc : IsContinuum H := isContinuum_filledHull hK
  have haH : a ∈ H := TauCeti.subset_filledHull ha
  have hbH : b ∈ H := TauCeti.subset_filledHull hb
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  set S := (fun w ↦ (w - a)⁻¹) '' Hᶜ
  set D' : Set ℂ := insert 0 S
  have hmem (u : ℂ) : u ∈ D' ↔ u = 0 ∨ a + u⁻¹ ∉ H := mem_insert_zero_image_inv_sub
  have hsub_ne : ∀ w ∈ Hᶜ, w - a ≠ 0 := fun w hw e ↦ hw ((sub_eq_zero.1 e) ▸ haH)
  have hD'o : IsOpen D' := isOpen_insert_zero_image_inv_sub hHc.isCompact a
  have hD'sc : IsSimplyConnected D' := isSimplyConnected_insert_zero_image_inv_sub hHc haH hD'o
    (isConnected_insert_zero_image_inv_sub hK.isCompact haH)
  have hD'ne : D' ≠ univ := by
    intro h
    have h1 : (b - a)⁻¹ ∈ D' := h ▸ mem_univ _
    rw [hmem, inv_inv, add_sub_cancel] at h1
    exact h1.elim (inv_ne_zero hba) (not_not.2 hbH)
  -- the Riemann map and its inverse
  obtain ⟨g, hg⟩ := TauCeti.exists_isNormalizedRiemannMapOn hD'o hD'sc hD'ne
    (mem_insert (0 : ℂ) S)
  set f := Function.invFunOn g D'
  have himg : g '' D' = ball 0 1 := hg.image_eq
  have hfd : DifferentiableOn ℂ f (ball 0 1) :=
    himg ▸ DifferentiableOn.invFunOn hg.differentiableOn hD'o hg.injOn
  have hfm : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ D' ∧ g (f z) = z := fun z hz ↦
    Function.invFunOn_pos (show z ∈ g '' D' from himg.symm ▸ hz)
  have hfg : ∀ u ∈ D', f (g u) = u := fun u hu ↦ hg.injOn.leftInvOn_invFunOn hu
  have hfinj : InjOn f (ball 0 1) := fun x hx y hy e ↦ by
    rw [← (hfm x hx).2, ← (hfm y hy).2, e]
  have hf0 : f 0 = 0 := by
    have := hfg 0 (mem_insert _ _)
    rwa [hg.map_base] at this
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf' : (deriv f 0)⁻¹ = deriv g 0 := by
    have dg : HasDerivAt g (deriv g 0) (f 0) := by
      rw [hf0]
      exact (hg.differentiableOn.differentiableAt (hD'o.mem_nhds (mem_insert _ _))).hasDerivAt
    have df := (hfd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    have e : g ∘ f =ᶠ[𝓝 0] id :=
      eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ (hfm z hz).2
    have h1 := ((dg.comp 0 df).congr_of_eventuallyEq e.symm).unique (hasDerivAt_id 0)
    exact inv_eq_of_mul_eq_one_left h1
  have hpos := Complex.pos_iff.1 hg.deriv_pos
  have hcast : (((deriv g 0).re : ℝ) : ℂ) = deriv g 0 :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact hpos.2)
  refine ⟨fun z ↦ (f z)⁻¹ + a, (deriv g 0).re, hpos.1, ?_, ?_⟩
  · rw [hcast, ← hf']
    exact isExteriorMap_inv_add hfd hfinj hf0 a
  · rw [omitted, compl_eq_comm]
    refine Subset.antisymm (fun w hw ↦ ?_) ?_
    · have h1 : (w - a)⁻¹ ∈ D' := mem_insert_of_mem _ ⟨w, hw, rfl⟩
      have h2 : g ((w - a)⁻¹) ∈ ball (0 : ℂ) 1 := hg.mapsTo h1
      refine ⟨g ((w - a)⁻¹), ⟨h2, fun e ↦ ?_⟩, ?_⟩
      · rw [mem_singleton_iff] at e
        have h3 := hfg _ h1
        rw [e, hf0] at h3
        exact inv_ne_zero (hsub_ne w hw) h3.symm
      · simp only [hfg _ h1, inv_inv, sub_add_cancel]
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : f z ≠ 0 := fun e ↦ hz.2 (hfinj hz.1 h0 (e.trans hf0.symm))
      have h2 := ((hmem _).1 (hfm z hz.1).1).resolve_left h1
      rwa [add_comm] at h2

/-- A competitor of Problem 2 omits the origin from its set of points. -/
lemma IsAdmissibleMap.zero_notMem {E : Set ℂ} {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    (0 : ℂ) ∉ E := by
  have h := hf.mapsTo (mem_ball_self one_pos)
  rwa [hf.map_zero] at h

/-- A competitor of Problem 2 gives an exterior map. -/
theorem IsAdmissibleMap.isExteriorMap_inv {E : Set ℂ} {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    IsExteriorMap (fun z ↦ (f z)⁻¹) (deriv f 0)⁻¹ ∧
      insert 0 (Inv.inv '' E) ⊆ omitted fun z ↦ (f z)⁻¹ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h := isExteriorMap_inv_add hf.differentiableOn hf.injOn hf.map_zero 0
  simp only [add_zero] at h
  refine ⟨h, insert_subset ?_ ?_⟩
  · rintro ⟨z, hz, e⟩
    rw [inv_eq_zero] at e
    exact hz.2 (hf.injOn hz.1 h0 (e.trans hf.map_zero.symm))
  · rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, e⟩
    exact hf.mapsTo hz.1 (inv_injective e ▸ hw)

/-- An exterior map that omits `0` and the points `1 / a`, `a ∈ E`, gives a competitor of
Problem 2. -/
theorem IsExteriorMap.isAdmissibleMap_inv {E : Set ℂ} {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (h0 : (0 : ℂ) ∉ E) (hE : insert 0 (Inv.inv '' E) ⊆ omitted F) :
    IsAdmissibleMap E (fun z ↦ if z = 0 then 0 else (F z)⁻¹) ∧
      deriv (fun z ↦ if z = 0 then 0 else (F z)⁻¹) 0 = c⁻¹ := by
  obtain ⟨f, hfd, hfinj, hf0, hf', hfF⟩ := hF.exists_inv_sub (hE (mem_insert 0 _))
  have heq : EqOn (fun z ↦ if z = 0 then 0 else (F z)⁻¹) f (ball 0 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0, hf0]
    · simp only [ite_eq_right hz0, hfF z ⟨hz, hz0⟩, sub_zero]
  refine ⟨⟨hfd.congr heq, hfinj.congr heq.symm, fun z hz hzE ↦ ?_, ite_eq_left rfl⟩, ?_⟩
  · by_cases hz0 : z = 0
    · simp only [hz0, ite_true] at hzE
      exact h0 hzE
    simp only [ite_eq_right hz0] at hzE
    exact hE (mem_insert_of_mem _ ⟨_, hzE, inv_inv _⟩) ⟨z, ⟨hz, hz0⟩, rfl⟩
  · rw [(heq.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)).deriv_eq]
    exact hf'.deriv

end PolyaTchebotarev
