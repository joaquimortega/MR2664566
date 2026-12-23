/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev

/-!
# Continuous dependence on the points

Remark 4.1 of the paper of Ortega-Cerdà and Pridhnani: the extremal map depends continuously on
the given points. Here it is shown that the modulus of the derivative at the origin is continuous
(`tendsto_isExtremalMap_aux`). The lower bound comes from the upper semicontinuity of the capacity
(`eventually_logCapacity_cthickening_lt`), the upper bound from a normal families argument.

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
  have : Nonempty {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} :=
    ⟨⟨Polynomial.X, Polynomial.monic_X, by simp⟩⟩
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt hx
  have hcont : Continuous fun z ↦ ‖p.val.eval z‖ := p.val.continuous.norm
  set S : ℝ := sSup ((fun z ↦ ‖p.val.eval z‖) '' K)
  set e : ℝ := 1 / (p.val.natDegree : ℝ)
  have he : 0 ≤ e := by positivity
  have h1 : ∀ᶠ M in 𝓝[>] S, M ^ e < x :=
    ((Real.continuousAt_rpow_const S e (Or.inr he)).eventually_lt_const hp).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨M, hMx, hSM⟩ := (h1.and self_mem_nhdsWithin).exists
  have hKU : K ⊆ {z | ‖p.val.eval z‖ < M} := fun z hz ↦
    (le_csSup (hK.image hcont).bddAbove (mem_image_of_mem _ hz)).trans_lt hSM
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_lt hcont continuous_const) hKU
  filter_upwards [Ioc_mem_nhdsGT hδ] with η hη
  have hsubη : cthickening η K ⊆ {z | ‖p.val.eval z‖ < M} := (cthickening_mono hη.2 K).trans hsub
  exact (logCapacity_le_of_norm_eval_le (hne.mono (self_subset_cthickening K)) p.property.1
    p.property.2 fun z hz ↦ (hsubη hz).le).trans_lt hMx

/-- A closed thickening of a compact connected set of the plane is connected. -/
private lemma isContinuum_cthickening {K : Set ℂ} (hK : IsContinuum K) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsContinuum (cthickening δ K) := by
  refine ⟨hK.isCompact.cthickening, hK.isConnected.nonempty.mono (self_subset_cthickening K), ?_⟩
  obtain ⟨x, hx⟩ := hK.isConnected.nonempty
  have : Nonempty K := ⟨⟨x, hx⟩⟩
  have h : cthickening δ K = ⋃ z : K, K ∪ closedBall (z : ℂ) δ := by
    rw [← union_iUnion, iUnion_coe_set, ← hK.isCompact.cthickening_eq_biUnion_closedBall hδ,
      union_eq_right.2 (self_subset_cthickening K)]
  rw [h]
  refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun _ ↦ Or.inl hx⟩ fun z ↦ ?_
  exact hK.isConnected.isPreconnected.union (z : ℂ) z.property (mem_closedBall_self hδ)
    (convex_closedBall _ _).isPreconnected

/-- Lower semicontinuity of `‖f' 0‖`: by the upper semicontinuity of the capacity, the exterior
map of a small thickening of the omitted set of `1 / f` competes with `fk k` for large `k`. -/
private lemma eventually_lt_norm_deriv {m : ℕ} {a : Fin m → ℂ} {ak : ℕ → Fin m → ℂ}
    (haj : ∀ j, Tendsto (fun k ↦ ak k j) atTop (𝓝 (a j)))
    {f : ℂ → ℂ} {fk : ℕ → ℂ → ℂ} (hf : IsExtremalMap (range a) f)
    (hfk : ∀ k, IsExtremalMap (range (ak k)) (fk k)) {y : ℝ} (hy : y < ‖deriv f 0‖) :
    ∀ᶠ k in atTop, y < ‖deriv (fk k) 0‖ := by
  have ha0 : ∀ j, a j ≠ 0 := fun j h ↦ hf.toIsAdmissibleMap.zero_notMem ⟨j, h⟩
  obtain ⟨hF, hsub⟩ := hf.toIsAdmissibleMap.isExteriorMap_inv
  set O := omitted fun z ↦ (f z)⁻¹
  have hD : 0 < ‖deriv f 0‖ := norm_pos_iff.2 fun h ↦ hF.hasSimplePole.1 (inv_eq_zero.2 h)
  have hcap : logCapacity O = ‖deriv f 0‖⁻¹ := by rw [hF.logCapacity_omitted, norm_inv]
  obtain ⟨y', hy', hy'D⟩ := exists_between (max_lt hy hD)
  have hy'0 : 0 < y' := (le_max_right _ _).trans_lt hy'
  have hx : logCapacity O < y'⁻¹ := by
    rw [hcap]
    exact (inv_lt_inv₀ hD hy'0).2 hy'D
  have hOc := hF.isContinuum_omitted
  obtain ⟨δ, hδcap, hδ⟩ := ((eventually_logCapacity_cthickening_lt hOc.isCompact
    hOc.isConnected.nonempty hx).and self_mem_nhdsWithin).exists
  have hclose : ∀ᶠ k in atTop, ∀ j, dist (ak k j)⁻¹ (a j)⁻¹ < δ :=
    eventually_all.2 fun j ↦ Metric.tendsto_nhds.1 ((haj j).inv₀ (ha0 j)) δ hδ
  filter_upwards [hclose] with k hk
  have hK := isContinuum_cthickening hF.isContinuum_omitted hδ.le
  have hOK : O ⊆ cthickening δ O := self_subset_cthickening O
  obtain ⟨G, c, hc, hG, hGO⟩ :=
    exists_isExteriorMap hK (hF.nontrivial_omitted.mono hOK)
  have hcx : c < y'⁻¹ := by
    have h1 := hG.logCapacity_omitted
    rw [hGO, logCapacity_filledHull hK.isCompact hK.isConnected.nonempty, Complex.norm_real,
      Real.norm_of_nonneg hc.le] at h1
    exact h1 ▸ hδcap
  have hEK : insert 0 (Inv.inv '' range (ak k)) ⊆ omitted G := by
    rw [hGO]
    refine Subset.trans ?_ TauCeti.subset_filledHull
    refine insert_subset (hOK (hsub (mem_insert _ _))) ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact mem_cthickening_of_dist_le _ (a j)⁻¹ δ O
      (hsub (mem_insert_of_mem _ (mem_image_of_mem _ (mem_range_self j)))) (hk j).le
  obtain ⟨hadm, hd⟩ := hG.isAdmissibleMap_inv (hfk k).toIsAdmissibleMap.zero_notMem hEK
  have h2 := (hfk k).norm_deriv_le _ hadm
  rw [hd, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le] at h2
  calc y ≤ max y 0 := le_max_left _ _
    _ < y' := hy'
    _ < c⁻¹ := (lt_inv_comm₀ hc hy'0).1 hcx
    _ ≤ _ := h2

/-- Upper semicontinuity of `‖f' 0‖`: a locally uniform limit of a subsequence of `fk k` is
admissible for the limit points. -/
private lemma eventually_norm_deriv_lt {m : ℕ} (hm : 0 < m) {a : Fin m → ℂ}
    {ak : ℕ → Fin m → ℂ} (haj : ∀ j, Tendsto (fun k ↦ ak k j) atTop (𝓝 (a j)))
    {f : ℂ → ℂ} {fk : ℕ → ℂ → ℂ} (hf : IsExtremalMap (range a) f)
    (hfk : ∀ k, IsExtremalMap (range (ak k)) (fk k)) {y : ℝ} (hy : ‖deriv f 0‖ < y) :
    ∀ᶠ k in atTop, ‖deriv (fk k) 0‖ < y := by
  have hD : 0 < ‖deriv f 0‖ := norm_pos_iff.2 fun h ↦
    hf.toIsAdmissibleMap.isExteriorMap_inv.1.hasSimplePole.1 (inv_eq_zero.2 h)
  by_contra hcon
  have hfreq : ∃ᶠ k in atTop, y ≤ ‖deriv (fk k) 0‖ :=
    (not_eventually.1 hcon).mono fun k hk ↦ not_lt.1 hk
  obtain ⟨φ, hφ, hφy⟩ := extraction_of_frequently_atTop hfreq
  have j₀ : Fin m := ⟨0, hm⟩
  obtain ⟨M, hM⟩ := (haj j₀).norm.bddAbove_range
  have hbound : ∀ k, ‖deriv (fk (φ k)) 0‖ ≤ 4 * M := fun k ↦
    ((hfk (φ k)).toIsAdmissibleMap.norm_deriv_le (mem_range_self j₀)).trans
      (mul_le_mul_of_nonneg_left (hM (mem_range_self _)) zero_le_four)
  have hempty : ∀ k, IsAdmissibleMap ∅ (fk (φ k)) := fun k ↦
    ⟨(hfk _).differentiableOn, (hfk _).injOn, fun _ _ h ↦ h, (hfk _).map_zero⟩
  obtain ⟨ψ, g, hψ, hg, -, hconv, hder⟩ := exists_subseq_tendsto hempty hbound
  have hgy : y ≤ ‖deriv g 0‖ := ge_of_tendsto' hder.norm fun k ↦ hφy (ψ k)
  have hg' : deriv g 0 ≠ 0 := norm_pos_iff.1 (hD.trans (hy.trans_le hgy))
  have hadm : IsAdmissibleMap (range a) g := by
    refine isAdmissibleMap_of_tendsto (Ek := fun k ↦ range (ak (φ (ψ k))))
      (fun k ↦ (hfk (φ (ψ k))).toIsAdmissibleMap) hg hconv hg' ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨fun k ↦ ak (φ (ψ k)) j, fun k ↦ mem_range_self j,
      (haj j).comp (hφ.comp hψ).tendsto_atTop⟩
  exact (hy.trans_le hgy).not_ge (hf.norm_deriv_le g hadm)

/-- The derivatives at the origin of the extremal maps of points that converge converge in norm. -/
theorem tendsto_isExtremalMap_aux {m : ℕ} (hm : 0 < m) {a : Fin m → ℂ} {ak : ℕ → Fin m → ℂ}
    (hlim : Tendsto ak atTop (𝓝 a))
    {f : ℂ → ℂ} {fk : ℕ → ℂ → ℂ} (hf : IsExtremalMap (range a) f)
    (hfk : ∀ k, IsExtremalMap (range (ak k)) (fk k)) :
    Tendsto (fun k ↦ ‖deriv (fk k) 0‖) atTop (𝓝 ‖deriv f 0‖) := by
  have haj : ∀ j, Tendsto (fun k ↦ ak k j) atTop (𝓝 (a j)) := tendsto_pi_nhds.1 hlim
  exact tendsto_order.2 ⟨fun _ hy ↦ eventually_lt_norm_deriv haj hf hfk hy,
    fun _ hy ↦ eventually_norm_deriv_lt hm haj hf hfk hy⟩

end PolyaTchebotarev
