/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.VariationExterior

/-!
# The moved continuum

The geometry of the maps `V_ε w = w + ε ρ w` near a continuum `K`: steps 2 and 3 of
`blueprint/M10_Variation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The map `w ↦ w + ε ρ w` of the variation. -/
def moveMap (ρ : ℂ → ℂ) (ε w : ℂ) : ℂ := w + ε * ρ w

/-- An annulus, or a punctured disc, is preconnected. -/
theorem isPreconnected_annulus {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp (p.2 * I)) '' (Ioo a b ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have : ‖(r : ℂ) * cexp (θ * I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
          Real.norm_of_nonneg (ha.trans hr.1.le)]
      rwa [mem_ofPred_eq, this]
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- A preconnected unbounded set, or a preconnected set with a point outside the filled hull, that
does not meet `A`, lies outside the filled hull of `A`. -/
theorem notMem_filledHull_of_isPreconnected {A S : Set ℂ} (hS : IsPreconnected S) (hSA : S ⊆ Aᶜ)
    (h : ¬ Bornology.IsBounded S ∨ ∃ y ∈ S, y ∉ TauCeti.filledHull A) {x : ℂ} (hx : x ∈ S) :
    x ∉ TauCeti.filledHull A := by
  intro hxA
  rw [TauCeti.mem_filledHull_iff] at hxA
  have hsub : S ⊆ connectedComponentIn Aᶜ x := hS.subset_connectedComponentIn hx hSA
  rcases h with h | ⟨y, hy, hyA⟩
  · exact h (hxA.subset hsub)
  · apply hyA
    rw [TauCeti.mem_filledHull_iff, ← connectedComponentIn_eq (hsub hy)]
    exact hxA

/-- **Taylor's formula** of order two for a holomorphic function, uniformly on a compact set. -/
theorem exists_taylor_bound {Ψ : ℂ → ℂ} {Ω A : Set ℂ} (hΩ : IsOpen Ω)
    (hΨ : DifferentiableOn ℂ Ψ Ω) (hA : IsCompact A) (hAΩ : A ⊆ Ω) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ w ∈ A, ∀ h : ℂ, ‖h‖ ≤ δ → w + h ∈ Ω ∧ ‖Ψ (w + h) - Ψ w‖ ≤ C * ‖h‖ ∧
      ‖Ψ (w + h) - Ψ w - deriv Ψ w * h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨δ, hδ, hsub⟩ := hA.exists_cthickening_subset_open hΩ hAΩ
  have hB : IsCompact (cthickening δ A) := hA.cthickening
  have han : AnalyticOnNhd ℂ Ψ Ω := hΨ.analyticOnNhd hΩ
  obtain ⟨C₁, hC₁⟩ := hB.exists_bound_of_continuousOn (han.deriv.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := hB.exists_bound_of_continuousOn (han.deriv.deriv.continuousOn.mono hsub)
  refine ⟨δ, hδ, max (max C₁ C₂) 0, le_max_right _ _, fun w hw h hh ↦ ?_⟩
  have hball : closedBall w δ ⊆ cthickening δ A := closedBall_subset_cthickening hw δ
  have hwh : w + h ∈ closedBall w δ := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hw0 : w ∈ closedBall w δ := mem_closedBall_self hδ.le
  have h1 : ‖Ψ (w + h) - Ψ w‖ ≤ C₁ * ‖h‖ := by
    have := (convex_closedBall w δ).norm_image_sub_le_of_norm_deriv_le
      (fun v hv ↦ (han v (hsub (hball hv))).differentiableAt) (fun v hv ↦ hC₁ v (hball hv))
      hw0 hwh
    rwa [add_sub_cancel_left] at this
  have hsmall : closedBall w ‖h‖ ⊆ closedBall w δ := closedBall_subset_closedBall hh
  have hwh' : w + h ∈ closedBall w ‖h‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ w (hball hw0))
  have h2 : ∀ v ∈ closedBall w ‖h‖, ‖deriv Ψ v - deriv Ψ w‖ ≤ C₂ * ‖h‖ := by
    intro v hv
    have := (convex_closedBall w δ).norm_image_sub_le_of_norm_deriv_le
      (fun v hv ↦ (han.deriv v (hsub (hball hv))).differentiableAt)
      (fun v hv ↦ hC₂ v (hball hv)) hw0 (hsmall hv)
    exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hv) hC₂0)
  have h3 : ‖Ψ (w + h) - Ψ w - deriv Ψ w * h‖ ≤ C₂ * ‖h‖ * ‖h‖ := by
    have hd : ∀ v ∈ closedBall w ‖h‖, HasDerivWithinAt (fun v ↦ Ψ v - deriv Ψ w * v)
        (deriv Ψ v - deriv Ψ w) (closedBall w ‖h‖) v := by
      intro v hv
      have := (han v (hsub (hball (hsmall hv)))).differentiableAt.hasDerivAt.sub
        ((hasDerivAt_id v).const_mul (deriv Ψ w))
      rw [mul_one] at this
      exact this.hasDerivWithinAt
    have := (convex_closedBall w ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le hd h2
      (mem_closedBall_self (norm_nonneg h)) hwh'
    rw [add_sub_cancel_left] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    ring
  refine ⟨hsub (hball hwh), h1.trans ?_, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)
  · rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

section Move

variable {K : Set ℂ} {ρ : ℂ → ℂ} {δ M : ℝ} {ε : ℂ}

/-- For small `ε` the map `w ↦ w + ε ρ w` is injective near `K`. -/
theorem injOn_moveMap (hδ : 0 < δ)
    (hρ : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M)
    (hε1 : ‖ε‖ * M < 1) (hε2 : 2 * (‖ε‖ * M) < δ) :
    InjOn (moveMap ρ ε) (cthickening δ K) := by
  intro w hw w' hw' h
  have h3 : cthickening δ K ⊆ cthickening (3 * δ) K := cthickening_mono (by linarith) K
  have hball : closedBall w δ ⊆ cthickening (3 * δ) K :=
    (closedBall_subset_cthickening hw δ).trans
      ((cthickening_cthickening_subset hδ.le hδ.le K).trans (cthickening_mono (by linarith) K))
  have e : w' - w = ε * (ρ w - ρ w') := by
    unfold moveMap at h
    linear_combination -h
  have hsmall : ‖w' - w‖ ≤ δ := by
    have : ‖ρ w - ρ w'‖ ≤ 2 * M := by
      refine (norm_sub_le _ _).trans ?_
      linarith [hρM w (h3 hw), hρM w' (h3 hw')]
    calc ‖w' - w‖ = ‖ε‖ * ‖ρ w - ρ w'‖ := by rw [e, norm_mul]
      _ ≤ ‖ε‖ * (2 * M) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ ≤ δ := by linarith
  have hlip : ‖ρ w' - ρ w‖ ≤ M * ‖w' - w‖ :=
    (convex_closedBall w δ).norm_image_sub_le_of_norm_deriv_le
      (fun v hv ↦ hρ v (hball hv)) (fun v hv ↦ hρ'M v (hball hv))
      (mem_closedBall_self hδ.le) (mem_closedBall_iff_norm.2 hsmall)
  have : ‖w' - w‖ ≤ (‖ε‖ * M) * ‖w' - w‖ := by
    calc ‖w' - w‖ = ‖ε‖ * ‖ρ w' - ρ w‖ := by rw [norm_sub_rev (ρ w'), e, norm_mul]
      _ ≤ ‖ε‖ * (M * ‖w' - w‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = _ := by ring
  have h0 : ‖w' - w‖ = 0 := by
    by_contra hne
    have := mul_lt_mul_of_pos_right hε1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    linarith
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- The equation `w + ε ρ w = p` has a solution near `p`. -/
theorem exists_moveMap_eq {p : ℂ} (hρ : ∀ w ∈ closedBall p (‖ε‖ * M), DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ closedBall p (‖ε‖ * M), ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ closedBall p (‖ε‖ * M), ‖deriv ρ w‖ ≤ M) (hM : 0 ≤ M) (hε1 : ‖ε‖ * M < 1) :
    ∃ w ∈ closedBall p (‖ε‖ * M), moveMap ρ ε w = p := by
  have hr : 0 ≤ ‖ε‖ * M := mul_nonneg (norm_nonneg _) hM
  set T : ℂ → ℂ := fun w ↦ p - ε * ρ w with hT
  have hmaps : MapsTo T (closedBall p (‖ε‖ * M)) (closedBall p (‖ε‖ * M)) := by
    intro w hw
    rw [mem_closedBall_iff_norm]
    simp only [hT, sub_sub_cancel_left, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (hρM w hw) (norm_nonneg _)
  have hcontr : ContractingWith ⟨‖ε‖ * M, hr⟩ (hmaps.restrict T _ _) := by
    refine ⟨hε1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (T x) (T y) ≤ ‖ε‖ * M * dist (x : ℂ) y
    have := (convex_closedBall p (‖ε‖ * M)).norm_image_sub_le_of_norm_deriv_le hρ hρ'M
      x.property y.property
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (x : ℂ)]
    have e : T x - T y = ε * (ρ y - ρ x) := by
      simp only [hT]
      ring
    rw [e, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  obtain ⟨w, hw, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨w, hw, ?_⟩
  have : p - ε * ρ w = w := hfix
  unfold moveMap
  linear_combination -this

variable {F : ℂ → ℂ} {c : ℂ}

/-- For small `ε` the image of a punctured disc `0 < ‖z‖ < s`, `s < 1`, stays outside the filled
hull of the moved continuum. -/
theorem eventually_notMem_filledHull_moveMap (hF : IsExteriorMap F c) (hK : IsCompact K)
    (hKF : K ⊆ omitted F) (hM : ∀ w ∈ K, ‖ρ w‖ ≤ M) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < s →
      F z ∉ TauCeti.filledHull (moveMap ρ ε '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hfar : ∀ᶠ z in 𝓝[≠] (0 : ℂ), R + 1 < ‖F z‖ :=
    (tendsto_norm_cobounded_atTop.comp hF.tendsto_zero).eventually_gt_atTop (R + 1)
  obtain ⟨τ, hτ, hτfar⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfar)
  set B : Set ℂ := {z | τ ≤ ‖z‖ ∧ ‖z‖ ≤ s}
  have hBc : IsCompact B := by
    refine (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset ?_
      fun w hw ↦ mem_closedBall_zero_iff.2 hw.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hBD : B ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 (hz.2.trans_lt hs1), norm_pos_iff.1 (hτ.trans_le hz.1)⟩
  have hAc : IsCompact (F '' B) :=
    hBc.image_of_continuousOn (hF.differentiableOn.continuousOn.mono hBD)
  have hdisj : Disjoint (F '' B) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzK
    exact apply_mem_compl_omitted (F := F) (hBD hz) (hKF hzK)
  obtain ⟨η, hη, hηd⟩ := hdisj.exists_cthickenings hAc hK.isClosed
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖ε‖ * M < min η 1 := by
    have : Tendsto (fun ε : ℂ ↦ ‖ε‖ * M) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_norm_zero (E := ℂ)).mul_const M
    exact this.eventually_lt_const (lt_min hη one_pos)
  filter_upwards [hsmall] with ε hε z hz0 hzs
  have hD : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < s} ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 (hz.2.trans hs1), norm_pos_iff.1 hz.1⟩
  refine notMem_filledHull_of_isPreconnected
    (S := F '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < s})
    ((isPreconnected_annulus le_rfl).image _ (hF.differentiableOn.continuousOn.mono hD))
    ?_ (Or.inl ?_) (mem_image_of_mem F (show z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < s} from ⟨hz0, hzs⟩))
  · rintro _ ⟨v, hv, rfl⟩ ⟨k, hk, hkv⟩
    have hmove : ‖F v - k‖ = ‖ε‖ * ‖ρ k‖ := by
      rw [← hkv, moveMap, add_sub_cancel_left, norm_mul]
    have hle : ‖F v - k‖ ≤ ‖ε‖ * M :=
      hmove.le.trans (mul_le_mul_of_nonneg_left (hM k hk) (norm_nonneg _))
    rcases lt_or_ge ‖v‖ τ with h | h
    · have h1 : R + 1 < ‖F v‖ := hτfar (by rwa [dist_zero_right]) (norm_pos_iff.1 hv.1)
      have h2 : ‖k‖ ≤ R := hR k hk
      have h3 := norm_sub_norm_le (F v) k
      linarith [min_le_right η (1 : ℝ)]
    · refine Set.disjoint_left.1 hηd ?_ (self_subset_cthickening K hk)
      refine mem_cthickening_of_dist_le k (F v) η _ (mem_image_of_mem F ⟨h, hv.2.le⟩) ?_
      rw [dist_comm, dist_eq_norm]
      exact hle.trans (hε.le.trans (min_le_left _ _))
  · intro hbdd
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ∈ (F '' {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < s})ᶜ :=
      hF.tendsto_zero.eventually (Bornology.isBounded_def.1 hbdd)
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < s} := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hs0)] with z hz0 hz1
      exact ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz1⟩
    obtain ⟨v, hv1, hv2⟩ := (h1.and h2).exists
    exact hv1 (mem_image_of_mem F hv2)

/-- The moved image of an annulus near the circle stays outside the filled hull of the moved
continuum, if one of its points does. -/
theorem notMem_filledHull_moveMap (hF : IsExteriorMap F c) (hKF : K ⊆ omitted F)
    (hρc : ContinuousOn ρ (cthickening δ K)) (hinj : InjOn (moveMap ρ ε) (cthickening δ K))
    {t : ℝ} (ht : 0 ≤ t) (hFt : ∀ z, t < ‖z‖ → ‖z‖ < 1 → F z ∈ cthickening δ K)
    (h1 : ∃ z₁ : ℂ, t < ‖z₁‖ ∧ ‖z₁‖ < 1 ∧
      moveMap ρ ε (F z₁) ∉ TauCeti.filledHull (moveMap ρ ε '' K))
    {z : ℂ} (hz : t < ‖z‖) (hz1 : ‖z‖ < 1) :
    moveMap ρ ε (F z) ∉ TauCeti.filledHull (moveMap ρ ε '' K) := by
  set A : Set ℂ := {z | t < ‖z‖ ∧ ‖z‖ < 1}
  have hAD : A ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 hz.2, norm_pos_iff.1 (ht.trans_lt hz.1)⟩
  have hcont : ContinuousOn (fun z ↦ moveMap ρ ε (F z)) A := by
    have hFc : ContinuousOn F A := hF.differentiableOn.continuousOn.mono hAD
    exact hFc.add (continuousOn_const.mul (hρc.comp hFc fun z hz ↦ hFt z hz.1 hz.2))
  refine notMem_filledHull_of_isPreconnected (S := (fun z ↦ moveMap ρ ε (F z)) '' A)
    ((isPreconnected_annulus ht).image _ hcont) ?_ (Or.inr ?_)
    (mem_image_of_mem _ (show z ∈ A from ⟨hz, hz1⟩))
  · rintro _ ⟨v, hv, rfl⟩ ⟨k, hk, hkv⟩
    have : k = F v := hinj (self_subset_cthickening K hk) (hFt v hv.1 hv.2) hkv
    exact apply_mem_compl_omitted (F := F) (hAD hv) (hKF (this ▸ hk))
  · obtain ⟨z₁, hz₁, hz₁1, h⟩ := h1
    exact ⟨_, mem_image_of_mem _ (show z₁ ∈ A from ⟨hz₁, hz₁1⟩), h⟩

end Move

end PolyaTchebotarev
