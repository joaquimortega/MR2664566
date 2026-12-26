/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.BoundaryValues
public import PolyaTchebotarev.Gluing.Defs
public import PolyaTchebotarev.Gluing.FoldExtension
public import PolyaTchebotarev.Gluing.Rigidity

/-!
# Lemma 3.2 for bi-Lipschitz identifications

Two arcs `{cis (α + x) | 0 ≤ x ≤ ℓ}` and `{cis (α - y) | 0 ≤ y ≤ m}` with `ℓ + m = 2π` and a
bi-Lipschitz identification `cis (α + x) ~ cis (α - s x)`.

* `exists_isFold_of_isArcIdentification`: the identification is the restriction of a fold;
* `exists_isArcWelding`, `IsArcWelding.eqOn`: existence and uniqueness of the conformal map;
* `IsArcWelding.injOn_arc`, `IsArcWelding.image_ball`: the image of the circle is a simple arc from
  `1` to `∞`, and the map is onto its complement.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {α ℓ m : ℝ} {s : ℝ → ℝ}

/-- A bi-Lipschitz identification of two arcs that cover the circle is given by a fold. -/
theorem exists_isFold_of_isArcIdentification (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m = 2 * π) (α : ℝ) :
    ∃ (σ : ℝ → ℝ) (L : ℝ≥0), IsFold σ L ∧ (∀ x ∈ Icc 0 ℓ, σ (α + x) = α - s x) ∧ σ α = α ∧
      σ (α + ℓ) = α + ℓ - 2 * π := by
  obtain ⟨g, K, hK, hgR, hgm, hgmaps, hginv, hganti, hgmono⟩ := hs.exists_fold_period hL α
  have hp := Real.two_pi_pos
  have hℓ := hs.length_pos.le
  have hm := hs.pos_right
  have hend : α - m + 2 * π = α + ℓ := by linarith
  have hgℓ : g (α + ℓ) = α - m := by rw [hgR ℓ (right_mem_Icc.2 hℓ), hs.map_length]
  obtain ⟨σ, hlip, hanti, hper, hIcc⟩ := exists_antitone_lipschitz_extension (g := g)
    (a := α - m) hK (by rw [hend, hgm, hgℓ]; linarith) (by rwa [hend]) (by rwa [hend])
  rw [hend] at hIcc
  have hinv : ∀ x, σ (σ x) = x := by
    intro x
    have hper' : Function.Periodic (fun x ↦ σ (σ x) - x) (2 * π) := fun x ↦ by
      have h1 := hper (σ x - 2 * π)
      rw [sub_add_cancel] at h1
      simp only [hper x]
      linarith
    obtain ⟨y, hy, hxy⟩ := hper'.exists_mem_Ico hp x (α - m)
    rw [hend] at hy
    have hy' := Ico_subset_Icc_self hy
    rw [hIcc hy', hIcc (hgmaps hy'), hginv y hy', sub_self] at hxy
    exact sub_eq_zero.1 hxy
  have hR : ∀ x ∈ Icc 0 ℓ, σ (α + x) = α - s x := fun x hx ↦ by
    rw [hIcc ⟨by linarith [hx.1], by linarith [hx.2]⟩, hgR x hx]
  refine ⟨σ, K.toNNReal, ⟨hlip, hanti, hper, hinv⟩, hR, ?_, ?_⟩
  · simpa [hs.map_zero] using hR 0 (left_mem_Icc.2 hℓ)
  · rw [hR ℓ (right_mem_Icc.2 hℓ), hs.map_length]
    linarith

/-- The inversion, as a map from the plane to the Riemann sphere. -/
private def invSphere (w : ℂ) : OnePoint ℂ :=
  if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)

/-- The inversion into the sphere is continuous. -/
private lemma continuous_invSphere : Continuous invSphere := continuous_inv_onePoint

/-- The inversion into the sphere is injective. -/
private lemma invSphere_injective : Function.Injective invSphere := by
  intro x y h
  unfold invSphere at h
  split_ifs at h with hx hy hy
  · rw [hx, hy]
  · exact absurd h (OnePoint.infty_ne_coe _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact inv_injective (OnePoint.coe_eq_coe.1 h)

/-- A point of the circle has its argument in `(α - m, α + ℓ]`, and the fold respects `cis`. -/
private lemma exists_arg {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : IsFold σ L) (hℓm : ℓ + m = 2 * π)
    (α θ : ℝ) : ∃ y ∈ Icc (α - m) (α + ℓ), cis y = cis θ ∧ cis (σ y) = cis (σ θ) := by
  have hp := Real.two_pi_pos
  have hend : α - m + 2 * π = α + ℓ := by linarith
  refine ⟨toIocMod hp (α - m) θ, Ioc_subset_Icc_self (hend ▸ toIocMod_mem_Ioc hp _ _),
    cis_toIocMod _ _, ?_⟩
  have hper : Function.Periodic (fun x ↦ σ x + x) (2 * π) := fun x ↦ by
    simp only [hσ.add_two_pi]
    ring
  have h1 : σ (toIocMod hp (α - m) θ) + toIocMod hp (α - m) θ = σ θ + θ := by
    rw [← self_sub_toIocDiv_zsmul]
    exact hper.sub_zsmul_eq _
  refine cis_eq_cis_iff.2 ⟨toIocDiv hp (α - m) θ, ?_⟩
  have h2 := self_sub_toIocDiv_zsmul hp (α - m) θ
  rw [zsmul_eq_mul] at h2
  linarith

/-- Every value of a welding on the circle is taken on the first arc. -/
private lemma IsArcWelding.exists_mem_arc {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (hf : IsArcWelding α ℓ s f fb) {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : IsFold σ L)
    (hσs : ∀ x ∈ Icc 0 ℓ, σ (α + x) = α - s x) (hs : IsArcIdentification ℓ m s)
    (hℓm : ℓ + m = 2 * π) (θ : ℝ) :
    ∃ x ∈ Icc 0 ℓ, fb (cis θ) = fb (cis (α + x)) ∧ fb (cis (σ θ)) = fb (cis (α + x)) := by
  obtain ⟨y, hy, hyθ, hσy⟩ := exists_arg hσ hℓm α θ
  rw [← hyθ, ← hσy]
  have key : ∀ x ∈ Icc 0 ℓ, fb (cis (σ (α + x))) = fb (cis (α + x)) := fun x hx ↦ by
    rw [hσs x hx, hf.glue x hx]
  rcases le_total α y with h | h
  · have hx : y - α ∈ Icc 0 ℓ := ⟨by linarith, by linarith [hy.2]⟩
    refine ⟨y - α, hx, by rw [add_sub_cancel], ?_⟩
    have := key _ hx
    rwa [show σ (α + (y - α)) = σ y by rw [add_sub_cancel]] at this
  · obtain ⟨t, htm, hst, -⟩ := hs.exists_inverse
    have hy' : α - y ∈ Icc 0 m := ⟨by linarith, by linarith [hy.1]⟩
    have hx := htm hy'
    have h1 : σ (α + t (α - y)) = y := by rw [hσs _ hx, hst _ hy', sub_sub_cancel]
    have h2 : σ y = α + t (α - y) := by
      conv_lhs => rw [← h1]
      exact hσ.involutive _
    have h3 := key _ hx
    rw [h1] at h3
    exact ⟨_, hx, h3, by rw [h2]⟩

/-- A welding has no zero on the closed disc without the origin. -/
private lemma IsArcWelding.fb_ne_zero {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsArcWelding α ℓ s f fb) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1 \ {0}) :
    fb ζ ≠ ((0 : ℂ) : OnePoint ℂ) := by
  intro he
  rcases (mem_closedBall_zero_iff.1 hζ.1).lt_or_eq with hlt | heq
  · have h1 := mem_ball_zero_iff.2 hlt
    rw [h.eq_coe ζ h1, OnePoint.coe_eq_coe] at he
    exact hζ.2 (h.injOn h1 (mem_ball_self one_pos) (he.trans h.map_zero.symm))
  refine not_tendsto_nhds_zero_of_injOn h.differentiableOn h.injOn h.map_zero heq ?_
  rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff, ← he]
  exact ((h.continuousOn ζ hζ.1).mono ball_subset_closedBall).congr'
    (eventually_nhdsWithin_of_forall h.eq_coe)

/-- The regular part of a fold map with a simple pole has finite Dirichlet integral. -/
private lemma lintegral_regular_ne_top {F h : ℂ → ℂ} {c : ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (hinj : InjOn F (ball 0 1 \ {0}))
    (hc : ContinuousOn F (closedBall 0 1 \ {0}))
    (hF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = c / z + h z) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv h z‖ₑ ^ 2 ≠ ∞ := by
  refine lintegral_sq_deriv_ne_top_of_annulus hd (r := 1 / 2) (by norm_num) ?_
  set A := ball (0 : ℂ) 1 \ closedBall 0 (1 / 2)
  have hAm : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hfar : ∀ z ∈ A, 1 / 2 < ‖z‖ := fun z hz ↦ by simpa using hz.2
  have hne : ∀ z ∈ A, z ≠ 0 := fun z hz ↦ norm_pos_iff.1 (lt_trans (by norm_num) (hfar z hz))
  have hAsub : A ⊆ ball 0 1 \ {0} := fun z hz ↦ ⟨hz.1, hne z hz⟩
  have hdq : ∀ z : ℂ, z ≠ 0 → HasDerivAt (fun z ↦ c / z) (-(c / z ^ 2)) z := fun z hz ↦ by
    simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hz).const_mul c
  have hFd : ∀ z ∈ A, HasDerivAt F (-(c / z ^ 2) + deriv h z) z := fun z hz ↦ by
    have h1 := (hdq z (hne z hz)).add
      (hd.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt
    have h2 : EqOn F (fun z ↦ c / z + h z) (ball 0 1 \ {0}) := hF
    exact h1.congr_of_eventuallyEq (h2.eventuallyEq_of_mem
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hAsub hz)))
  have hK : IsCompact (closedBall (0 : ℂ) 1 \ ball 0 (1 / 2)) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono fun z hz ↦
    ⟨hz.1, fun h0 ↦ hz.2 (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self (by norm_num))⟩)
  have hEF : ∫⁻ z in A, ‖deriv F z‖ₑ ^ 2 ≠ ∞ :=
    lintegral_sq_deriv_ne_top_of_injOn hAm (fun z hz ↦ (hFd z hz).differentiableAt)
      (hinj.mono hAsub) fun z hz ↦
        hM z ⟨ball_subset_closedBall hz.1, fun h1 ↦ hz.2 (ball_subset_closedBall h1)⟩
  have hEid : ∫⁻ z in A, ‖deriv (fun y : ℂ ↦ y) z‖ₑ ^ 2 ≠ ∞ :=
    lintegral_sq_deriv_ne_top_of_norm_deriv_le hAm
      (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne) (C := 1) fun z _ ↦ by simp
  refine lintegral_sq_deriv_ne_top_of_le hAm hEF hEid (A := 1) (B := 4 * ‖c‖) fun z hz ↦ ?_
  have h1 : ‖c / z ^ 2‖ ≤ 4 * ‖c‖ := by
    have := hfar z hz
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith) 2)]
    have : 1 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg c]
  have h2 : deriv h z = deriv F z + c / z ^ 2 := by rw [(hFd z hz).deriv]; ring
  rw [h2, deriv_id'', norm_one, mul_one, one_mul]
  exact (norm_add_le _ _).trans (by gcongr)

/-- The function `1 / f` of a welding `f` is a fold map. -/
private lemma IsArcWelding.exists_isFoldMap {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (hf : IsArcWelding α ℓ s f fb) {σ : ℝ → ℝ} {L : ℝ≥0} (hσ : IsFold σ L)
    (hσs : ∀ x ∈ Icc 0 ℓ, σ (α + x) = α - s x) (hs : IsArcIdentification ℓ m s)
    (hℓm : ℓ + m = 2 * π) :
    ∃ F c, IsFoldMap σ F c ∧ (∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, fb z = invSphere (F z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = (f z)⁻¹ := by
  have hadm : IsAdmissibleMap ∅ f :=
    ⟨hf.differentiableOn, hf.injOn, fun _ _ ↦ notMem_empty _, hf.map_zero⟩
  have hX := hadm.isExteriorMap_inv.1
  set F : ℂ → ℂ := invPart ∘ fb with hFdef
  have hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = (f z)⁻¹ := fun z hz ↦ by
    rw [hFdef, Function.comp_apply, hf.eq_coe z hz]; rfl
  have hFD : EqOn F (fun z ↦ (f z)⁻¹) (ball 0 1 \ {0}) := fun z hz ↦ hFf z hz.1
  have hinj : InjOn F (ball 0 1 \ {0}) := hX.injOn.congr hFD.symm
  have hfb : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, fb z = invSphere (F z) := by
    intro z hz
    have h0 := hf.fb_ne_zero hz
    simp only [hFdef, Function.comp_apply, invPart, invSphere]
    induction hx : fb z using OnePoint.rec with
    | infty => simp
    | coe w =>
      have hw : w ≠ 0 := fun hw ↦ h0 (by rw [hx, hw])
      simp [hw]
  have hc : ContinuousOn F (closedBall 0 1 \ {0}) := fun z hz ↦
    (continuousAt_invPart (hf.fb_ne_zero hz)).comp_continuousWithinAt
      ((hf.continuousOn z hz.1).mono sdiff_subset)
  obtain ⟨hc0, k, hk, hfk⟩ := hX.hasSimplePole
  set c := (deriv f 0)⁻¹
  have hFk : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = c / z + k z := fun z hz ↦
    (hFD hz).trans (hfk z hz)
  set h : ℂ → ℂ := fun z ↦ if z = 0 then k 0 else F z - c / z with hh
  have hhk : EqOn h k (ball 0 1) := fun z hz ↦ by
    by_cases h0 : z = 0
    · simp [hh, h0]
    · simp only [hh, h0, ite_false, hFk z ⟨hz, h0⟩, add_sub_cancel_left]
  have hhd : DifferentiableOn ℂ h (ball 0 1) := hk.congr hhk
  refine ⟨F, c, ⟨hc0, ⟨h, ?_, hhd, ?_, fun z hz ↦ ?_⟩, fun θ ↦ ?_⟩, hfb, hFD⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · exact (hhd.differentiableAt
        (ball_mem_nhds _ one_pos)).continuousAt.continuousWithinAt
    have hne : ∀ᶠ y in 𝓝[closedBall (0 : ℂ) 1] z, y ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h0)
    have h1 : ContinuousWithinAt F (closedBall 0 1) z :=
      (hc z ⟨hz, h0⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hne)
    refine (h1.sub (continuousWithinAt_const.div continuousWithinAt_id h0)).congr_of_eventuallyEq
      ?_ (ite_eq_right h0)
    filter_upwards [hne] with y hy using ite_eq_right hy
  · refine lintegral_regular_ne_top (c := c) hhd hinj hc fun z hz ↦ ?_
    rw [hhk hz.1, hFk z hz]
  · have h0 : z ≠ 0 := hz.2
    simp only [hh, h0, ite_false]
    ring
  · obtain ⟨x, -, h1, h2⟩ := hf.exists_mem_arc hσ hσs hs hℓm θ
    simp only [hFdef, Function.comp_apply, h1, h2]

/-- **Lemma 3.2, corrected**: existence. -/
theorem exists_isArcWelding (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m = 2 * π) (α : ℝ) : ∃ f fb, IsArcWelding α ℓ s f fb := by
  obtain ⟨σ, L, hσ, hσs, hσα, -⟩ := exists_isFold_of_isArcIdentification hs hL hℓm α
  obtain ⟨F, hF⟩ := hσ.exists_isFoldMap
  have hℓ := hs.length_pos.le
  have hm := hs.pos_right
  set p := cis α
  set q := cis (α + ℓ)
  have hpq : F p - F q ≠ 0 := by
    intro h0
    have h1 : q = p := by
      rcases hF.eq_or_eq hσ (sub_eq_zero.1 h0) with h | h
      · exact h
      · rwa [hσα] at h
    have h2 := cis_injOn_Ico α (x₁ := α + ℓ) (x₂ := α)
      ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith [Real.two_pi_pos]⟩ h1
    linarith [hs.length_pos]
  set A := F p - F q
  set H : ℂ → ℂ := fun z ↦ (F z - F q) / A with hH
  obtain ⟨h, hhc, hhd, -, hFh⟩ := hF.exists_eq
  have hFc : ContinuousOn F (closedBall 0 1 \ {0}) := by
    refine ContinuousOn.congr ?_ hFh
    exact (continuousOn_const.div continuousOn_id
      fun z (hz : z ∈ closedBall (0 : ℂ) 1 \ {0}) ↦ hz.2).add (hhc.mono sdiff_subset)
  have hHne : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, H z ≠ 0 := by
    intro z hz h0
    have h1 : F q = F z := by
      have := (div_eq_zero_iff.1 h0).resolve_right hpq
      exact (sub_eq_zero.1 this).symm
    have h2 : q = z := hF.eq_of_eq hσ hz (cis_mem_closedBall_sdiff _) h1
    have h3 := mem_ball_zero_iff.1 hz.1
    rw [← h2, norm_cis] at h3
    exact lt_irrefl _ h3
  have hHX : IsExteriorMap H (1 / A) := by
    refine ⟨⟨one_div_ne_zero hpq, fun z ↦ (h z - F q) / A, (hhd.sub_const _).div_const _,
      fun z hz ↦ ?_⟩, fun x hx y hy hxy ↦ ?_⟩
    · simp only [hH, hFh z ⟨ball_subset_closedBall hz.1, hz.2⟩]
      ring
    · exact (hF.isExteriorMap hσ).injOn hx hy (sub_left_inj.1 ((div_left_inj₀ hpq).1 hxy))
  have h0H : (0 : ℂ) ∈ omitted H := by
    rintro ⟨z, hz, he⟩
    exact hHne z hz he
  obtain ⟨hadm, -⟩ := hHX.isAdmissibleMap_inv (E := ∅) (notMem_empty _) (by simpa using h0H)
  set f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (H z)⁻¹ with hf
  set fb : ℂ → OnePoint ℂ := fun z ↦ if z = 0 then ((0 : ℂ) : OnePoint ℂ) else invSphere (H z)
    with hfb
  have hfbc : ∀ θ, fb (cis θ) = invSphere (H (cis θ)) := fun θ ↦ ite_eq_right (cis_ne_zero θ)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ) := by
    intro z hz
    by_cases hz0 : z = 0
    · simp only [hfb, hf, hz0, ite_true]
    simp only [hfb, hf, invSphere, hz0, hHne z ⟨hz, hz0⟩, ite_false]
  refine ⟨f, fb, hadm.differentiableOn, hadm.injOn, ite_eq_left rfl, ?_, heq, ?_, ?_,
    fun x hx ↦ ?_⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have h1 : ContinuousAt (fun z ↦ (f z : OnePoint ℂ)) 0 :=
        OnePoint.continuous_coe.continuousAt.comp
          (hadm.differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with y hy using (heq y hy).symm
    have hne : ∀ᶠ y in 𝓝[closedBall (0 : ℂ) 1] z, y ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hz0)
    have h1 : ContinuousWithinAt F (closedBall 0 1) z :=
      (hFc z ⟨hz, hz0⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hne)
    have h2 : ContinuousWithinAt (fun y ↦ invSphere (H y)) (closedBall 0 1) z :=
      continuous_invSphere.continuousAt.comp_continuousWithinAt
        ((h1.sub continuousWithinAt_const).div_const _)
    refine h2.congr_of_eventuallyEq ?_ (ite_eq_right hz0)
    filter_upwards [hne] with y hy using ite_eq_right hy
  · have h1 : H p = 1 := div_self hpq
    rw [hfbc, h1, invSphere, ite_eq_right one_ne_zero, inv_one]
  · have h1 : H q = 0 := by simp only [hH, sub_self, zero_div]
    rw [hfbc, h1, invSphere, ite_eq_left rfl]
  · have h1 : F (cis (α - s x)) = F (cis (α + x)) := by rw [← hσs x hx, hF.glue]
    simp only [hfbc, hH, h1]

/-- **Lemma 3.2, corrected**: uniqueness. -/
theorem IsArcWelding.eqOn (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m = 2 * π) {f g : ℂ → ℂ} {fb gb : ℂ → OnePoint ℂ} (hf : IsArcWelding α ℓ s f fb)
    (hg : IsArcWelding α ℓ s g gb) : EqOn f g (ball 0 1) ∧ EqOn fb gb (closedBall 0 1) := by
  obtain ⟨σ, L, hσ, hσs, -, -⟩ := exists_isFold_of_isArcIdentification hs hL hℓm α
  obtain ⟨F, c, hF, hFfb, hFf⟩ := hf.exists_isFoldMap hσ hσs hs hℓm
  obtain ⟨G, d, hG, hGgb, hGg⟩ := hg.exists_isFoldMap hσ hσs hs hℓm
  obtain ⟨b, hb⟩ := hσ.isFoldMap_unique hF hG
  have hq : ∀ (F : ℂ → ℂ) (fb : ℂ → OnePoint ℂ), fb (cis (α + ℓ)) = OnePoint.infty →
      fb (cis (α + ℓ)) = invSphere (F (cis (α + ℓ))) → F (cis (α + ℓ)) = 0 :=
    fun F fb h1 h2 ↦ invSphere_injective (by rw [← h2, h1, invSphere, ite_eq_left rfl])
  have hp : ∀ (F : ℂ → ℂ) (fb : ℂ → OnePoint ℂ), fb (cis α) = ((1 : ℂ) : OnePoint ℂ) →
      fb (cis α) = invSphere (F (cis α)) → F (cis α) = 1 :=
    fun F fb h1 h2 ↦ invSphere_injective (by
      rw [← h2, h1, invSphere, ite_eq_right one_ne_zero, inv_one])
  have hb0 : b = 0 := by
    have := hb _ (cis_mem_closedBall_sdiff (α + ℓ))
    rw [hq F fb hf.map_end (hFfb _ (cis_mem_closedBall_sdiff _)),
      hq G gb hg.map_end (hGgb _ (cis_mem_closedBall_sdiff _)), mul_zero,
      zero_add] at this
    exact this.symm
  have hdc : d / c = 1 := by
    have := hb _ (cis_mem_closedBall_sdiff α)
    rw [hp F fb hf.map_start (hFfb _ (cis_mem_closedBall_sdiff _)),
      hp G gb hg.map_start (hGgb _ (cis_mem_closedBall_sdiff _)), hb0,
      mul_one, add_zero] at this
    exact this.symm
  have hFG : EqOn F G (closedBall 0 1 \ {0}) := fun z hz ↦ by
    rw [hb z hz, hdc, hb0, one_mul, add_zero]
  have hfg : EqOn f g (ball 0 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hf.map_zero, hg.map_zero]
    have h1 := hFG ⟨ball_subset_closedBall hz, hz0⟩
    rw [hFf z ⟨hz, hz0⟩, hGg z ⟨hz, hz0⟩] at h1
    exact inv_injective h1
  refine ⟨hfg, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [hf.eq_coe 0 h0, hg.eq_coe 0 h0, hfg h0]
  rw [hFfb z ⟨hz, hz0⟩, hGgb z ⟨hz, hz0⟩, hFG ⟨hz, hz0⟩]

/-- The image of the circle is a simple arc: `x ↦ fb (cis (α + x))` is injective on `[0, ℓ]`. -/
theorem IsArcWelding.injOn_arc (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m = 2 * π) {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ} (hf : IsArcWelding α ℓ s f fb) :
    InjOn (fun x ↦ fb (cis (α + x))) (Icc 0 ℓ) := by
  intro x hx y hy hxy
  obtain ⟨σ, L, hσ, hσs, -, -⟩ := exists_isFold_of_isArcIdentification hs hL hℓm α
  obtain ⟨F, c, hF, hFfb, -⟩ := hf.exists_isFoldMap hσ hσs hs hℓm
  have hFxy : F (cis (α + x)) = F (cis (α + y)) := by
    refine invSphere_injective ?_
    rw [← hFfb _ (cis_mem_closedBall_sdiff _), ← hFfb _ (cis_mem_closedBall_sdiff _)]
    exact hxy
  have hm := hs.pos_right
  have hp := Real.two_pi_pos
  rcases hF.eq_or_eq hσ hFxy with h | h
  · have h1 := cis_injOn_Ico α (x₁ := α + y) (x₂ := α + x)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ h
    linarith
  · rw [hσs x hx] at h
    obtain ⟨k, hk⟩ := cis_eq_cis_iff.1 h
    have hsx := hs.mem_Icc hx
    have hsum : y + s x = k * (2 * π) := by linarith
    have hk0 : (0 : ℤ) ≤ k := by
      have : (0 : ℝ) ≤ k := nonneg_of_mul_nonneg_left (by linarith [hy.1, hsx.1]) hp
      exact_mod_cast this
    have hk1 : k ≤ 1 := by
      have : (k : ℝ) ≤ 1 :=
        le_of_mul_le_mul_right (by linarith [hy.2, hsx.2]) hp
      exact_mod_cast this
    obtain rfl | rfl : k = 0 ∨ k = 1 := by lia
    · rw [Int.cast_zero, zero_mul] at hsum
      have hsx0 : s x = s 0 := by
        rw [hs.map_zero]
        linarith [hsx.1, hy.1]
      have := hs.strictMonoOn.injOn hx (left_mem_Icc.2 hs.length_pos.le) hsx0
      linarith [hsx.1, hy.1]
    · rw [Int.cast_one, one_mul] at hsum
      have hsx0 : s x = s ℓ := by
        rw [hs.map_length]
        linarith [hsx.2, hy.2]
      have := hs.strictMonoOn.injOn hx (right_mem_Icc.2 hs.length_pos.le) hsx0
      linarith [hsx.2, hy.2]

/-- The map is onto the complement of the arc. -/
theorem IsArcWelding.image_ball (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m = 2 * π) {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ} (hf : IsArcWelding α ℓ s f fb) :
    f '' ball 0 1 = {w : ℂ | ∀ x ∈ Icc 0 ℓ, fb (cis (α + x)) ≠ (w : OnePoint ℂ)} := by
  obtain ⟨σ, L, hσ, hσs, -, -⟩ := exists_isFold_of_isArcIdentification hs hL hℓm α
  obtain ⟨F, c, hF, hFfb, hFf⟩ := hf.exists_isFoldMap hσ hσs hs hℓm
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩ x hx he
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hf.map_zero] at he
      exact hf.fb_ne_zero (cis_mem_closedBall_sdiff _) he
    have hw : f z ≠ 0 := fun h0 ↦ hz0 (hf.injOn hz h00 (h0.trans hf.map_zero.symm))
    have h1 : F (cis (α + x)) = F z := by
      refine invSphere_injective ?_
      rw [← hFfb _ (cis_mem_closedBall_sdiff _), he, hFf z ⟨hz, hz0⟩, invSphere,
        ite_eq_right (inv_ne_zero hw),
        inv_inv]
    have h2 := hF.eq_of_eq hσ ⟨hz, hz0⟩ (cis_mem_closedBall_sdiff _) h1
    rw [← h2, mem_ball_zero_iff, norm_cis] at hz
    exact lt_irrefl _ hz
  · intro hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, h00, hf.map_zero⟩
    obtain ⟨z, hz, hFz⟩ : w⁻¹ ∈ F '' (closedBall 0 1 \ {0}) := by
      rw [hF.image_eq hσ]
      trivial
    have hfbz : fb z = (w : OnePoint ℂ) := by
      rw [hFfb z hz, hFz, invSphere, ite_eq_right (inv_ne_zero hw0), inv_inv]
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hlt | heq
    · have h1 := mem_ball_zero_iff.2 hlt
      refine ⟨z, h1, OnePoint.coe_injective ?_⟩
      rw [← hf.eq_coe z h1, hfbz]
    · obtain ⟨x, hx, h1, -⟩ := hf.exists_mem_arc hσ hσs hs hℓm z.arg
      rw [cis_arg heq, hfbz] at h1
      exact absurd h1.symm (hw x hx)

end PolyaTchebotarev
