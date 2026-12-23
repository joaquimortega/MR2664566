/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Partition
public import PolyaTchebotarev.Capacity.Exterior
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Topology.ConnectedComponents

/-!
# Two pairs do not cross

Let `F` be a conformal map of the punctured disc, continuous up to the circle, whose omitted set
has empty interior. If `F` identifies the points `cis θ₁`, `cis φ₁` and the points `cis θ₂`,
`cis φ₂`, with `θ₁ < θ₂ < φ₁ < φ₂ < θ₁ + 2π`, then the two values coincide
(`IsExteriorMap.not_crossing`). This is used for the nestedness of the partition in Theorem 1.1
of J. Ortega-Cerdà and B. Pridhnani, *The Pólya–Tchebotaröv problem*.

The proof uses the Jordan curve theorem. The image `C` of the chord `[cis θ₁, cis φ₁]` is a Jordan
curve. The images of the two halves of the disc are connected, their closures contain the second
value `p'`, and they do not meet `C`. Since the omitted set has empty interior, the union of the two
images and `p'` is dense in the complement of `C`, which would therefore be connected. The value
`F (cis θ)` lies in `omitted F` by `IsExteriorMap.image_sphere`. The theorem assumes that the chord
`[cis θ₁, cis φ₁]` does not pass through the origin.

See `blueprint/M14_NonCrossing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A convex open set without the origin is preconnected. -/
private lemma isPreconnected_convex_sdiff_zero {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D) :
    IsPreconnected (D \ {0}) := by
  refine hD.isPreconnected.sdiff_of_isDiscrete (isClosed_singleton.preimage continuous_subtypeVal)
    ((Set.finite_singleton (0 : ℂ)).isDiscrete.preimage continuous_subtypeVal.continuousOn
      Subtype.val_injective) fun x _ W hW ↦ ?_
  have : Nonempty D := ⟨x⟩
  have he := ho.isOpenEmbedding_subtypeVal
  exact TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source (E := ℂ)
    (by simp [Complex.rank_real_complex]) (he.toOpenPartialHomeomorph) (by simp) hW

/-- The points of the closed disc on the line through `cis (m - δ)` and `cis (m + δ)` are the
points of the chord. -/
private lemma mem_segment_of_re_eq {m δ : ℝ} (hδ : 0 < Real.sin δ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : (z * cis (-m)).re = Real.cos δ) : z ∈ segment ℝ (cis (m - δ)) (cis (m + δ)) := by
  set w := z * cis (-m) with hw
  have hwn : ‖w‖ ≤ 1 := by rwa [hw, norm_mul, norm_cis, mul_one]
  have him : |w.im| ≤ Real.sin δ := by
    refine abs_le_of_sq_le_sq ?_ hδ.le
    have h1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have h2 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hwn
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      linarith
    rw [h] at h1
    linarith [Real.sin_sq_add_cos_sq δ]
  obtain ⟨h1, h2⟩ := abs_le.1 him
  set t := (w.im + Real.sin δ) / (2 * Real.sin δ)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have ht2 : t * (2 * Real.sin δ) = w.im + Real.sin δ := div_mul_cancel₀ _ (by positivity)
  have hcis : ∀ x : ℝ, cis x = Real.cos x + Real.sin x * I := fun x ↦ by
    rw [cis, Complex.exp_mul_I, ofReal_cos, ofReal_sin]
  have hw' : w = (1 - t) • cis (-δ) + t • cis δ := by
    apply Complex.ext
    · simp only [hcis, Real.cos_neg, Real.sin_neg, add_re, real_smul, mul_re, ofReal_re,
        ofReal_im, I_re, I_im, add_im, mul_im]
      rw [h]
      ring
    · simp only [hcis, Real.cos_neg, Real.sin_neg, add_re, real_smul, mul_re, ofReal_re,
        ofReal_im, I_re, I_im, add_im, mul_im]
      linear_combination -ht2
  have hzw : z = w * cis m := by
    rw [hw, mul_assoc, ← cis_add, neg_add_cancel]
    simp [cis]
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  rw [hzw, hw', sub_eq_neg_add m, cis_add, add_comm m, cis_add]
  simp only [real_smul]
  ring

/-! ### The chord -/

/-- The image of a segment whose end points have the same value, under a map injective on the rest
of it, is a Jordan curve. -/
private lemma isJordanCurve_image_segment {F : ℂ → ℂ} {x y : ℂ}
    (hc : ContinuousOn F (segment ℝ x y)) (hxy : F x = F y)
    (hinj : InjOn (fun t : ℝ ↦ F (AffineMap.lineMap x y t)) (Ico 0 1)) :
    TauCeti.IsJordanCurve (F '' segment ℝ x y) := by
  set γ : ℝ → ℂ := fun t ↦ F (AffineMap.lineMap x y t) with hγ
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine hc.comp (AffineMap.lineMap_continuous.continuousOn) fun t ht ↦ ?_
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have h01 : γ 0 = γ 1 := by simpa [hγ] using hxy
  have h01' : γ 0 = γ (0 + 1) := by rwa [zero_add]
  set g : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIco 1 0 γ
  have hgc : Continuous g := AddCircle.liftIco_continuous h01' (by rwa [zero_add])
  have hgv : ∀ t ∈ Ico (0 : ℝ) 1, g t = γ t := fun t ht ↦
    AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have hsur : ∀ a : AddCircle (1 : ℝ), ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = a := by
    intro a
    have h1 : ((AddCircle.equivIco (1 : ℝ) 0 a : ℝ)) ∈ Ico (0 : ℝ) 1 := by
      simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 a).property
    exact ⟨_, h1, (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply a⟩
  have hgi : Function.Injective g := by
    intro a b hab
    obtain ⟨s, hs, rfl⟩ := hsur a
    obtain ⟨t, ht, rfl⟩ := hsur b
    rw [hgv s hs, hgv t ht] at hab
    rw [hinj hs ht hab]
  have hrange : range g = F '' segment ℝ x y := by
    rw [segment_eq_image_lineMap, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsur a
      exact ⟨t, Ico_subset_Icc_self ht, (hgv t ht).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h1 | h1
      · exact ⟨t, hgv t ⟨ht.1, h1⟩⟩
      · refine ⟨(0 : ℝ), ?_⟩
        rw [hgv 0 ⟨le_rfl, one_pos⟩, h01, h1]
  rw [TauCeti.isJordanCurve_iff, ← hrange]
  exact ⟨(hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.symm.trans
    (AddCircle.homeomorphCircle one_ne_zero)⟩

/-- A chord of the circle which misses the origin lies in the punctured closed disc. -/
private lemma segment_subset_closedBall_sdiff {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h0 : (0 : ℂ) ∉ segment ℝ x y) : segment ℝ x y ⊆ closedBall 0 1 \ {0} := fun s hs ↦
  ⟨(convex_closedBall (0 : ℂ) 1).segment_subset (by simp [hx]) (by simp [hy]) hs,
    fun hs0 ↦ h0 (hs0 ▸ hs)⟩

/-- The open chord between two points of the circle lies in the punctured disc. -/
private lemma lineMap_mem_ball_sdiff {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
    (h0 : (0 : ℂ) ∉ segment ℝ x y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    AffineMap.lineMap x y t ∈ ball (0 : ℂ) 1 \ {0} := by
  have hseg : AffineMap.lineMap x y t ∈ segment ℝ x y := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  refine ⟨?_, (segment_subset_closedBall_sdiff hx hy h0 hseg).2⟩
  rw [mem_ball_zero_iff, AffineMap.lineMap_apply_module]
  exact norm_combo_lt_of_ne hx.le hy.le hxy (by linarith [ht.2]) ht.1 (by ring)

/-- The image of a chord whose end points have the same value is a Jordan curve. -/
private lemma isJordanCurve_image_chord {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) (h0 : (0 : ℂ) ∉ segment ℝ x y) (heq : F x = F y) (hFx : F x ∈ omitted F) :
    TauCeti.IsJordanCurve (F '' segment ℝ x y) := by
  set γ : ℝ → ℂ := fun t ↦ F (AffineMap.lineMap x y t) with hγ
  have hopen : ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y t ∈ ball (0 : ℂ) 1 \ {0} :=
    fun t ht ↦ lineMap_mem_ball_sdiff hx hy hxy h0 ht
  have h00 : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ F x := fun t ht he ↦ hFx ⟨_, hopen t ht, he⟩
  have hinj : InjOn γ (Ico 0 1) := by
    intro s hs t ht hst
    rcases hs.1.lt_or_eq with hs0 | hs0 <;> rcases ht.1.lt_or_eq with ht0 | ht0
    · exact AffineMap.lineMap_injective ℝ hxy
        (h.injOn (hopen s ⟨hs0, hs.2⟩) (hopen t ⟨ht0, ht.2⟩) hst)
    · rw [← ht0] at hst
      simp only [hγ, AffineMap.lineMap_apply_zero] at hst
      exact absurd hst (h00 s ⟨hs0, hs.2⟩)
    · rw [← hs0] at hst
      simp only [hγ, AffineMap.lineMap_apply_zero] at hst
      exact absurd hst.symm (h00 t ⟨ht0, ht.2⟩)
    · rw [← hs0, ← ht0]
  exact isJordanCurve_image_segment (hcont.mono (segment_subset_closedBall_sdiff hx hy h0)) heq hinj

/-! ### The two halves of the disc -/

/-- The signed distance of `z` to the line through `cis (m - δ)` and `cis (m + δ)`, positive on the
side of `cis m`. -/
private def chordSide (m δ : ℝ) (z : ℂ) : ℝ := (z * cis (-m)).re - Real.cos δ

private lemma continuous_chordSide (m δ : ℝ) : Continuous (chordSide m δ) := by
  unfold chordSide
  fun_prop

private lemma chordSide_cis (m δ θ : ℝ) :
    chordSide m δ (cis θ) = Real.cos (θ - m) - Real.cos δ := by
  simp only [chordSide, ← cis_add, ← sub_eq_add_neg]
  rw [cis, Complex.exp_ofReal_mul_I_re]

private lemma chordSide_lineMap (m δ t : ℝ) :
    chordSide m δ (AffineMap.lineMap (cis (m - δ)) (cis (m + δ)) t) = 0 := by
  have e1 : (cis (m - δ) * cis (-m)).re = Real.cos δ := by
    have := chordSide_cis m δ (m - δ)
    rw [show m - δ - m = -δ by ring, Real.cos_neg, sub_self] at this
    exact sub_eq_zero.1 this
  have e2 : (cis (m + δ) * cis (-m)).re = Real.cos δ := by
    have := chordSide_cis m δ (m + δ)
    rw [add_sub_cancel_left, sub_self] at this
    exact sub_eq_zero.1 this
  have e3 : AffineMap.lineMap (cis (m - δ)) (cis (m + δ)) t * cis (-m) =
      (1 - t) • (cis (m - δ) * cis (-m)) + t • (cis (m + δ) * cis (-m)) := by
    rw [AffineMap.lineMap_apply_module]
    simp only [real_smul]
    ring
  simp only [chordSide, e3, add_re, smul_re, e1, e2, smul_eq_mul]
  ring

/-- The two halves of the punctured disc have connected images. -/
private lemma isPreconnected_image_halfDisc {F : ℂ → ℂ}
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (m δ : ℝ) {T : Set ℝ} (hT : Convex ℝ T)
    (hTo : IsOpen T) : IsPreconnected (F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' T) \ {0})) := by
  have hconv : Convex ℝ (ball (0 : ℂ) 1 ∩ chordSide m δ ⁻¹' T) := by
    refine (convex_ball _ _).inter ?_
    have : chordSide m δ ⁻¹' T = (Complex.reLm ∘ₗ LinearMap.mulRight ℝ (cis (-m))) ⁻¹'
        ((fun x ↦ -Real.cos δ + x) ⁻¹' T) := by
      ext z
      simp [chordSide, sub_eq_neg_add]
    rw [this]
    exact (hT.translate_preimage_right _).linear_preimage _
  have hSo : IsOpen (ball (0 : ℂ) 1 ∩ chordSide m δ ⁻¹' T) :=
    isOpen_ball.inter (hTo.preimage (continuous_chordSide m δ))
  exact (isPreconnected_convex_sdiff_zero hconv hSo).image F
    (hcont.mono (sdiff_subset_sdiff_left (inter_subset_left.trans ball_subset_closedBall)))

/-- The value at a point of the circle is in the closure of the image of the half on its side. -/
private lemma mem_closure_image_halfDisc {F : ℂ → ℂ}
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (m δ θ : ℝ) {T : Set ℝ} (hT : IsOpen T)
    (hθ : chordSide m δ (cis θ) ∈ T) :
    F (cis θ) ∈ closure (F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' T) \ {0})) := by
  set S := (ball (0 : ℂ) 1 ∩ chordSide m δ ⁻¹' T) \ {0}
  have hSsub : S ⊆ closedBall 0 1 \ {0} :=
    sdiff_subset_sdiff_left (inter_subset_left.trans ball_subset_closedBall)
  have hx : cis θ ∈ closedBall (0 : ℂ) 1 \ {0} := ⟨by simp [norm_cis], cis_ne_zero θ⟩
  have hxS : cis θ ∈ closure S := by
    have htend : Tendsto (fun r : ℝ ↦ r • cis θ) (𝓝[<] 1) (𝓝 (cis θ)) := by
      have : Continuous fun r : ℝ ↦ r • cis θ := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    have hT' : ∀ᶠ r : ℝ in 𝓝[<] 1, chordSide m δ (r • cis θ) ∈ T :=
      (((continuous_chordSide m δ).tendsto _).comp htend).eventually (hT.mem_nhds hθ)
    filter_upwards [hT', Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr hr01
    refine ⟨⟨?_, hr⟩, smul_ne_zero hr01.1.ne' (cis_ne_zero θ)⟩
    rw [mem_ball_zero_iff, norm_smul, norm_cis, mul_one, Real.norm_of_nonneg hr01.1.le]
    exact hr01.2
  exact ((hcont _ hx).mono hSsub).mem_closure_image hxS

/-- The image of a half of the disc does not meet the image of the chord. -/
private lemma image_halfDisc_subset_compl {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) {m δ : ℝ}
    (hxy : cis (m - δ) ≠ cis (m + δ))
    (h0 : (0 : ℂ) ∉ segment ℝ (cis (m - δ)) (cis (m + δ)))
    (heq : F (cis (m - δ)) = F (cis (m + δ))) (hFx : F (cis (m - δ)) ∈ omitted F) {T : Set ℝ}
    (hT : (0 : ℝ) ∉ T) :
    F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' T) \ {0}) ⊆
      (F '' segment ℝ (cis (m - δ)) (cis (m + δ)))ᶜ := by
  rintro _ ⟨z, ⟨⟨hz, hzT⟩, hz0⟩, rfl⟩ ⟨s, hs, hsz⟩
  rw [segment_eq_image_lineMap] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hzD : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz, hz0⟩
  rcases ht.1.lt_or_eq with ht0 | ht0
  · rcases ht.2.lt_or_eq with ht1 | ht1
    · have := h.injOn
        (lineMap_mem_ball_sdiff (norm_cis _) (norm_cis _) hxy h0 ⟨ht0, ht1⟩) hzD hsz
      rw [← this, mem_preimage, chordSide_lineMap] at hzT
      exact hT hzT
    · rw [ht1, AffineMap.lineMap_apply_one, ← heq] at hsz
      exact hFx ⟨z, hzD, hsz.symm⟩
  · rw [← ht0, AffineMap.lineMap_apply_zero] at hsz
    exact hFx ⟨z, hzD, hsz.symm⟩

/-- If the omitted set has empty interior, the images of the two halves of the disc are dense in
the complement of the image of the chord. -/
private lemma compl_image_chord_subset_closure {F : ℂ → ℂ} (hint : interior (omitted F) = ∅)
    {m δ : ℝ} (hsin : 0 < Real.sin δ)
    (hC : IsClosed (F '' segment ℝ (cis (m - δ)) (cis (m + δ)))) :
    (F '' segment ℝ (cis (m - δ)) (cis (m + δ)))ᶜ ⊆
      closure (F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' Ioi 0) \ {0}) ∪
        F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' Iio 0) \ {0})) := by
  have hdense : Dense (F '' (ball 0 1 \ {0})) := by
    have := interior_eq_empty_iff_dense_compl.1 hint
    rwa [omitted, compl_compl] at this
  refine (hdense.open_subset_closure_inter hC.isOpen_compl).trans (closure_mono ?_)
  rintro _ ⟨hzC, z, hz, rfl⟩
  have hLz : chordSide m δ z ≠ 0 := by
    intro hLz
    exact hzC (mem_image_of_mem F
      (mem_segment_of_re_eq hsin (mem_ball_zero_iff.1 hz.1).le (sub_eq_zero.1 hLz)))
  rcases hLz.lt_or_gt with hlt | hgt
  · exact Or.inr ⟨z, ⟨⟨hz.1, hlt⟩, hz.2⟩, rfl⟩
  · exact Or.inl ⟨z, ⟨⟨hz.1, hgt⟩, hz.2⟩, rfl⟩

/-- **The pairs are nested**: if `F` identifies two pairs of points of the circle which separate
each other, then the two values are equal. -/
theorem IsExteriorMap.not_crossing {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    (hint : interior (omitted F) = ∅) {θ₁ θ₂ φ₁ φ₂ : ℝ} (h₁ : θ₁ < θ₂) (h₂ : θ₂ < φ₁)
    (h₃ : φ₁ < φ₂) (h₄ : φ₂ < θ₁ + 2 * π) (h0 : (0 : ℂ) ∉ segment ℝ (cis θ₁) (cis φ₁))
    (heq₁ : F (cis θ₁) = F (cis φ₁)) (heq₂ : F (cis θ₂) = F (cis φ₂)) :
    F (cis θ₁) = F (cis θ₂) := by
  by_contra hne
  have hmem : ∀ θ : ℝ, F (cis θ) ∈ omitted F := fun θ ↦ by
    rw [← h.image_sphere hcont hint]
    exact mem_image_of_mem F (by simp [norm_cis])
  obtain ⟨m, δ, rfl, rfl⟩ : ∃ m δ : ℝ, θ₁ = m - δ ∧ φ₁ = m + δ :=
    ⟨(θ₁ + φ₁) / 2, (φ₁ - θ₁) / 2, by ring, by ring⟩
  have hδ0 : 0 < δ := by linarith
  have hδπ : δ < π := by linarith
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  have hxy : cis (m - δ) ≠ cis (m + δ) := by
    intro he
    have := cis_injOn_Ico (m - δ) ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
      ⟨by linarith, by linarith⟩ he
    linarith
  set C := F '' segment ℝ (cis (m - δ)) (cis (m + δ))
  have hJ : TauCeti.IsJordanCurve C :=
    isJordanCurve_image_chord h hcont (norm_cis _) (norm_cis _) hxy h0 heq₁ (hmem _)
  have hpos : 0 < chordSide m δ (cis θ₂) := by
    rw [chordSide_cis, sub_pos, ← Real.cos_abs (θ₂ - m)]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ.le ?_
    rw [abs_lt]
    constructor <;> linarith
  have hneg : chordSide m δ (cis φ₂) < 0 := by
    rw [chordSide_cis, sub_neg]
    rcases le_or_gt (φ₂ - m) π with hle | hgt
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le hle (by linarith)
    · rw [← Real.cos_two_pi_sub (φ₂ - m)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le (by linarith) (by linarith)
  -- the images of the two halves of the disc, with the second value
  set p' := F (cis θ₂)
  set W₁ := F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' Ioi 0) \ {0})
  set W₂ := F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' Iio 0) \ {0})
  have hp1 : p' ∈ closure W₁ := mem_closure_image_halfDisc hcont m δ θ₂ isOpen_Ioi hpos
  have hp2 : p' ∈ closure W₂ := by
    rw [heq₂]
    exact mem_closure_image_halfDisc hcont m δ φ₂ isOpen_Iio hneg
  have hW : IsPreconnected ((W₁ ∪ {p'}) ∪ (W₂ ∪ {p'})) := by
    have hone : ∀ V : Set ℂ, IsPreconnected V → p' ∈ closure V →
        IsPreconnected (V ∪ {p'}) := fun V hV hp ↦
      hV.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hp))
    exact IsPreconnected.union p' (mem_union_right _ rfl) (mem_union_right _ rfl)
      (hone _ (isPreconnected_image_halfDisc hcont m δ (convex_Ioi 0) isOpen_Ioi) hp1)
      (hone _ (isPreconnected_image_halfDisc hcont m δ (convex_Iio 0) isOpen_Iio) hp2)
  have hp'C : p' ∈ Cᶜ := by
    rintro ⟨s, hs, hsp⟩
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rcases ht.1.lt_or_eq with ht0 | ht0
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · exact hmem θ₂
          ⟨_, lineMap_mem_ball_sdiff (norm_cis _) (norm_cis _) hxy h0 ⟨ht0, ht1⟩, hsp⟩
      · rw [ht1, AffineMap.lineMap_apply_one, ← heq₁] at hsp
        exact hne hsp
    · rw [← ht0, AffineMap.lineMap_apply_zero] at hsp
      exact hne hsp
  have hdisj : ∀ T : Set ℝ, (0 : ℝ) ∉ T →
      F '' ((ball 0 1 ∩ chordSide m δ ⁻¹' T) \ {0}) ⊆ Cᶜ := fun T hT ↦
    image_halfDisc_subset_compl h hxy h0 heq₁ (hmem _) hT
  have hsub : (W₁ ∪ {p'}) ∪ (W₂ ∪ {p'}) ⊆ Cᶜ :=
    union_subset (union_subset (hdisj _ (by simp)) (singleton_subset_iff.2 hp'C))
      (union_subset (hdisj _ (by simp)) (singleton_subset_iff.2 hp'C))
  have hsup : Cᶜ ⊆ closure ((W₁ ∪ {p'}) ∪ (W₂ ∪ {p'})) :=
    (compl_image_chord_subset_closure hint hsin hJ.isCompact.isClosed).trans
      (closure_mono (union_subset_union subset_union_left subset_union_left))
  exact hJ.not_isPreconnected_compl (hW.subset_closure hsub hsup)

end PolyaTchebotarev
