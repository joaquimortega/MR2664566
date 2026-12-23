/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Extraction
public import PolyaTchebotarev.Extremal.LengthArea

/-!
# Laurentiev's theorem

The extremal continua are exactly the omitted sets of the exterior weldings whose leaves are sent to
the given points (`IsExtremalContinuum.exists_isExteriorWelding`,
`IsExteriorWelding.isExtremalContinuum`), and they are unique (`IsExtremalContinuum.unique`).
The existence of the welding uses the extraction of a partition from the exterior map of an extremal
continuum; extremality and uniqueness use the comparison of areas. This is Laurentiev's theorem as
used in the paper of Ortega-Cerdà and Pridhnani.

The file also passes between the welding maps of the disc and the exterior weldings, and shows that
the image of the circle by a welding map is its boundary and is made of analytic arcs.

See `blueprint/M18_Laurentiev.md`.

## Conventions of the proofs

* In `IsWelding.exists_isExteriorWelding` the exterior welding is `z ↦ (fb z)⁻¹` on the whole
  closed disc, with `∞⁻¹ = 0`.
* `IsWelding.hasAnalyticArcs` and `IsWelding.compl_image` translate the map by `f 0` first.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial Pointwise

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The omitted set depends only on the values on the punctured disc. -/
lemma omitted_congr {F G : ℂ → ℂ} (h : EqOn F G (ball 0 1 \ {0})) : omitted F = omitted G := by
  unfold omitted
  rw [h.image_eq]

/-- The leaf points of a nested partition are on the unit circle. -/
lemma mem_sphere_of_mem_leafPoints {n : ℕ} {P : NestedPartition n} {ζ : ℂ}
    (h : ζ ∈ P.leafPoints) : ζ ∈ sphere (0 : ℂ) 1 := by
  obtain ⟨k, h1, -⟩ := h
  simp [h1, norm_cis]

/-- The capacity of a nonempty set is at most `M ^ (1 / deg p)` if `p` is monic, not constant,
and `‖p‖ ≤ M` on the set. -/
lemma logCapacity_le_of_norm_eval_le {L : Set ℂ} (hL : L.Nonempty) {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 0 < p.natDegree) {M : ℝ} (hM : ∀ z ∈ L, ‖p.eval z‖ ≤ M) :
    logCapacity L ≤ M ^ (1 / (p.natDegree : ℝ)) := by
  have hpos : ∀ q : ℂ[X], 0 ≤ sSup ((fun z ↦ ‖q.eval z‖) '' L) := fun q ↦
    Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)
  have hbdd : BddBelow (range fun q : {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} ↦
      (sSup ((fun z ↦ ‖q.val.eval z‖) '' L)) ^ (1 / (q.val.natDegree : ℝ))) :=
    ⟨0, by
      rintro _ ⟨q, rfl⟩
      exact Real.rpow_nonneg (hpos _) _⟩
  refine (ciInf_le hbdd ⟨p, hp, hdeg⟩).trans (Real.rpow_le_rpow (hpos p) ?_ (by positivity))
  exact csSup_le (hL.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)

/-- **The structure of an extremal continuum.** It is the omitted set of its exterior map, which is
an exterior welding with the points of `E` at nodes and all leaves sent to `E`. -/
theorem IsExtremalContinuum.exists_isExteriorWelding {E K : Set ℂ} (hE : E.Finite)
    (hn : E.Nontrivial) (hK : IsExtremalContinuum E K) {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (hFK : omitted F = TauCeti.filledHull K) :
    K = omitted F ∧ ∃ (n : ℕ) (P : NestedPartition n) (G : ℂ → ℂ),
      EqOn G F (ball 0 1 \ {0}) ∧ IsExteriorWelding P G c ∧
      (∀ a ∈ E, ∃ j, G (P.node j) = a) ∧
      (∀ j, G (P.node j) ∈ E ∨ 3 ≤ {i | G (P.node i) = G (P.node j)}.ncard) ∧
      ∀ ζ ∈ P.leafPoints, G ζ ∈ E := by
  lift E to Finset ℂ using hE
  have h2 : 2 ≤ E.card := Finset.one_lt_card_iff_nontrivial.2 hn
  obtain ⟨p, hp, hKO⟩ := hK.exists_isGoluzinMap h2 hF hFK
  obtain ⟨G, hGF, hcont⟩ := hp.exists_continuousOn
  have hG := hp.congr hGF
  obtain ⟨n, P, hw, hnode, hleaf⟩ := hG.exists_partition hcont
  have node_norm : ∀ j, ‖P.node j‖ = 1 := fun j ↦ norm_cis _
  refine ⟨hKO, n, P, G, hGF, hw, fun a ha ↦ ?_, fun j ↦ ?_, fun ζ hζ ↦ (hleaf ζ hζ).1⟩
  · have := hG.subset ha
    rw [← hG.image_sphere hcont] at this
    obtain ⟨ζ, hζ, rfl⟩ := this
    obtain ⟨k, rfl⟩ := (hnode ζ (mem_sphere_zero_iff_norm.1 hζ)).2 (Or.inl ha)
    exact ⟨k, rfl⟩
  by_cases h : G (P.node j) ∈ E
  · exact Or.inl h
  right
  have hr := ((hnode _ (node_norm j)).1 ⟨j, rfl⟩).resolve_left h
  have hO : G (P.node j) ∈ omitted G := by
    rw [← hG.image_sphere hcont]
    exact mem_image_of_mem G (mem_sphere_zero_iff_norm.2 (node_norm j))
  have hroot := (Polynomial.rootMultiplicity_pos hG.monic.ne_zero).2 hr
  have hlo : 3 ≤ localOrder E p (G (P.node j)) := by
    simp only [localOrder, Finset.mem_coe.not.1 h, ite_false]
    lia
  rw [← hG.ncard_preimage hcont hO] at hlo
  refine hlo.trans ?_
  rw [← ncard_image_of_injective {i | G (P.node i) = G (P.node j)} P.node_injective]
  refine ncard_le_ncard ?_ ((toFinite _).image _)
  rintro ζ ⟨hζ, hv⟩
  obtain ⟨k, rfl⟩ := (hnode ζ (mem_sphere_zero_iff_norm.1 hζ)).2 (Or.inr (by rw [hv]; exact hr))
  exact ⟨k, hv, rfl⟩

/-- An exterior welding whose leaves are sent to points of `E` is extremal for `E`. -/
theorem IsExteriorWelding.isExtremalContinuum {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsExteriorWelding P F c) {E : Set ℂ} (hsub : E ⊆ omitted F)
    (hleaf : ∀ ζ ∈ P.leafPoints, F ζ ∈ E) : IsExtremalContinuum E (omitted F) := by
  refine ⟨h.toIsExteriorMap.isContinuum_omitted, hsub, fun K' hK' hEK' ↦ ?_⟩
  have hleafK : F '' P.leafPoints ⊆ K' := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hEK' (hleaf ζ hζ)
  -- competitors with more than one point
  have key : ∀ L : Set ℂ, IsContinuum L → L.Nontrivial → F '' P.leafPoints ⊆ L →
      ‖c‖ ≤ logCapacity L := by
    intro L hL hLn hFL
    obtain ⟨G, d, -, hG, hGO⟩ := exists_isExteriorMap hL hLn
    rw [← logCapacity_filledHull hL.isCompact hL.isConnected.nonempty, ← hGO,
      hG.logCapacity_omitted]
    exact h.norm_le hG (hGO ▸ hFL.trans (TauCeti.subset_filledHull))
  rw [h.toIsExteriorMap.logCapacity_omitted]
  rcases K'.subsingleton_or_nontrivial with hsing | hnt
  swap
  · exact key K' hK' hnt hleafK
  obtain ⟨a, ha⟩ := hK'.isConnected.nonempty
  have hle : ∀ ε : ℝ, 0 < ε → ‖c‖ ≤ ε := by
    intro ε hε
    set L := segment ℝ a (a + ε) with hL
    have hLc : IsContinuum L := by
      refine ⟨?_, (convex_segment _ _).isConnected ⟨a, left_mem_segment _ _ _⟩⟩
      rw [hL, segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hLn : L.Nontrivial :=
      ⟨a, left_mem_segment _ _ _, a + ε, right_mem_segment _ _ _, by simpa using hε.ne'⟩
    have hFL : F '' P.leafPoints ⊆ L := fun w hw ↦
      hsing (hleafK hw) ha ▸ left_mem_segment _ _ _
    refine (key L hLc hLn hFL).trans ?_
    have hsub : L ⊆ closedBall a ε := (convex_closedBall a ε).segment_subset
      (mem_closedBall_self hε.le) (show a + (ε : ℂ) ∈ closedBall a ε by simp [abs_of_pos hε])
    have := logCapacity_le_of_norm_eval_le hLn.nonempty (Polynomial.monic_X_sub_C a)
      (by simp) (M := ε) fun z hz ↦ by simpa [dist_eq_norm] using mem_closedBall.1 (hsub hz)
    simpa using this
  have h0 : ‖c‖ ≤ 0 := le_of_forall_gt_imp_ge_of_dense hle
  exact absurd (norm_le_zero_iff.1 h0) h.hasSimplePole.1

/-- **Uniqueness of the extremal continuum.** -/
theorem IsExtremalContinuum.unique {E K L : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    (hK : IsExtremalContinuum E K) (hL : IsExtremalContinuum E L) : K = L := by
  rcases E.subsingleton_or_nontrivial with hsing | hnt
  · obtain ⟨a, ha⟩ := hne
    have key : ∀ M, IsExtremalContinuum E M → M = {a} := by
      intro M hM
      have haM := hM.subset ha
      have h0 : logCapacity M ≤ 0 := by
        rw [← logCapacity_singleton a]
        exact hM.logCapacity_le {a} ⟨isCompact_singleton, isConnected_singleton⟩
          fun x hx ↦ hsing hx ha
      rcases M.subsingleton_or_nontrivial with h1 | h1
      · exact h1.eq_singleton_of_mem haM
      · exact absurd (logCapacity_pos hM.isContinuum h1) h0.not_gt
    rw [key K hK, key L hL]
  obtain ⟨F, c, -, hF, hFK, -⟩ := hK.exists_isExteriorMap hnt
  obtain ⟨G, d, -, hG, hGL, -⟩ := hL.exists_isExteriorMap hnt
  obtain ⟨hKO, n, P, F', hF'F, hF', -, -, hleaf⟩ := hK.exists_isExteriorWelding hE hnt hF hFK
  obtain ⟨hLO, -⟩ := hL.exists_isExteriorWelding hE hnt hG hGL
  have hcap : logCapacity K = logCapacity L :=
    le_antisymm (hK.logCapacity_le L hL.isContinuum hL.subset)
      (hL.logCapacity_le K hK.isContinuum hK.subset)
  have heq : ‖(d : ℂ)‖ = ‖(c : ℂ)‖ := by
    rw [← hG.logCapacity_omitted, ← hF.logCapacity_omitted, ← hLO, ← hKO, hcap]
  have hsub : F' '' P.leafPoints ⊆ omitted G := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hLO ▸ hL.subset (hleaf ζ hζ)
  obtain ⟨u, hu, hGF⟩ := hF'.exists_rotation_of_norm_eq hG hsub heq
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.symm ▸ one_ne_zero)
  have hrot : (u * ·) '' (ball (0 : ℂ) 1 \ {0}) = ball 0 1 \ {0} := by
    change u • (ball (0 : ℂ) 1 \ {0}) = _
    rw [smul_set_sdiff₀ hu0, _root_.smul_ball hu0, smul_set_singleton]
    simp [hu]
  have himg : G '' (ball 0 1 \ {0}) = F '' (ball 0 1 \ {0}) := by
    conv_rhs => rw [← hrot, image_image]
    exact image_congr fun z hz ↦ (hGF z hz).trans (hF'F (hrot ▸ mem_image_of_mem _ hz))
  rw [hKO, hLO, omitted, omitted, himg]

/-- A univalent function on the unit disc maps open subsets of the disc to open sets. -/
private lemma isOpen_image_of_injOn_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {s : Set ℂ} (hs : IsOpen s) (hsub : s ⊆ ball 0 1) :
    IsOpen (f '' s) := by
  rcases (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected
    with ⟨w, hw⟩ | h1
  · have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by norm_num)
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h3 := hinj h2 h00 ((hw _ h2).trans (hw 0 h00).symm)
    norm_num at h3
  · exact h1 _ hsub hs

/-- A welding map with `f 0 = 0` has no zero on the closed disc without the origin. -/
private lemma IsWelding.fb_ne_zero {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) (h0 : f 0 = 0) {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1 \ {0}) : fb ζ ≠ ((0 : ℂ) : OnePoint ℂ) := by
  intro he
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rcases (mem_closedBall_zero_iff.1 hζ.1).lt_or_eq with hlt | heq
  · have h1 := mem_ball_zero_iff.2 hlt
    rw [h.eq_coe ζ h1, OnePoint.coe_eq_coe] at he
    exact hζ.2 (h.injOn h1 h00 (he.trans h0.symm))
  set r := (1 / 2 : ℝ) with hr
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by norm_num [hr])
  -- the image of a small disc is a neighbourhood of `0`
  have hopen : IsOpen (f '' ball 0 r) :=
    isOpen_image_of_injOn_ball h.differentiableOn h.injOn isOpen_ball hsub
  have hW : ((↑) : ℂ → OnePoint ℂ) '' (f '' ball 0 r) ∈ 𝓝 (fb ζ) := by
    rw [he]
    exact (OnePoint.isOpen_image_coe.2 hopen).mem_nhds
      (mem_image_of_mem _ ⟨0, mem_ball_self (by norm_num [hr]), h0⟩)
  have h1 := (h.continuousOn ζ hζ.1).preimage_mem_nhdsWithin hW
  have h2 : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_ball _ one_ne_zero]
    exact hζ.1
  have h3 : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] ζ, r < ‖z‖ :=
    nhdsWithin_le_nhds (continuousAt_const.eventually_lt continuous_norm.continuousAt
      (by rw [heq, hr]; norm_num))
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((Filter.Eventually.and
    (nhdsWithin_mono ζ ball_subset_closedBall h1) h3).and self_mem_nhdsWithin).exists
  obtain ⟨w, ⟨y, hy, hyw⟩, hw⟩ := hz1
  rw [h.eq_coe z hz3, OnePoint.coe_eq_coe] at hw
  have := h.injOn (hsub hy) hz3 (hyw.trans hw)
  rw [mem_ball_zero_iff, this] at hy
  exact lt_irrefl _ (hy.trans hz2)

/-- A welding map can be translated so that it vanishes at `0`. -/
private lemma IsWelding.sub_apply_zero {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) :
    IsWelding P (fun z ↦ f z - f 0) (fun z ↦ (fb z).map (· - f 0)) := by
  refine ⟨h.differentiableOn.sub_const _, fun x hx y hy he ↦ h.injOn hx hy (sub_left_inj.1 he),
    ?_, fun z hz ↦ by simp only [h.eq_coe z hz, OnePoint.map_some],
    fun k θ hθ ↦ by simp only [h.glue k θ hθ]⟩
  exact (Homeomorph.addRight (-f 0)).onePointCongr.continuous.comp_continuousOn h.continuousOn

/-- From a welding map `f` with `f 0 = 0` to the exterior welding `1 / f`. -/
theorem IsWelding.exists_isExteriorWelding {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) (h0 : f 0 = 0) :
    ∃ F, IsExteriorWelding P F (deriv f 0)⁻¹ ∧ (∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = (f z)⁻¹) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (fb ζ = OnePoint.infty ↔ F ζ = 0) ∧
        ∀ w : ℂ, fb ζ = (w : OnePoint ℂ) ↔ w ≠ 0 ∧ F ζ = w⁻¹ := by
  have hadm : IsAdmissibleMap ∅ f := ⟨h.differentiableOn, h.injOn, fun _ _ ↦ notMem_empty _, h0⟩
  have hX := hadm.isExteriorMap_inv.1
  set F : ℂ → ℂ := fun z ↦ (fb z).elim 0 Inv.inv with hFdef
  have hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = (f z)⁻¹ := fun z hz ↦ by
    simp only [hFdef, h.eq_coe z hz, OnePoint.elim_some]
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, fb z ≠ ((0 : ℂ) : OnePoint ℂ) :=
    fun z hz ↦ h.fb_ne_zero h0 hz
  have hFD : EqOn F (fun z ↦ (f z)⁻¹) (ball 0 1 \ {0}) := fun z hz ↦ hFf z hz.1
  refine ⟨F, ⟨⟨?_, ?_⟩, ?_, ?_⟩, hFD, fun ζ hζ ↦ ?_⟩
  · obtain ⟨hc, k, hk, hfk⟩ := hX.hasSimplePole
    exact ⟨hc, k, hk, fun z hz ↦ (hFD hz).trans (hfk z hz)⟩
  · exact hX.injOn.congr hFD.symm
  · intro z hz
    have hg : ContinuousAt (fun x : OnePoint ℂ ↦ x.elim 0 Inv.inv) (fb z) := by
      have := hne z hz
      induction hx : fb z using OnePoint.rec with
      | infty =>
        rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
          ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      | coe w =>
        rw [OnePoint.continuousAt_coe]
        refine continuousAt_inv₀ fun hw ↦ this ?_
        rw [hx, hw]
    exact hg.comp_continuousWithinAt ((h.continuousOn z hz.1).mono sdiff_subset)
  · intro k θ hθ
    simp only [hFdef, h.glue k θ hθ]
  · have hζ' : ζ ∈ closedBall (0 : ℂ) 1 \ {0} := by
      refine ⟨sphere_subset_closedBall hζ, ?_⟩
      rintro rfl
      simp at hζ
    have := hne ζ hζ'
    simp only [hFdef]
    induction hx : fb ζ using OnePoint.rec with
    | infty =>
      refine ⟨by simp, fun w ↦ ⟨fun hw ↦ absurd hw (OnePoint.infty_ne_coe w), ?_⟩⟩
      rintro ⟨hw0, hw⟩
      exact absurd (inv_eq_zero.1 hw.symm) hw0
    | coe v =>
      have hv : v ≠ 0 := fun hv ↦ this (by rw [hx, hv])
      simp only [OnePoint.coe_ne_infty, OnePoint.elim_some, inv_eq_zero, hv, OnePoint.coe_eq_coe,
        inv_inj, true_and]
      exact fun w ↦ ⟨fun hw ↦ ⟨hw ▸ hv, hw⟩, fun hw ↦ hw.2⟩

/-- The inversion, as a map from the plane to the Riemann sphere, is continuous. -/
private lemma continuous_inv_onePoint : Continuous fun w : ℂ ↦
    if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ) := by
  refine continuous_iff_continuousAt.2 fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, ite_eq_left rfl]
    have h1 : Tendsto (fun w : ℂ ↦ (w : OnePoint ℂ)) (Bornology.cobounded ℂ)
        (𝓝 OnePoint.infty) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (h1.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right hw).symm
  · have h1 : ContinuousAt (fun w : ℂ ↦ ((w⁻¹ : ℂ) : OnePoint ℂ)) w :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)
    refine h1.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with y hy
    exact (ite_eq_right hy).symm

/-- From an exterior welding `F` to the welding map `1 / (F - b)`, `b` in the omitted set. -/
theorem IsExteriorWelding.exists_isWelding {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsExteriorWelding P F c) {b : ℂ} (hb : b ∈ omitted F) :
    ∃ f fb, IsWelding P f fb ∧ f 0 = 0 ∧ deriv f 0 = c⁻¹ ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, f z = (F z - b)⁻¹) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (F ζ = b → fb ζ = OnePoint.infty) ∧
        (F ζ ≠ b → fb ζ = ((F ζ - b)⁻¹ : ℂ)) := by
  have hFb : IsExteriorMap (fun z ↦ F z - b) c := by
    obtain ⟨hc, k, hk, hFk⟩ := h.hasSimplePole
    refine ⟨⟨hc, fun z ↦ k z - b, hk.sub_const b, fun z hz ↦ by simp only [hFk z hz]; ring⟩,
      fun x hx y hy hxy ↦ h.injOn hx hy (sub_left_inj.1 hxy)⟩
  have hb0 : (0 : ℂ) ∈ omitted fun z ↦ F z - b := by
    rintro ⟨z, hz, he⟩
    exact hb ⟨z, hz, sub_eq_zero.1 he⟩
  obtain ⟨hadm, hderiv⟩ := hFb.isAdmissibleMap_inv (E := ∅) (notMem_empty _)
    (by simpa using hb0)
  set f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (F z - b)⁻¹ with hf
  set g : ℂ → OnePoint ℂ := fun w ↦ if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)
    with hg
  set fb : ℂ → OnePoint ℂ := fun z ↦ if z = 0 then ((0 : ℂ) : OnePoint ℂ) else g (F z - b) with hfb
  have hgc : Continuous g := continuous_inv_onePoint
  have heq : ∀ z ∈ ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ) := by
    intro z hz
    by_cases hz0 : z = 0
    · simp only [hfb, hf, hz0, ite_true]
    have hne : F z - b ≠ 0 := sub_ne_zero.2 fun he ↦ hb ⟨z, ⟨hz, hz0⟩, he⟩
    simp only [hfb, hf, hg, hz0, hne, ite_false]
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) 1, ζ ≠ 0 := by
    rintro ζ hζ rfl
    simp at hζ
  refine ⟨f, fb, ⟨hadm.differentiableOn, hadm.injOn, ?_, heq, fun k θ hθ ↦ ?_⟩,
    ite_eq_left rfl, hderiv, fun z hz ↦ ite_eq_right hz.2, fun ζ hζ ↦ ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · have h1 : ContinuousAt (fun z ↦ (f z : OnePoint ℂ)) 0 :=
        OnePoint.continuous_coe.continuousAt.comp
          (hadm.differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with y hy using (heq y hy).symm
    have h1 : ContinuousWithinAt F (closedBall 0 1) z :=
      (h.continuousOn z ⟨hz, hz0⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hz0)))
    have h2 : ContinuousWithinAt (fun y ↦ g (F y - b)) (closedBall 0 1) z :=
      hgc.continuousAt.comp_continuousWithinAt (h1.sub continuousWithinAt_const)
    refine h2.congr_of_eventuallyEq ?_ (ite_eq_right hz0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hz0)] with y hy
    exact ite_eq_right hy
  · simp only [hfb, cis_ne_zero, ite_false, h.glue k θ hθ]
  · simp only [hfb, hg, hsph ζ hζ, he, sub_self, ite_false, ite_true]
  · simp only [hfb, hg, hsph ζ hζ, sub_ne_zero.2 he, ite_false]

/-- The image of the circle by a welding map is made of analytic arcs, if one of the cut points is
sent to infinity. -/
theorem IsWelding.hasAnalyticArcs {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (h : IsWelding P f fb) (hj : ∃ j, fb (P.node j) = OnePoint.infty) :
    HasAnalyticArcs P fb := by
  obtain ⟨F, hF, -, hFb⟩ := h.sub_apply_zero.exists_isExteriorWelding (by simp)
  set a := f 0
  obtain ⟨j₀, hj₀⟩ := hj
  have hnode : ∀ j, P.node j ∈ sphere (0 : ℂ) 1 := fun j ↦
    mem_sphere_zero_iff_norm.2 (norm_cis _)
  have hcirc : ∀ θ, cis θ ∈ sphere (0 : ℂ) 1 := fun θ ↦ mem_sphere_zero_iff_norm.2 (norm_cis _)
  have hg := hF.isGluedMap
  have h0 : F (P.node j₀) = 0 := (hFb _ (hnode j₀)).1.1 (by simp [hj₀])
  have hne : ∀ k, ∀ θ ∈ P.arc k, F (cis θ) ≠ 0 := fun k θ hθ he ↦
    hg.node_ne j₀ hθ (h0.trans he.symm)
  -- the values on the arcs
  have hval : ∀ k, ∀ θ ∈ P.arc k, fb (cis θ) = (((F (cis θ))⁻¹ + a : ℂ) : OnePoint ℂ) := by
    intro k θ hθ
    have h1 : (fb (cis θ)).map (· - a) = (((F (cis θ))⁻¹ : ℂ) : OnePoint ℂ) :=
      ((hFb _ (hcirc θ)).2 _).2 ⟨inv_ne_zero (hne k θ hθ), (inv_inv _).symm⟩
    induction hx : fb (cis θ) using OnePoint.rec with
    | infty =>
      rw [hx, OnePoint.map_infty] at h1
      exact absurd h1 (OnePoint.infty_ne_coe _)
    | coe w =>
      rw [hx, OnePoint.map_some, OnePoint.coe_eq_coe] at h1
      rw [← h1, sub_add_cancel]
  have hinj : ∀ j k, ∀ θ ∈ P.arc j, ∀ φ ∈ P.arc k, fb (cis θ) = fb (cis φ) →
      (j = k ∧ θ = φ) ∨ k = P.pair j := by
    intro j k θ hθ φ hφ he
    rw [hval j θ hθ, hval k φ hφ, OnePoint.coe_eq_coe, add_left_inj, inv_inj] at he
    exact (hg.eq_or_eq_refl hθ hφ he).imp_right And.left
  refine ⟨fun k ↦ ⟨fun θ ↦ (F (cis θ))⁻¹ + a, ?_, ?_, fun θ hθ ↦ ⟨?_, hval k θ hθ⟩⟩,
    fun j k hjk hjp ↦ ?_, fun j k θ hθ he ↦ ?_⟩
  · exact fun θ hθ ↦ (((hg.exists_analytic k).1 θ hθ).inv (hne k θ hθ)).add analyticAt_const
  · intro θ hθ φ hφ he
    have := hinj k k θ hθ φ hφ (by rw [hval k θ hθ, hval k φ hφ]; exact congrArg _ he)
    rcases this with ⟨-, h1⟩ | h1
    · exact h1
    · exact absurd h1.symm (P.pair_ne k)
  · have h1 := ((hg.exists_analytic k).1 θ hθ).differentiableAt.hasDerivAt
    have h2 := (h1.fun_inv (hne k θ hθ)).add_const a
    rw [h2.deriv]
    exact div_ne_zero (neg_ne_zero.2 ((hg.exists_analytic k).2 θ hθ))
      (pow_ne_zero 2 (hne k θ hθ))
  · rw [Set.disjoint_left]
    rintro w ⟨θ, hθ, rfl⟩ ⟨φ, hφ, he⟩
    rcases hinj j k θ hθ φ hφ he.symm with ⟨h1, -⟩ | h1
    · exact hjk h1
    · exact hjp (by rw [h1, P.pair_pair])
  · rw [hval k θ hθ] at he
    have h1 : F (P.node j) = F (cis θ) := by
      have := ((hFb _ (hnode j)).2 (F (cis θ))⁻¹).1 (by
        rw [he, OnePoint.map_some, add_sub_cancel_right])
      rw [this.2, inv_inv]
    exact hg.node_ne j hθ h1

/-- The complement of the image of a welding map is its boundary, and the image of the circle. -/
theorem IsWelding.compl_image {n : ℕ} {P : NestedPartition n} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb) :
    (f '' ball 0 1)ᶜ = frontier (f '' ball 0 1) ∧
      frontier (f '' ball 0 1) = {w : ℂ | ∃ ζ ∈ sphere (0 : ℂ) 1, fb ζ = (w : OnePoint ℂ)} := by
  obtain ⟨F, hF, hFf, hFb⟩ := h.sub_apply_zero.exists_isExteriorWelding (by simp)
  set a := f 0
  have hg := hF.isGluedMap
  have hcompl : (f '' ball 0 1)ᶜ = {w : ℂ | ∃ ζ ∈ sphere (0 : ℂ) 1, fb ζ = (w : OnePoint ℂ)} := by
    have hmap : ∀ ζ (w : ℂ), (fb ζ).map (· - a) = ((w - a : ℂ) : OnePoint ℂ) ↔
        fb ζ = (w : OnePoint ℂ) := by
      intro ζ w
      rw [← OnePoint.map_some (fun z : ℂ ↦ z - a)]
      exact (Option.map_injective sub_left_injective).eq_iff
    ext w
    constructor
    · intro hw
      have hva : w - a ≠ 0 := fun he ↦
        hw ⟨0, mem_ball_self one_pos, (sub_eq_zero.1 he).symm⟩
      have hO : (w - a)⁻¹ ∈ omitted F := by
        rintro ⟨z, hz, he⟩
        refine hw ⟨z, hz.1, ?_⟩
        rw [hFf z hz, inv_inj, sub_left_inj] at he
        exact he
      rw [← hg.image_sphere] at hO
      obtain ⟨ζ, hζ, he⟩ := hO
      exact ⟨ζ, hζ, (hmap ζ w).1 (((hFb ζ hζ).2 _).2 ⟨hva, he⟩)⟩
    · rintro ⟨ζ, hζ, he⟩ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := ((hFb ζ hζ).2 _).1 ((hmap ζ _).2 he)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact h1 (sub_self _)
      have h3 : F ζ ∈ omitted F := by
        rw [← hg.image_sphere]
        exact mem_image_of_mem F hζ
      exact h3 ⟨z, ⟨hz, hz0⟩, by rw [h2, hFf z ⟨hz, hz0⟩]⟩
  have hopen : IsOpen (f '' ball 0 1) :=
    isOpen_image_of_injOn_ball h.differentiableOn h.injOn isOpen_ball subset_rfl
  have hint : interior (f '' ball 0 1)ᶜ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    -- an open set of omitted values gives an open set of omitted values of `F`
    set U := interior (f '' ball 0 1)ᶜ
    have hUa : ∀ y ∈ U, y - a ≠ 0 := fun y hy he ↦
      interior_subset hy ⟨0, mem_ball_self one_pos, (sub_eq_zero.1 he).symm⟩
    set V := {v : ℂ | v ≠ 0} ∩ (fun v ↦ v⁻¹ + a) ⁻¹' U
    have hVo : IsOpen V := by
      refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_compl_singleton isOpen_interior
      exact (continuousOn_inv₀.add continuousOn_const)
    have hVO : V ⊆ omitted F := by
      rintro v ⟨-, hvU⟩ ⟨z, hz, he⟩
      refine interior_subset hvU ⟨z, hz.1, ?_⟩
      change f z = v⁻¹ + a
      rw [← he, hFf z hz, inv_inv, sub_add_cancel]
    have hVne : (w - a)⁻¹ ∈ V := by
      refine ⟨inv_ne_zero (hUa w hw), ?_⟩
      rw [mem_preimage, inv_inv, sub_add_cancel]
      exact hw
    have := interior_maximal hVO hVo hVne
    rw [hg.interior_omitted] at this
    exact this
  have h1 : (f '' ball 0 1)ᶜ = frontier (f '' ball 0 1) := by
    rw [← frontier_compl, hopen.isClosed_compl.frontier_eq, hint, sdiff_empty]
  exact ⟨h1, h1 ▸ hcompl⟩


end PolyaTchebotarev
