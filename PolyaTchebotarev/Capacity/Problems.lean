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

Existence of the extremal map of Problem 2 by normal families (`exists_isExtremalMap_aux`),
equivalence of the two problems (`isExtremalMap_iff_aux`), existence of the extremal continuum of
Problem 1 (`exists_isExtremalContinuum`), and the description of extremal continua by exterior
maps of minimal residue.

See `blueprint/M09_Problems.md`.

## Implementation notes

The paper (p. 153) calls Problem 2 an equivalent formulation of Problem 1 with the same letters for
the points of both. The two problems are for different sets of points: Problem 2 for `E` is
Problem 1 for `{0} ∪ E⁻¹`, so `n` points of Problem 2 give `n + 1` points of Problem 1.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The derivatives at the origin of the competitors are bounded. -/
lemma IsAdmissibleMap.norm_deriv_le {E : Set ℂ} {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) {a : ℂ}
    (ha : a ∈ E) : ‖deriv f 0‖ ≤ 4 * ‖a‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : a ∈ ball (f 0) (‖deriv f 0‖ / 4) := by
    rw [hf.map_zero, mem_ball_zero_iff, lt_div_iff₀ four_pos, mul_comm]
    exact hlt
  obtain ⟨z, hz, hza⟩ := ball_subset_image hf.differentiableOn hf.injOn h1
  exact hf.mapsTo hz (hza ▸ ha)

/-- **Compactness.** A sequence of conformal maps with `f 0 = 0`, `|f' 0| ≤ M`, has a subsequence
that converges locally uniformly in the disc, and the derivatives at `0` converge. -/
theorem exists_subseq_tendsto {f : ℕ → ℂ → ℂ} (hf : ∀ k, IsAdmissibleMap ∅ (f k)) {M : ℝ}
    (hM : ∀ k, ‖deriv (f k) 0‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop (ball 0 1) ∧
      Tendsto (fun k ↦ deriv (f (φ k)) 0) atTop (𝓝 (deriv g 0)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hb : TauCeti.IsLocallyBoundedOn f (ball 0 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    obtain ⟨w, hw, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hK hw)
    refine ⟨M * ‖w‖ / (1 - ‖w‖) ^ 2, fun k z hz ↦ ?_⟩
    have h1 := norm_sub_le_growth (hf k).differentiableOn (hf k).injOn (hK hz)
    rw [(hf k).map_zero, sub_zero] at h1
    have h2 : ‖z‖ ≤ ‖w‖ := hmax hz
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM k)
    have h3 : 0 < 1 - ‖w‖ := sub_pos.2 hw1
    refine h1.trans ?_
    exact div_le_div₀ (mul_nonneg hM0 (norm_nonneg _))
      (mul_le_mul (hM k) h2 (norm_nonneg _) hM0) (pow_pos h3 2)
      (pow_le_pow_left₀ h3.le (by linarith) 2)
  obtain ⟨φ, g, hφ, hg, hlim⟩ :=
    TauCeti.montel isOpen_ball (fun k ↦ (hf k).differentiableOn) hb
  refine ⟨φ, g, hφ, hg, ?_, hlim, ?_⟩
  · have h1 := hlim.tendsto_at h0
    simp only [(hf _).map_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact (hlim.deriv (Eventually.of_forall fun k ↦ (hf (φ k)).differentiableOn)
      isOpen_ball).tendsto_at h0

/-- A limit of competitors, for sets of points that converge, is a competitor if its derivative at
the origin is not zero. -/
theorem isAdmissibleMap_of_tendsto {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {E : Set ℂ} {Ek : ℕ → Set ℂ}
    (hf : ∀ k, IsAdmissibleMap (Ek k) (f k)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hlim : TendstoLocallyUniformlyOn f g atTop (ball 0 1)) (hg' : deriv g 0 ≠ 0)
    (hE : ∀ a ∈ E, ∃ ak : ℕ → ℂ, (∀ k, ak k ∈ Ek k) ∧ Tendsto ak atTop (𝓝 a)) :
    IsAdmissibleMap E g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hconn : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have hnc : ∀ v : ℂ, ¬ ∀ z ∈ ball (0 : ℂ) 1, g z = v := by
    intro v hv
    have h1 : g =ᶠ[𝓝 0] fun _ ↦ v := eventually_of_mem (isOpen_ball.mem_nhds h0) hv
    exact hg' (by rw [h1.deriv_eq, deriv_const])
  refine ⟨hg, ?_, fun z hz hzE ↦ ?_, ?_⟩
  · refine (TauCeti.hurwitz_injOn isOpen_ball hconn
      (Eventually.of_forall fun k ↦ (hf k).differentiableOn) hlim
      (Frequently.of_forall fun k ↦ (hf k).injOn)).resolve_right ?_
    rintro ⟨v, hv⟩
    exact hnc v hv
  · obtain ⟨ak, hak, haklim⟩ := hE _ hzE
    have hconv : TendstoLocallyUniformlyOn (fun k w ↦ f k w - ak k) (fun w ↦ g w - g z) atTop
        (ball 0 1) :=
      hlim.sub (haklim.tendstoUniformlyOn_const _).tendstoLocallyUniformlyOn
    have h1 := TauCeti.hurwitz_forall_ne (v := 0) isOpen_ball hconn
      (Eventually.of_forall fun k ↦ (hf k).differentiableOn.sub_const (ak k)) hconv
      (Frequently.of_forall fun k w hw h2 ↦ (hf k).mapsTo hw (sub_eq_zero.1 h2 ▸ hak k))
      (fun h2 ↦ hnc (g z) fun w hw ↦ sub_eq_zero.1 (h2 w hw))
    exact h1 z hz (sub_self _)
  · have h1 := hlim.tendsto_at h0
    simp only [(hf _).map_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **Existence for Problem 2.** For a finite nonempty set of points without the origin there is an
extremal map. -/
theorem exists_isExtremalMap_aux {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    (h0 : (0 : ℂ) ∉ E) : ∃ f, IsExtremalMap E f := by
  obtain ⟨a, ha⟩ := hne
  set S : Set ℝ := {x | ∃ f, IsAdmissibleMap E f ∧ ‖deriv f 0‖ = x}
  have hSbdd : BddAbove S := ⟨4 * ‖a‖, by
    rintro x ⟨f, hf, rfl⟩
    exact hf.norm_deriv_le ha⟩
  obtain ⟨b, hb, hbmin⟩ := hE.exists_minimalFor (fun z : ℂ ↦ ‖z‖) E ⟨a, ha⟩
  have hε : 0 < ‖b‖ := norm_pos_iff.2 fun h ↦ h0 (h ▸ hb)
  have hεS : ‖b‖ ∈ S := by
    have hd : ∀ z : ℂ, deriv (fun z : ℂ ↦ (‖b‖ : ℂ) * z) z = ‖b‖ := by
      intro z
      simp
    refine ⟨fun z ↦ ‖b‖ * z, ⟨?_, ?_, ?_, by simp⟩, by simp [hd]⟩
    · exact (differentiableOn_id.const_mul _)
    · exact fun x _ y _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') h
    · intro z hz hzE
      have h1 : ‖(‖b‖ : ℂ) * z‖ < ‖b‖ := by
        rw [norm_mul, Complex.norm_real, norm_norm]
        exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hz)
      rcases le_total ‖(‖b‖ : ℂ) * z‖ ‖b‖ with h2 | h2
      · exact h1.not_ge (hbmin hzE h2)
      · exact h1.not_ge h2
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup ⟨_, hεS⟩ hSbdd
  choose f hf hfu using huS
  have hf0 : ∀ k, IsAdmissibleMap ∅ (f k) := fun k ↦
    ⟨(hf k).differentiableOn, (hf k).injOn, fun _ _ h ↦ h, (hf k).map_zero⟩
  obtain ⟨φ, g, hφ, hg, -, hlim, hder⟩ := exists_subseq_tendsto hf0 (M := 4 * ‖a‖)
    fun k ↦ (hf k).norm_deriv_le ha
  have hsup : ‖deriv g 0‖ = sSup S := by
    refine tendsto_nhds_unique hder.norm ?_
    simp only [hfu]
    exact hu.comp hφ.tendsto_atTop
  have hg' : deriv g 0 ≠ 0 := by
    rw [← norm_pos_iff, hsup]
    exact hε.trans_le (le_csSup hSbdd hεS)
  refine ⟨g, isAdmissibleMap_of_tendsto (fun k ↦ hf (φ k)) hg hlim hg'
    fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, tendsto_const_nhds⟩, fun h hh ↦ ?_⟩
  rw [hsup]
  exact le_csSup hSbdd ⟨h, hh, rfl⟩

/-- **Equivalence of Problems 1 and 2.** -/
theorem isExtremalMap_iff_aux {E : Set ℂ} (hne : E.Nonempty) {f : ℂ → ℂ}
    (hf : IsAdmissibleMap E f) :
    IsExtremalMap E f ↔
      IsExtremalContinuum (insert 0 (Inv.inv '' E)) (omitted fun z ↦ (f z)⁻¹) := by
  have h0 : (0 : ℂ) ∉ E := hf.zero_notMem
  obtain ⟨hF, hsub⟩ := hf.isExteriorMap_inv
  have hcap := hF.logCapacity_omitted
  rw [norm_inv] at hcap
  have hpos : 0 < ‖deriv f 0‖ := norm_pos_iff.2 fun h ↦
    hF.hasSimplePole.1 (inv_eq_zero.2 h)
  have hnt : (insert 0 (Inv.inv '' E)).Nontrivial := by
    obtain ⟨a, ha⟩ := hne
    refine ⟨0, mem_insert _ _, a⁻¹, mem_insert_of_mem _ (mem_image_of_mem _ ha), ?_⟩
    exact (inv_ne_zero fun h ↦ h0 (h ▸ ha)).symm
  constructor
  · refine fun hext ↦ ⟨hF.isContinuum_omitted, hsub, fun K hK hKE ↦ ?_⟩
    obtain ⟨G, c, hc, hG, hGO⟩ := exists_isExteriorMap hK (hnt.mono hKE)
    have hcapK : logCapacity K = c := by
      rw [← logCapacity_filledHull hK.isCompact hK.isConnected.nonempty, ← hGO,
        hG.logCapacity_omitted, Complex.norm_real, Real.norm_of_nonneg hc.le]
    obtain ⟨hadm, hd⟩ :=
      hG.isAdmissibleMap_inv h0 (hKE.trans (TauCeti.subset_filledHull.trans hGO.symm.subset))
    have h1 := hext.norm_deriv_le _ hadm
    rw [hd, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
    rw [hcap, hcapK]
    exact inv_le_of_inv_le₀ hc h1
  · refine fun hext ↦ ⟨hf, fun g hg ↦ ?_⟩
    obtain ⟨hG, hGsub⟩ := hg.isExteriorMap_inv
    have h1 := hext.logCapacity_le _ hG.isContinuum_omitted hGsub
    rw [hcap, hG.logCapacity_omitted, norm_inv] at h1
    have hgpos : 0 < ‖deriv g 0‖ := norm_pos_iff.2 fun h ↦
      hG.hasSimplePole.1 (inv_eq_zero.2 h)
    exact (inv_le_inv₀ hpos hgpos).1 h1

/-- **Existence for Problem 1.** For a finite nonempty set of points there is an extremal
continuum. -/
theorem exists_isExtremalContinuum {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty) :
    ∃ K, IsExtremalContinuum E K := by
  obtain ⟨a, ha⟩ := hne
  rcases E.subsingleton_or_nontrivial with hs | hnt
  · refine ⟨{a}, ⟨isCompact_singleton, isConnected_singleton⟩, fun x hx ↦ hs hx ha,
      fun K _ _ ↦ ?_⟩
    rw [logCapacity_singleton]
    exact logCapacity_nonneg K
  set E₀ := (fun z ↦ z + -a) '' E
  set E₁ := Inv.inv '' (E₀ \ {0}) with hE₁
  have h00 : (0 : ℂ) ∈ E₀ := ⟨a, ha, add_neg_cancel a⟩
  have hfin : E₁.Finite := ((hE.image _).sdiff).image _
  have hne₁ : E₁.Nonempty := by
    obtain ⟨b, hb, hba⟩ := hnt.exists_ne a
    refine Nonempty.image _ ⟨b + -a, mem_image_of_mem _ hb, ?_⟩
    rw [mem_singleton_iff, ← sub_eq_add_neg, sub_eq_zero]
    exact hba
  have h01 : (0 : ℂ) ∉ E₁ := by
    rintro ⟨z, hz, h⟩
    exact hz.2 (inv_eq_zero.1 h)
  obtain ⟨f, hf⟩ := exists_isExtremalMap_aux hfin hne₁ h01
  have hK₀ := (isExtremalMap_iff_aux hne₁ hf.toIsAdmissibleMap).1 hf
  have hins : insert 0 (Inv.inv '' E₁) = E₀ := by
    rw [hE₁, image_image]
    simp only [inv_inv, image_id']
    rw [insert_sdiff_singleton, insert_eq_of_mem h00]
  rw [hins] at hK₀
  set K₀ := omitted fun z ↦ (f z)⁻¹
  have himg : ∀ (L : Set ℂ), IsContinuum L → ∀ b : ℂ, IsContinuum ((fun z ↦ z + b) '' L) :=
    fun L hL b ↦ ⟨hL.isCompact.image (continuous_add_const b),
      hL.isConnected.image _ (continuous_add_const b).continuousOn⟩
  refine ⟨(fun z ↦ z + a) '' K₀, himg _ hK₀.isContinuum a, fun x hx ↦ ?_, fun K hK hKE ↦ ?_⟩
  · exact ⟨x + -a, hK₀.subset (mem_image_of_mem _ hx), neg_add_cancel_right x a⟩
  · rw [logCapacity_image_add, ← logCapacity_image_add K (-a)]
    exact hK₀.logCapacity_le _ (himg K hK (-a)) (image_mono hKE)

/-- For an extremal continuum with more than one point: it has an exterior map, whose residue is
minimal. -/
theorem IsExtremalContinuum.exists_isExteriorMap {E K : Set ℂ} (hK : IsExtremalContinuum E K)
    (hE : E.Nontrivial) : ∃ (F : ℂ → ℂ) (c : ℝ), 0 < c ∧ IsExteriorMap F c ∧
      omitted F = TauCeti.filledHull K ∧ logCapacity K = c := by
  obtain ⟨F, c, hc, hF, hO⟩ :=
    PolyaTchebotarev.exists_isExteriorMap hK.isContinuum (hE.mono hK.subset)
  refine ⟨F, c, hc, hF, hO, ?_⟩
  rw [← logCapacity_filledHull hK.isContinuum.isCompact hK.isContinuum.isConnected.nonempty, ← hO,
    hF.logCapacity_omitted, Complex.norm_real, Real.norm_of_nonneg hc.le]

/-- An exterior map with minimal residue gives an extremal continuum. -/
theorem IsExteriorMap.isExtremalContinuum {E : Set ℂ} (hE : E.Nontrivial) {F : ℂ → ℂ} {c : ℂ}
    (hF : IsExteriorMap F c) (hsub : E ⊆ omitted F)
    (hmin : ∀ G d, IsExteriorMap G d → E ⊆ omitted G → ‖c‖ ≤ ‖d‖) :
    IsExtremalContinuum E (omitted F) := by
  refine ⟨hF.isContinuum_omitted, hsub, fun K hK hKE ↦ ?_⟩
  obtain ⟨G, d, hd, hG, hO⟩ := exists_isExteriorMap hK (hE.mono hKE)
  have h1 := hmin G d hG (hKE.trans (TauCeti.subset_filledHull.trans hO.symm.subset))
  rw [Complex.norm_real, Real.norm_of_nonneg hd.le] at h1
  rw [hF.logCapacity_omitted, ← logCapacity_filledHull hK.isCompact hK.isConnected.nonempty, ← hO,
    hG.logCapacity_omitted, Complex.norm_real, Real.norm_of_nonneg hd.le]
  exact h1

end PolyaTchebotarev
