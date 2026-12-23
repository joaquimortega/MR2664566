/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Problems
public import PolyaTchebotarev.Extremal.VariationComparison
public import PolyaTchebotarev.Extremal.VariationEstimate

/-!
# The inequality for the first variation

The moved continuum `K_ε`, its exterior map `F_ε` and the comparison of the two harmonic functions
give `Re (ε B) ≤ C ‖ε‖²` (`exists_eventually_re_mul_le`), where `B` is the mean that the first
variation of the capacity is made of. These are steps 2 to 6 of `blueprint/M10_Variation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The moved continuum.** The exterior map of `K_ε` has a residue at least as large as the
residue of the exterior map of `K`, because `K_ε` contains `E`. -/
theorem exists_exteriorMap_moveMap {E K : Set ℂ} (hK : IsContinuum K) (hE : E ⊆ K)
    {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (hmin : ∀ K', IsContinuum K' → E ⊆ K' → ‖c‖ ≤ logCapacity K') {ρ : ℂ → ℂ} {ε : ℂ}
    (hρc : ContinuousOn ρ K) (hρE : ∀ a ∈ E, ρ a = 0) :
    ∃ (Fε : ℂ → ℂ) (cε : ℝ), IsExteriorMap Fε cε ∧
      omitted Fε = TauCeti.filledHull (moveMap ρ ε '' K) ∧ ‖c‖ ≤ ‖(cε : ℂ)‖ := by
  set Kε : Set ℂ := moveMap ρ ε '' K
  have hKεcont : ContinuousOn (moveMap ρ ε) K :=
    continuousOn_id.add (continuousOn_const.mul hρc)
  have hKε : IsContinuum Kε :=
    ⟨hK.isCompact.image_of_continuousOn hKεcont, hK.isConnected.image _ hKεcont⟩
  have hEKε : E ⊆ Kε := fun x hx ↦
    ⟨x, hE hx, by simp [moveMap, hρE x hx]⟩
  have hcap : ‖c‖ ≤ logCapacity Kε := hmin Kε hKε hEKε
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hF.hasSimplePole.1
  have hKεn : Kε.Nontrivial := by
    rw [← Set.not_subsingleton_iff]
    intro hsub
    obtain ⟨p, hp⟩ := hKε.isConnected.nonempty
    rw [hsub.eq_singleton_of_mem hp, logCapacity_singleton] at hcap
    linarith
  obtain ⟨Fε, cε, -, hFε, hFεK⟩ := exists_isExteriorMap hKε hKεn
  refine ⟨Fε, cε, hFε, hFεK, ?_⟩
  rwa [← hFε.logCapacity_omitted, hFεK,
    logCapacity_filledHull hKε.isCompact hKε.isConnected.nonempty]

/-- **The points of a circle come from nearby points.** If `F z` is near `K` then
`F z = F z' + ε ρ (F z')` for some `z'` near `z`. The hypothesis `htay` is the Lipschitz bound of
the inverse of `F` at `F z`. -/
theorem exists_preimage_moveMap {K : Set ℂ} {F ρ : ℂ → ℂ} {δ δ₁ C₁ M : ℝ} {ε z : ℂ}
    (hρd : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hFz : F z ∈ cthickening δ K) (hC₁ : 0 ≤ C₁) (hε1 : ‖ε‖ * M < 1) (hε2 : ‖ε‖ * M < δ)
    (hε3 : ‖ε‖ * M ≤ δ₁)
    (htay : ∀ h : ℂ, ‖h‖ ≤ δ₁ →
      F z + h ∈ (omitted F)ᶜ ∧ ‖extInv F (F z + h) - z‖ ≤ C₁ * ‖h‖) :
    ∃ z' : ℂ, moveMap ρ ε (F z') = F z ∧ ‖z' - z‖ ≤ ‖ε‖ * (C₁ * M) := by
  have hball : closedBall (F z) (‖ε‖ * M) ⊆ cthickening (3 * δ) K :=
    (closedBall_subset_cthickening hFz _).trans
      ((cthickening_cthickening_subset (mul_nonneg (norm_nonneg _) hM) hδ.le K).trans
        (cthickening_mono (by linarith) K))
  obtain ⟨w, hw, hwz⟩ := exists_moveMap_eq (ρ := ρ) (ε := ε) (M := M) (p := F z)
    (fun w hw ↦ hρd w (hball hw)) (fun w hw ↦ hρM w (hball hw))
    (fun w hw ↦ hρ'M w (hball hw)) hM hε1
  have hwn : ‖w - F z‖ ≤ ‖ε‖ * M := mem_closedBall_iff_norm.1 hw
  obtain ⟨hwΩ, hwn'⟩ := htay (w - F z) (hwn.trans hε3)
  rw [add_sub_cancel] at hwΩ hwn'
  refine ⟨extInv F w, ?_, hwn'.trans ?_⟩
  · rw [(extInv_spec hwΩ).2, hwz]
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hwn hC₁

/-- **The moved points.** In the annulus `t₀ + 2 d ≤ ‖z‖ ≤ t₀ + 5 d` and for small `ε`, the point
`ζ = F⁻¹ (V_ε (F z))` is near `z`, the two harmonic functions agree at `ζ` and `z` up to
`O(‖ε‖²)`, and `z` is itself the point `ζ` of a point near `z`. -/
private lemma exists_eventually_moved_points {K : Set ℂ} {F : ℂ → ℂ} {c : ℂ}
    (hF : IsExteriorMap F c) {ρ : ℂ → ℂ} {δ M t₀ d : ℝ}
    (hρc : ContinuousOn ρ (cthickening (3 * δ) K))
    (hρd : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M)
    (hδ : 0 < δ) (hM : 0 ≤ M) (ht₀0 : 0 < t₀) (hd : 0 < d) (hd1 : t₀ + 8 * d = 1)
    (hFδ : ∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → F z ∈ cthickening δ K)
    {P Q Qs : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 (t₀ + 7 * d)))
    (hQs : DifferentiableOn ℂ Qs (ball 0 (t₀ + d)⁻¹))
    (hsplit : ∀ z, t₀ + d < ‖z‖ → ‖z‖ < t₀ + 7 * d → ρ (F z) / (z * deriv F z) = P z + Q z) :
    ∃ C ≥ 0, ∀ b : ℝ, 0 < b → b ≤ d → ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z : ℂ,
      t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      (‖extInv F (moveMap ρ ε (F z)) - z‖ < b ∧
        extInv F (moveMap ρ ε (F z)) ∈ ball (0 : ℂ) 1 \ {0} ∧
        F (extInv F (moveMap ρ ε (F z))) = moveMap ρ ε (F z) ∧
        |(-Real.log ‖extInv F (moveMap ρ ε (F z))‖
              + (ε * P (extInv F (moveMap ρ ε (F z)))).re
              + (conj ε * Qs (extInv F (moveMap ρ ε (F z)))).re)
            - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)| ≤ C * ‖ε‖ ^ 2) ∧
      ∃ z' : ℂ, moveMap ρ ε (F z') = F z ∧ ‖z' - z‖ < b := by
  have hδ3 : cthickening δ K ⊆ cthickening (3 * δ) K := cthickening_mono (by linarith) K
  set A : Set ℂ := {z | t₀ < ‖z‖ ∧ ‖z‖ < 1}
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hAD : A ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 hz.2, norm_pos_iff.1 (ht₀0.trans hz.1)⟩
  have hFan : AnalyticOnNhd ℂ F (ball 0 1 \ {0}) := hF.differentiableOn.analyticOnNhd hDo
  have hΦc : ContinuousOn (fun z ↦ ρ (F z) / (z * deriv F z)) A := by
    refine ContinuousOn.div (hρc.comp (hFan.continuousOn.mono hAD)
      fun z hz ↦ hδ3 (hFδ z hz.1 hz.2))
      (continuousOn_id.mul (hFan.deriv.continuousOn.mono hAD)) fun z hz ↦ ?_
    exact mul_ne_zero (hAD hz).2 (hF.deriv_ne_zero (hAD hz))
  have hBA : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d → z ∈ A :=
    fun z h1 h2 ↦ ⟨by linarith, by linarith⟩
  have hFB : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d → F z ∈ cthickening δ K :=
    fun z h1 h2 ↦ hFδ z (hBA z h1 h2).1 (hBA z h1 h2).2
  obtain ⟨δ₁, hδ₁, C₁, hC₁, C, hC, htay, hest⟩ :=
    exists_variation_estimate (F := F) (P := P) (Q := Q) (Qs := Qs) (ρ := ρ) (c := c) hF
      (r' := t₀ + d) (t₁ := t₀ + 2 * d) (t₂ := t₀ + 5 * d) (t₃ := t₀ + 6 * d) (r := t₀ + 7 * d)
      (M := M) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (hΦc.mono fun z hz ↦ hBA z hz.1 hz.2)
      (fun z h1 h2 ↦ hρM _ (hδ3 (hFB z h1 h2))) hM hP hQs hsplit
  refine ⟨C, hC, fun b hb hbd ↦ ?_⟩
  filter_upwards [hest, eventually_norm_mul_lt M one_pos, eventually_norm_mul_lt M hδ,
    eventually_norm_mul_lt M hδ₁, eventually_norm_mul_lt (C₁ * M) hb]
    with ε hestε hε1 hε2 hε3 hε4 z h1 h2
  have hh : ‖ε * ρ (F z)‖ ≤ ‖ε‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hρM _ (hδ3 (hFB z h1 h2))) (norm_nonneg _)
  obtain ⟨hm, hn⟩ := htay z h1 h2 _ (hh.trans hε3.le)
  obtain ⟨hmem, hFζ⟩ := extInv_spec hm
  have hζz : ‖extInv F (moveMap ρ ε (F z)) - z‖ < b := by
    refine (hn.trans ?_).trans_lt hε4
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh hC₁
  refine ⟨⟨hζz, hmem, hFζ, hestε z h1 h2 (by linarith)⟩, ?_⟩
  obtain ⟨z', hFz', hz'z⟩ := exists_preimage_moveMap (ε := ε) hρd hρM hρ'M hδ hM
    (hFB z h1 h2) hC₁ hε1 hε2 hε3.le (htay z h1 h2)
  exact ⟨z', hFz', hz'z.trans_lt hε4⟩

/-- **The functions of the moved continuum.** With `F_ε` the exterior map of `K_ε = V_ε (K)`, the
function `G = F_ε⁻¹ ∘ F / z` is holomorphic without zeros in `‖z‖ < R` with `‖G 0‖ ≥ 1`, and
`χ = F_ε⁻¹ ∘ V_ε ∘ F` is holomorphic near the circle, with `χ z = ζ G ζ` if `F ζ = V_ε (F z)`. -/
private lemma exists_moved_functions {E K : Set ℂ} (hK : IsContinuum K) (hE : E ⊆ K)
    {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c) (hKF : K ⊆ omitted F)
    (hmin : ∀ K', IsContinuum K' → E ⊆ K' → ‖c‖ ≤ logCapacity K') {ρ : ℂ → ℂ} {ε : ℂ}
    {δ M t₀ R : ℝ}
    (hρd : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M) (hρE : ∀ a ∈ E, ρ a = 0)
    (hδ : 0 < δ) (ht₀0 : 0 < t₀) (hR : 0 < R) (hR1 : R ≤ 1)
    (hFδ : ∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → F z ∈ cthickening δ K)
    (hε1 : ‖ε‖ * M < 1) (hε2 : 2 * (‖ε‖ * M) < δ)
    (havoid : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R → F z ∉ TauCeti.filledHull (moveMap ρ ε '' K))
    (hout : ∃ z₁ : ℂ, t₀ < ‖z₁‖ ∧ ‖z₁‖ < 1 ∧
      moveMap ρ ε (F z₁) ∉ TauCeti.filledHull (moveMap ρ ε '' K)) :
    ∃ G χ : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, G z ≠ 0) ∧
      0 ≤ Real.log ‖G 0‖ ∧ DifferentiableOn ℂ χ {z | t₀ < ‖z‖ ∧ ‖z‖ < 1} ∧
      (∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → χ z ∈ ball (0 : ℂ) 1 \ {0}) ∧
      ∀ z ζ : ℂ, ζ ∈ ball (0 : ℂ) R \ {0} → F ζ = moveMap ρ ε (F z) → χ z = ζ * G ζ := by
  have hKδ : K ⊆ cthickening (3 * δ) K := self_subset_cthickening K
  have hδ3 : cthickening δ K ⊆ cthickening (3 * δ) K := cthickening_mono (by linarith) K
  have hρc : ContinuousOn ρ (cthickening (3 * δ) K) := fun w hw ↦
    (hρd w hw).continuousAt.continuousWithinAt
  set A : Set ℂ := {z | t₀ < ‖z‖ ∧ ‖z‖ < 1}
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hAD : A ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 hz.2, norm_pos_iff.1 (ht₀0.trans hz.1)⟩
  have hFan : AnalyticOnNhd ℂ F (ball 0 1 \ {0}) := hF.differentiableOn.analyticOnNhd hDo
  obtain ⟨Fε, cε, hFε, hFεK, hccε⟩ := exists_exteriorMap_moveMap (ε := ε) hK hE hF hmin
    (hρc.mono hKδ) hρE
  have hΩ : ∀ w, w ∉ TauCeti.filledHull (moveMap ρ ε '' K) → w ∈ (omitted Fε)ᶜ := fun w hw ↦ by
    rwa [mem_compl_iff, hFεK]
  obtain ⟨G, hGd, hG0, hGc, hGz⟩ := exists_quotient hF hFε hR hR1 fun z hz ↦
    hΩ _ (havoid z (norm_pos_iff.2 hz.2) (mem_ball_zero_iff.1 hz.1))
  have hinj := injOn_moveMap (ρ := ρ) (ε := ε) hδ hρd hρM hρ'M hε1 hε2
  have hmoved : ∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → moveMap ρ ε (F z) ∈ (omitted Fε)ᶜ :=
    fun z h1 h2 ↦ hΩ _ (notMem_filledHull_moveMap hF hKF (hρc.mono hδ3) hinj
      ht₀0.le hFδ hout h1 h2)
  refine ⟨G, fun z ↦ extInv Fε (moveMap ρ ε (F z)), hGd, hG0, ?_, ?_,
    fun z h1 h2 ↦ (extInv_spec (hmoved z h1 h2)).1, fun z ζ hζ hFζ ↦ ?_⟩
  · refine Real.log_nonneg ?_
    rw [hGc, norm_div]
    exact (one_le_div (norm_pos_iff.2 hF.hasSimplePole.1)).2 hccε
  · refine (differentiableOn_extInv hFε).comp ?_ fun z hz ↦ hmoved z hz.1 hz.2
    intro z hz
    have h1 := (hFan z (hAD hz)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun z ↦ ρ (F z)) z :=
      DifferentiableAt.comp z (hρd _ (hδ3 (hFδ z hz.1 hz.2))) h1
    exact (h1.add (h2.const_mul ε)).differentiableWithinAt
  · change extInv Fε (moveMap ρ ε (F z)) = ζ * G ζ
    rw [hGz _ hζ, hFζ]

/-- **The inner circle.** For `‖z‖ = t₀ + 3 d` the second harmonic function at `z` is smaller by
`‖ε‖²` than the first one at `ζ z`. -/
private lemma exists_inner_point {F ρ P Q Qs G χ ζ : ℂ → ℂ} {ε : ℂ} {t₀ d C a l b : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (haL : a * (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) = 4 * (C + 1))
    (hl : l = (Real.log (t₀ + 3 * d) + Real.log (t₀ + 4 * d)) / 2)
    (hpts : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      ‖ζ z - z‖ < b ∧ ζ z ∈ ball (0 : ℂ) 1 \ {0} ∧ F (ζ z) = moveMap ρ ε (F z) ∧
        |(-Real.log ‖ζ z‖ + (ε * P (ζ z)).re + (conj ε * Qs (ζ z)).re)
            - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)| ≤ C * ‖ε‖ ^ 2)
    (hbd : b ≤ d / 2)
    (hζt₃ : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      ζ z ∈ ball (0 : ℂ) (t₀ + 6 * d) \ {0})
    (hχζ : ∀ z w : ℂ, w ∈ ball (0 : ℂ) (t₀ + 6 * d) \ {0} → F w = moveMap ρ ε (F z) →
      χ z = w * G w) :
    ∀ z : ℂ, ‖z‖ = t₀ + 3 * d → ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < t₀ + 4 * d ∧
      (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re
          + a * ‖ε‖ ^ 2 * (Real.log ‖z‖ - l))
        ≤ (-Real.log ‖w‖ + (ε * P w).re + (conj ε * Qs w).re) - ‖ε‖ ^ 2 ∧
      Real.log ‖w * G w‖ = Real.log ‖χ z‖ := by
  intro z hz
  have h1 : t₀ + 2 * d ≤ ‖z‖ := by linarith
  have h2 : ‖z‖ ≤ t₀ + 5 * d := by linarith
  obtain ⟨hζz, hmem, hFζ, hest⟩ := hpts z h1 h2
  refine ⟨ζ z, hmem.2, ?_, ?_, by rw [hχζ z _ (hζt₃ z h1 h2) hFζ]⟩
  · have := norm_le_norm_add_norm_sub' (ζ z) z
    linarith [hζz.trans_le hbd]
  · have h3 := (abs_le.1 hest).1
    have h4 : a * ‖ε‖ ^ 2 * (Real.log ‖z‖ - l) = -(2 * (C + 1) * ‖ε‖ ^ 2) := by
      rw [hz, show Real.log (t₀ + 3 * d) - l
        = -((Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 2) by rw [hl]; ring]
      linear_combination (-‖ε‖ ^ 2 / 2) * haL
    have h5 : 0 ≤ C * ‖ε‖ ^ 2 := by positivity
    have he : 0 ≤ ‖ε‖ ^ 2 := sq_nonneg _
    change (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)
        + a * ‖ε‖ ^ 2 * (Real.log ‖z‖ - l)
      ≤ (-Real.log ‖ζ z‖ + (ε * P (ζ z)).re + (conj ε * Qs (ζ z)).re) - ‖ε‖ ^ 2
    change -(C * ‖ε‖ ^ 2) ≤ (-Real.log ‖ζ z‖ + (ε * P (ζ z)).re + (conj ε * Qs (ζ z)).re)
        - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re) at h3
    linarith only [h3, h4, h5, he]

/-- **The outer circle.** A point `z` with `‖z‖ = t₀ + 4 d` is `ζ z'` for a point `z'` where the
second harmonic function is larger by `‖ε‖²` than the first one at `z`. -/
private lemma exists_outer_point {F ρ P Q Qs G χ ζ : ℂ → ℂ} {c ε : ℂ} {t₀ d C a l b : ℝ}
    (hF : IsExteriorMap F c) (ht₀0 : 0 < t₀) (hd : 0 < d) (hd1 : t₀ + 8 * d = 1) (ha : 0 ≤ a)
    (haL : a * (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) = 4 * (C + 1))
    (hl : l = (Real.log (t₀ + 3 * d) + Real.log (t₀ + 4 * d)) / 2)
    (hζ : ∀ z, ζ z = extInv F (moveMap ρ ε (F z)))
    (hpts : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      (‖ζ z - z‖ < b ∧ ζ z ∈ ball (0 : ℂ) 1 \ {0} ∧ F (ζ z) = moveMap ρ ε (F z) ∧
        |(-Real.log ‖ζ z‖ + (ε * P (ζ z)).re + (conj ε * Qs (ζ z)).re)
            - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)| ≤ C * ‖ε‖ ^ 2) ∧
      ∃ z' : ℂ, moveMap ρ ε (F z') = F z ∧ ‖z' - z‖ < b)
    (hbd : b ≤ d / 2)
    (hbκ : b ≤ t₀ + 4 * d - Real.exp (Real.log (t₀ + 4 * d)
      - (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 4))
    (hζt₃ : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      ζ z ∈ ball (0 : ℂ) (t₀ + 6 * d) \ {0})
    (hχζ : ∀ z w : ℂ, w ∈ ball (0 : ℂ) (t₀ + 6 * d) \ {0} → F w = moveMap ρ ε (F z) →
      χ z = w * G w) :
    ∀ z : ℂ, ‖z‖ = t₀ + 4 * d → ∃ z' : ℂ, t₀ + 3 * d ≤ ‖z'‖ ∧ ‖z'‖ < 1 ∧
      (-Real.log ‖z‖ + (ε * P z).re + (conj ε * Qs z).re) + ‖ε‖ ^ 2
        ≤ (-Real.log ‖z'‖ - (ε * Q z').re + (conj ε * Qs z').re
          + a * ‖ε‖ ^ 2 * (Real.log ‖z'‖ - l)) ∧
      Real.log ‖z * G z‖ = Real.log ‖χ z'‖ := by
  intro z hz
  have h1 : t₀ + 2 * d ≤ ‖z‖ := by linarith
  have h2 : ‖z‖ ≤ t₀ + 5 * d := by linarith
  obtain ⟨-, z', hFz', hz'z⟩ := hpts z h1 h2
  have h6 := norm_le_norm_add_norm_sub' z' z
  have h7 := norm_le_norm_add_norm_sub' z z'
  rw [norm_sub_rev] at h7
  have h1' : t₀ + 2 * d ≤ ‖z'‖ := by linarith [hz'z.trans_le hbd]
  have h2' : ‖z'‖ ≤ t₀ + 5 * d := by linarith [hz'z.trans_le hbd]
  have hζz' : ζ z' = z := by
    rw [hζ, hFz']
    exact extInv_apply hF ⟨mem_ball_zero_iff.2 (by linarith),
      norm_pos_iff.1 (by linarith)⟩
  have hr₀z' : t₀ + 3 * d ≤ ‖z'‖ := by linarith [hz'z.trans_le hbd]
  obtain ⟨⟨-, -, hFζ, hest⟩, -⟩ := hpts z' h1' h2'
  change F (ζ z') = _ at hFζ
  refine ⟨z', hr₀z', by linarith, ?_,
    by rw [hχζ z' _ (hζt₃ z' h1' h2') hFζ, hζz']⟩
  have h3 := (abs_le.1 hest).2
  change (-Real.log ‖ζ z'‖ + (ε * P (ζ z')).re + (conj ε * Qs (ζ z')).re) - _ ≤ _ at h3
  rw [hζz'] at h3
  have hlog : Real.log (t₀ + 4 * d) - (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 4
      ≤ Real.log ‖z'‖ := by
    have h8 : Real.exp (Real.log (t₀ + 4 * d)
        - (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 4) ≤ ‖z'‖ := by
      linarith [hz'z.trans_le hbκ]
    have h9 := Real.log_le_log (Real.exp_pos _) h8
    rwa [Real.log_exp] at h9
  have h4 : (C + 1) * ‖ε‖ ^ 2 ≤ a * ‖ε‖ ^ 2 * (Real.log ‖z'‖ - l) := by
    have h10 : (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 4 ≤ Real.log ‖z'‖ - l := by
      have : Real.log (t₀ + 4 * d) - l
          = (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 2 := by rw [hl]; ring
      linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h10 (by positivity))
    linear_combination (-‖ε‖ ^ 2 / 4) * haL
  linarith

/-- **The comparison for one `ε`.** If the points `F⁻¹ (V_ε (F z))` of the annulus
`t₀ + 2 d ≤ ‖z‖ ≤ t₀ + 5 d` are close enough to `z` and the two harmonic functions agree there up
to `C ‖ε‖²`, then the maximum principle gives `Re (ε P 0) ≤ a (-l) ‖ε‖²`, with
`a = 4 (C + 1) / (log r₁ - log r₀)`, `l = (log r₀ + log r₁) / 2`, `r₀ = t₀ + 3 d` and
`r₁ = t₀ + 4 d`. -/
private lemma re_mul_le_of_moved_points {E K : Set ℂ} (hK : IsContinuum K) (hE : E ⊆ K)
    {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c) (hKF : K ⊆ omitted F)
    (hmin : ∀ K', IsContinuum K' → E ⊆ K' → ‖c‖ ≤ logCapacity K') {ρ : ℂ → ℂ} {ε : ℂ}
    {δ M t₀ d C b : ℝ}
    (hρd : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M) (hρE : ∀ a ∈ E, ρ a = 0)
    (hδ : 0 < δ) (ht₀0 : 0 < t₀) (hd : 0 < d) (hd1 : t₀ + 8 * d = 1) (hC : 0 ≤ C)
    (hFδ : ∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → F z ∈ cthickening δ K)
    {P Q Qs : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 (t₀ + 7 * d)))
    (hQ : DifferentiableOn ℂ Q {z | t₀ + d < ‖z‖})
    (hQs : DifferentiableOn ℂ Qs (ball 0 (t₀ + d)⁻¹)) (hQs0 : Qs 0 = 0)
    (hconj : ∀ z, ‖z‖ = 1 → Qs z = conj (Q z)) (hε : ε ≠ 0)
    (hε1 : ‖ε‖ * M < 1) (hε2 : 2 * (‖ε‖ * M) < δ)
    (havoid : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < t₀ + 6 * d →
      F z ∉ TauCeti.filledHull (moveMap ρ ε '' K))
    (hbd : b ≤ d / 2)
    (hbκ : b ≤ t₀ + 4 * d - Real.exp (Real.log (t₀ + 4 * d)
      - (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d)) / 4))
    (hptsε : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      (‖extInv F (moveMap ρ ε (F z)) - z‖ < b ∧
        extInv F (moveMap ρ ε (F z)) ∈ ball (0 : ℂ) 1 \ {0} ∧
        F (extInv F (moveMap ρ ε (F z))) = moveMap ρ ε (F z) ∧
        |(-Real.log ‖extInv F (moveMap ρ ε (F z))‖
              + (ε * P (extInv F (moveMap ρ ε (F z)))).re
              + (conj ε * Qs (extInv F (moveMap ρ ε (F z)))).re)
            - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)| ≤ C * ‖ε‖ ^ 2) ∧
      ∃ z' : ℂ, moveMap ρ ε (F z') = F z ∧ ‖z' - z‖ < b) :
    (ε * P 0).re ≤ 4 * (C + 1) / (Real.log (t₀ + 4 * d) - Real.log (t₀ + 3 * d))
      * (-((Real.log (t₀ + 3 * d) + Real.log (t₀ + 4 * d)) / 2)) * ‖ε‖ ^ 2 := by
  -- the slope
  set r₀ : ℝ := t₀ + 3 * d
  set r₁ : ℝ := t₀ + 4 * d
  have hr₀ : 0 < r₀ := by linarith
  set L : ℝ := Real.log r₁ - Real.log r₀
  set l : ℝ := (Real.log r₀ + Real.log r₁) / 2 with hldef
  have hL : 0 < L := sub_pos.2 (Real.log_lt_log hr₀ (by linarith))
  set a : ℝ := 4 * (C + 1) / L
  have haL : a * L = 4 * (C + 1) := div_mul_cancel₀ _ hL.ne'
  set ζ : ℂ → ℂ := fun z ↦ extInv F (moveMap ρ ε (F z))
  have hζt₃ : ∀ z : ℂ, t₀ + 2 * d ≤ ‖z‖ → ‖z‖ ≤ t₀ + 5 * d →
      ζ z ∈ ball (0 : ℂ) (t₀ + 6 * d) \ {0} := by
    intro z h1 h2
    obtain ⟨⟨hζz, hmem, -⟩, -⟩ := hptsε z h1 h2
    refine ⟨mem_ball_zero_iff.2 ?_, hmem.2⟩
    have := norm_le_norm_add_norm_sub' (ζ z) z
    linarith [hζz.trans_le hbd]
  have hz₁ : ‖(r₀ : ℂ)‖ = r₀ := by rw [norm_real, Real.norm_of_nonneg hr₀.le]
  have hout : ∃ z₁ : ℂ, t₀ < ‖z₁‖ ∧ ‖z₁‖ < 1 ∧
      moveMap ρ ε (F z₁) ∉ TauCeti.filledHull (moveMap ρ ε '' K) := by
    have h3 : t₀ + 2 * d ≤ ‖(r₀ : ℂ)‖ := by rw [hz₁]; linarith
    have h4 : ‖(r₀ : ℂ)‖ ≤ t₀ + 5 * d := by rw [hz₁]; linarith
    refine ⟨(r₀ : ℂ), by linarith, by linarith, ?_⟩
    rw [← (hptsε _ h3 h4).1.2.2.1]
    have h5 := hζt₃ _ h3 h4
    exact havoid _ (norm_pos_iff.2 h5.2) (mem_ball_zero_iff.1 h5.1)
  obtain ⟨G, χ, hGd, hG0, hG, hχd, hχD, hχζ⟩ := exists_moved_functions hK hE hF hKF hmin hρd
    hρM hρ'M hρE hδ ht₀0 (R := t₀ + 6 * d) (by linarith) (by linarith) hFδ hε1 hε2 havoid hout
  -- the comparison
  have hcomp := variation_comparison (P := P) (Q := Q) (Qs := Qs) (G := G) (χ := χ) (ε := ε)
    (r' := t₀ + d) (t₁ := t₀) (r₀ := r₀) (r₁ := r₁) (R₁ := t₀ + 7 * d) (R₂ := (t₀ + d)⁻¹)
    (R₃ := t₀ + 6 * d) (a := a) (l := l) hr₀ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) ((one_lt_inv₀ (by linarith)).2 (by linarith)) (by linarith) hε
    hP hQ hQs hQs0 hconj hGd hG0 hχd (fun z h1 h2 ↦ (hχD z h1 h2).2)
    (fun z h1 h2 ↦ mem_ball_zero_iff.1 (hχD z h1 h2).1)
    (s₁ := fun z ↦ -Real.log ‖z‖ + (ε * P z).re + (conj ε * Qs z).re)
    (s₂ := fun z ↦ -Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re
      + a * ‖ε‖ ^ 2 * (Real.log ‖z‖ - l))
    (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ ?_
  · have : a * ‖ε‖ ^ 2 * (-l) = a * (-l) * ‖ε‖ ^ 2 := by ring
    linarith
  · exact exists_inner_point hd hC haL hldef (fun z h1 h2 ↦ ((hptsε z h1 h2).1))
      hbd hζt₃ hχζ
  · exact exists_outer_point hF ht₀0 hd hd1 (div_nonneg (by positivity) hL.le) haL hldef
      (fun _ ↦ rfl) hptsε hbd hbκ hζt₃ hχζ

/-- **The inequality for the first variation.** With the splitting `ρ (F z) / (z F' z) = P + Q` of
the annulus `t₀ + d < ‖z‖ < t₀ + 7 d`, one has `Re (ε P 0) ≤ C ‖ε‖²` for small `ε ≠ 0`. -/
theorem exists_eventually_re_mul_le {E K : Set ℂ} (hK : IsContinuum K) (hE : E ⊆ K)
    {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c) (hFK : omitted F = TauCeti.filledHull K)
    (hmin : ∀ K', IsContinuum K' → E ⊆ K' → ‖c‖ ≤ logCapacity K') {ρ : ℂ → ℂ} {δ M t₀ d : ℝ}
    (hρc : ContinuousOn ρ (cthickening (3 * δ) K))
    (hρd : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w)
    (hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M)
    (hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M) (hρE : ∀ a ∈ E, ρ a = 0)
    (hδ : 0 < δ) (hM : 0 ≤ M) (ht₀0 : 0 < t₀) (hd : 0 < d) (hd1 : t₀ + 8 * d = 1)
    (hFδ : ∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → F z ∈ cthickening δ K)
    {P Q Qs : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 (t₀ + 7 * d)))
    (hQ : DifferentiableOn ℂ Q {z | t₀ + d < ‖z‖})
    (hQs : DifferentiableOn ℂ Qs (ball 0 (t₀ + d)⁻¹)) (hQs0 : Qs 0 = 0)
    (hsplit : ∀ z, t₀ + d < ‖z‖ → ‖z‖ < t₀ + 7 * d → ρ (F z) / (z * deriv F z) = P z + Q z)
    (hconj : ∀ z, ‖z‖ = 1 → Qs z = conj (Q z)) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (ε * P 0).re ≤ C * ‖ε‖ ^ 2 := by
  have hKF : K ⊆ omitted F := hFK ▸ TauCeti.subset_filledHull
  obtain ⟨C, hC, hpts⟩ := exists_eventually_moved_points hF hρc hρd hρM hρ'M hδ hM ht₀0 hd hd1
    hFδ hP hQs hsplit
  -- the slope
  set r₀ : ℝ := t₀ + 3 * d
  set r₁ : ℝ := t₀ + 4 * d
  have hr₀ : 0 < r₀ := by linarith
  have hr₁ : 0 < r₁ := by linarith
  set L : ℝ := Real.log r₁ - Real.log r₀
  have hL : 0 < L := sub_pos.2 (Real.log_lt_log hr₀ (by linarith))
  set κ : ℝ := r₁ - Real.exp (Real.log r₁ - L / 4)
  have hκ : 0 < κ := by
    have : Real.exp (Real.log r₁ - L / 4) < Real.exp (Real.log r₁) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_log hr₁] at this
    linarith
  -- the main inequality
  refine ⟨4 * (C + 1) / L * (-((Real.log r₀ + Real.log r₁) / 2)), ?_⟩
  have havoid := eventually_notMem_filledHull_moveMap (ρ := ρ) (M := M) hF hK.isCompact hKF
    (fun w hw ↦ hρM w (self_subset_cthickening K hw)) (s := t₀ + 6 * d) (by linarith)
    (by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hpts (min (d / 2) κ)
    (lt_min (by positivity) hκ) ((min_le_left _ _).trans (by linarith))).and (havoid.and
    ((eventually_norm_mul_lt M one_pos).and (eventually_norm_mul_lt (2 * M) hδ))))]
    with ε (hε : ε ≠ 0) ⟨hptsε, havoidε, hε1, hε2⟩
  have hε2' : 2 * (‖ε‖ * M) < δ := by linarith
  exact re_mul_le_of_moved_points hK hE hF hKF hmin hρd hρM hρ'M hρE hδ ht₀0 hd hd1 hC hFδ hP
    hQ hQs hQs0 hconj hε hε1 hε2' havoidε (min_le_left _ _) (min_le_right _ _) hptsε

end PolyaTchebotarev
