/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Koebe
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# The theorem of Makai and Hayman

Koebe's theorem in terms of the inradius, Hardy's inequality in the disc, and Theorem 5.1 with the
constant `1 / 16`.

See `blueprint/M22_Makai.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- Every simply connected domain which is not the plane is the image of a conformal map, and the
origin can be sent to any point. -/
theorem exists_conformal {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) (hne : D ≠ univ)
    {z : ℂ} (hz : z ∈ D) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ BijOn F (ball 0 1) D ∧ F 0 = z := by
  obtain ⟨f, hbij, -, hinvd, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hD hs hne
  set g := Function.invFunOn f D
  have hg : BijOn g (ball 0 1) D := hbij.symm ⟨hright, hleft⟩
  set a := f z
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 (hbij.mapsTo hz)
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  set m : ℂ → ℂ := fun ζ ↦ (ζ - -a) / (1 - (starRingEnd ℂ) (-a) * ζ) with hm
  set k : ℂ → ℂ := fun ζ ↦ (ζ - a) / (1 - (starRingEnd ℂ) a * ζ) with hk
  have hmmaps : MapsTo m (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha'
  have hkmaps : MapsTo k (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hden (b w : ℂ) (hb : ‖b‖ < 1) (hw : ‖w‖ < 1) : 1 - (starRingEnd ℂ) b * w ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le hb
  have hinv : InvOn k m (ball 0 1) (ball 0 1) := by
    constructor
    · intro w hw
      have h := TauCeti.unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
        (hden (-a) w ha' (mem_ball_zero_iff.1 hw)) (hden (-a) (-a) ha' ha')
      simpa [hm, hk, map_neg, sub_eq_add_neg] using h
    · intro w hw
      have h := TauCeti.unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
        (hden a w ha (mem_ball_zero_iff.1 hw)) (hden a a ha ha)
      simpa [hm, hk, map_neg, sub_eq_add_neg] using h
  have hmbij : BijOn m (ball 0 1) (ball 0 1) := hinv.bijOn hmmaps hkmaps
  refine ⟨g ∘ m, hinvd.comp
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha') hmmaps,
    hg.comp hmbij, ?_⟩
  have : m 0 = a := by simp [hm]
  rw [Function.comp_apply, this]
  exact hleft hz

/-- The image of a conformal map contains discs of radius `(1 - |z|²) |F' z| / 4`. -/
theorem ofReal_le_inradius {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv F z‖ / 4) ≤ inradius D := by
  have hsub : ball (F z) ((1 - ‖z‖ ^ 2) * ‖deriv F z‖ / 4) ⊆ D := by
    rw [← hbij.image_eq]
    exact ball_subset_image_of_mem hF hbij.injOn hz
  set r := ((1 - ‖z‖ ^ 2) * ‖deriv F z‖ / 4).toNNReal with hr
  have hr' : ball (F z) (r : ℝ) ⊆ D := by
    refine (ball_subset_ball' ?_).trans hsub
    have h0 : 0 ≤ (1 - ‖z‖ ^ 2) * ‖deriv F z‖ / 4 := by
      have : ‖z‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le
      have := sub_nonneg.2 this
      positivity
    rw [dist_self, add_zero, hr, Real.coe_toNNReal _ h0]
  exact le_iSup_of_le (F z) (le_iSup₂_of_le r hr' le_rfl)

/-- Composition with a multiplication of `ℂ` multiplies the operator norm of a linear form. -/
private lemma norm_comp_mul (L : ℂ →L[ℝ] ℝ) (c : ℂ) :
    ‖L.comp (ContinuousLinearMap.mul ℝ ℂ c)‖ = ‖c‖ * ‖L‖ := by
  have hle (M : ℂ →L[ℝ] ℝ) (d : ℂ) : ‖M.comp (ContinuousLinearMap.mul ℝ ℂ d)‖ ≤ ‖d‖ * ‖M‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine (M.le_opNorm _).trans_eq ?_
    change ‖M‖ * ‖d * w‖ = _
    rw [norm_mul]
    ring
  refine le_antisymm (hle L c) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h : (L.comp (ContinuousLinearMap.mul ℝ ℂ c)).comp (ContinuousLinearMap.mul ℝ ℂ c⁻¹) = L := by
    ext w; simp [hc]
  have := hle (L.comp (ContinuousLinearMap.mul ℝ ℂ c)) c⁻¹
  rw [h, norm_inv] at this
  calc ‖c‖ * ‖L‖ ≤ ‖c‖ * (‖c‖⁻¹ * ‖L.comp (ContinuousLinearMap.mul ℝ ℂ c)‖) := by gcongr
    _ = _ := by rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hc)]

/-- Near a point of the disc, the transplanted function is `u ∘ F`. -/
private lemma indicator_comp_eventuallyEq (u : ℂ → ℝ) (F : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (ball (0 : ℂ) 1).indicator (u ∘ F) =ᶠ[𝓝 z] u ∘ F := by
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw _

/-- The gradient of the transplanted function in the disc. -/
private lemma enorm_fderiv_indicator_comp {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ ((ball (0 : ℂ) 1).indicator (u ∘ F)) z‖ₑ = ‖deriv F z‖ₑ * ‖fderiv ℝ u (F z)‖ₑ := by
  have hFz : HasFDerivAt F (ContinuousLinearMap.mul ℝ ℂ (deriv F z)) z := by
    have h := ((hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt)
    replace h := h.restrictScalars ℝ
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [mul_comm]
  have h := ((hu.differentiable one_ne_zero (F z)).hasFDerivAt.comp z hFz)
  rw [(indicator_comp_eventuallyEq u F hz).fderiv_eq, h.fderiv, ← ofReal_norm, norm_comp_mul,
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- **Conformal invariance of the energy.** -/
theorem lintegral_fderiv_comp_sq {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ D) :
    ∫⁻ z, ‖fderiv ℝ ((ball (0 : ℂ) 1).indicator (u ∘ F)) z‖ₑ ^ 2 = ∫⁻ w, ‖fderiv ℝ u w‖ₑ ^ 2 := by
  set v := (ball (0 : ℂ) 1).indicator (u ∘ F) with hv
  -- the circle is a null set, and `v` vanishes outside the closed disc
  have h1 : ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 = ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr_ae ?_
    have hnull : volume (sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere _ _ _
    filter_upwards [compl_mem_ae_iff.2 hnull] with z hz
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hzb]
    have hzc : z ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff]
      rw [mem_compl_iff, mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff, not_lt] at hzb
      exact not_le.2 (lt_of_le_of_ne hzb (Ne.symm hz))
    have h0 : v =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzc] with w hw
      exact indicator_of_notMem (fun h ↦ hw (ball_subset_closedBall h)) _
    rw [indicator_of_notMem hzb, h0.fderiv_eq]
    simp [← ofReal_norm]
  have h2 : ∫⁻ w, ‖fderiv ℝ u w‖ₑ ^ 2 = ∫⁻ w in F '' ball 0 1, ‖fderiv ℝ u w‖ₑ ^ 2 := by
    refine (setLIntegral_eq_of_support_subset fun w hw ↦ ?_).symm
    rw [hbij.image_eq]
    refine hs (support_fderiv_subset ℝ fun h ↦ hw ?_)
    simp [h, ← ofReal_norm]
  rw [h1, h2, TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun z hz ↦ hF.differentiableAt (isOpen_ball.mem_nhds hz)) measurableSet_ball hbij.injOn]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  simp only [hv, enorm_fderiv_indicator_comp hF hu hz, mul_pow]

/-- A test function of `D`, transplanted to the disc, is a test function. -/
theorem contDiff_indicator_comp {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ D) :
    ContDiff ℝ (⊤ : ℕ∞) ((ball (0 : ℂ) 1).indicator (u ∘ F)) ∧
      HasCompactSupport ((ball (0 : ℂ) 1).indicator (u ∘ F)) ∧
      tsupport ((ball (0 : ℂ) 1).indicator (u ∘ F)) ⊆ ball 0 1 := by
  set v := (ball (0 : ℂ) 1).indicator (u ∘ F) with hv
  have himg : F '' ball 0 1 = D := hbij.image_eq
  set G := Function.invFunOn F (ball 0 1)
  have hG : ContinuousOn G D := by
    rw [← himg]
    exact (_root_.DifferentiableOn.invFunOn hF isOpen_ball hbij.injOn).continuousOn
  set C := G '' tsupport u
  have hC : IsCompact C := hc.image_of_continuousOn (hG.mono hs)
  have hCball : C ⊆ ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact Function.invFunOn_mem (himg.symm ▸ hs hw : w ∈ F '' ball 0 1)
  have hsupp : Function.support v ⊆ C := by
    intro z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := mem_of_indicator_ne_zero hz
    rw [Function.mem_support, hv, indicator_of_mem hzb] at hz
    exact ⟨F z, subset_tsupport u hz, hbij.injOn.leftInvOn_invFunOn hzb⟩
  have htsupp : tsupport v ⊆ C := closure_minimal hsupp hC.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hC hsupp, htsupp.trans hCball⟩
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have hFz : ContDiffAt ℝ (⊤ : ℕ∞) F z :=
      ((hF.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
    exact (hu.contDiffAt.comp z hFz).congr_of_eventuallyEq (indicator_comp_eventuallyEq u F hz)
  · have : v =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hCball (htsupp h))
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- **Hardy's inequality in the disc.** -/
theorem lintegral_hardy_disc {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ ball 0 1) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖u z‖ₑ ^ 2 / ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) ≤
      ∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  sorry

theorem dirichletEigenvalue_ge {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
    (1 / 16 : ℝ≥0∞) / inradius D ^ 2 ≤ dirichletEigenvalue D := by
  sorry

end PolyaTchebotarev
