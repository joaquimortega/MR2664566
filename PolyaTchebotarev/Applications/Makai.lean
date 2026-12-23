/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs
public import PolyaTchebotarev.Capacity.Koebe
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# The theorem of Makai and Hayman

Theorem 5.1 of the paper with the constant `1 / 16`: `λ_D ≥ 1 / (16 R_D²)` for every simply
connected domain `D` with inradius `R_D`. The paper quotes this theorem of Makai and Hayman.

The proof uses a conformal map `F` of the disc onto `D`. Koebe's theorem gives
`(1 - |z|²) |F' z| ≤ 4 R_D`, the Dirichlet integral is a conformal invariant, and Hardy's
inequality `∫ u² / (1 - |z|²)² ≤ ∫ |∇u|²` holds in the disc. Hardy's inequality is proved by
integrating the divergence of the field `-u² (x, y) / (1 - |z|²)`.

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

/-- A disc contained in `D` bounds the inradius of `D` from below. -/
theorem ofReal_le_inradius_of_ball_subset {D : Set ℂ} {z : ℂ} {r : ℝ} (h : ball z r ⊆ D) :
    ENNReal.ofReal r ≤ inradius D := by
  refine le_iSup_of_le z (le_iSup₂_of_le r.toNNReal ?_ le_rfl)
  rcases le_total 0 r with hr | hr
  · rwa [Real.coe_toNNReal r hr]
  · simp [Real.toNNReal_of_nonpos hr]

/-- The inradius of the plane is infinite. -/
theorem inradius_univ : inradius (univ : Set ℂ) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  simpa using ofReal_le_inradius_of_ball_subset (z := 0) (r := r) (subset_univ _)

/-- The image of a conformal map contains discs of radius `(1 - |z|²) |F' z| / 4`. -/
theorem ofReal_le_inradius {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv F z‖ / 4) ≤ inradius D :=
  ofReal_le_inradius_of_ball_subset (hbij.image_eq ▸ ball_subset_image_of_mem hF hbij.injOn hz)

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

/-- The `L²` norm of a continuous function which is not zero is not zero. -/
theorem lintegral_enorm_sq_ne_zero {u : ℂ → ℝ} (hu : Continuous u) (hu0 : u ≠ 0) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 ≠ 0 := by
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  refine hu0 ((Continuous.ae_eq_iff_eq volume hu continuous_const).1 ?_)
  filter_upwards [h] with z hz
  exact (by simpa using hz : u z = 0)

/-- The `L²` norm of a continuous function with compact support is finite. -/
theorem lintegral_enorm_sq_ne_top {u : ℂ → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 ≠ ⊤ := by
  have h := (hu.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc).eLpNorm_lt_top
  have h' := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h
  refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) h')
  simp

/-- The `L²` norm of a function supported in `D`, computed in the disc by the change of variables
`w = F z`. -/
theorem lintegral_enorm_sq_of_bijOn {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ}
    (hs : tsupport u ⊆ D) :
    ∫⁻ w, ‖u w‖ₑ ^ 2 = ∫⁻ z in ball (0 : ℂ) 1, ‖deriv F z‖ₑ ^ 2 * ‖u (F z)‖ₑ ^ 2 := by
  have h : ∫⁻ w, ‖u w‖ₑ ^ 2 = ∫⁻ w in F '' ball 0 1, ‖u w‖ₑ ^ 2 := by
    refine (setLIntegral_eq_of_support_subset fun w hw ↦ ?_).symm
    rw [hbij.image_eq]
    refine hs (subset_tsupport u fun h ↦ hw ?_)
    simp [h]
  rw [h, TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun z hz ↦ hF.differentiableAt (isOpen_ball.mem_nhds hz)) measurableSet_ball hbij.injOn]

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

/-- A real linear form on `ℂ` dominates the sum of the squares of its two coordinates. -/
private lemma sq_add_sq_le_norm_sq (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L I ^ 2 ≤ ‖L‖ ^ 2 := by
  set w := (InnerProductSpace.toDual ℝ ℂ).symm L with hw
  have h (v : ℂ) : L v = inner ℝ w v := by rw [hw, InnerProductSpace.toDual_symm_apply]
  have hn : ‖L‖ = ‖w‖ := by rw [hw, LinearIsometryEquiv.norm_map]
  refine le_of_eq ?_
  rw [hn, h, h, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.inner, sq]

/-- The integral of a partial derivative of a `C¹` function with compact support is zero. -/
private lemma integral_fderiv_apply_eq_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : ℂ) : ∫ z, fderiv ℝ g z v = 0 := by
  have hd : Continuous fun z ↦ fderiv ℝ g z v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : ℂ ↦ (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa using hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ ↦ differentiableAt_const _) (fun z _ ↦ hg.differentiable one_ne_zero z)
  simpa using h

/-- The pointwise identity behind Hardy's inequality: the divergence of the field
`-u² (x, y) / (1 - |z|²)`. -/
private lemma fderiv_hardy_field {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ ball 0 1) :
    let v : ℂ → ℝ := fun z ↦ u z * (1 - ‖z‖ ^ 2)⁻¹
    ContDiff ℝ 1 v ∧ ∀ z : ℂ,
      fderiv ℝ (fun y ↦ u y * v y * (-y.re)) z 1 + fderiv ℝ (fun y ↦ u y * v y * (-y.im)) z I =
        -(2 * v z * (z.re * fderiv ℝ u z 1 + z.im * fderiv ℝ u z I)) - 2 * (u z * v z)
          - 2 * ‖z‖ ^ 2 * v z ^ 2 := by
  intro v
  have hne (z : ℂ) (hz : z ∈ tsupport u) : 1 - ‖z‖ ^ 2 ≠ 0 := by
    have h1 := mem_ball_zero_iff.1 (hs hz)
    have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
    linarith
  have hzero (z : ℂ) (hz : z ∉ tsupport u) : u =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 hz
  have hv : ContDiff ℝ 1 v := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ tsupport u
    · exact hu.contDiffAt.mul
        ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.inv (hne z hz))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ)) ?_
      filter_upwards [hzero z hz] with y hy
      simp [v, hy]
  refine ⟨hv, fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport u
  · have hud := (hu.differentiable one_ne_zero z).hasFDerivAt
    have hn : HasFDerivAt (fun y : ℂ ↦ 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ z)) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
    have hvd := hud.mul ((hasDerivAt_inv (hne z hz)).comp_hasFDerivAt z hn)
    have hx := (hud.mul hvd).mul (Complex.reCLM.hasFDerivAt (x := z)).neg
    have hy := (hud.mul hvd).mul (Complex.imCLM.hasFDerivAt (x := z)).neg
    have hx' : fderiv ℝ (fun y ↦ u y * v y * (-y.re)) z = _ := hx.fderiv
    have hy' : fderiv ℝ (fun y ↦ u y * v y * (-y.im)) z = _ := hy.fderiv
    have h1 : inner ℝ z (1 : ℂ) = z.re := by simp [Complex.inner]
    have h2 : inner ℝ z I = z.im := by simp [Complex.inner]
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hne' := hne z hz
    rw [hx', hy']
    simp only [v, add_apply, smul_apply, neg_apply, Pi.mul_apply, Pi.neg_apply,
      Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, nsmul_eq_mul,
      innerSL_apply_apply, h1, h2, Complex.one_re, Complex.I_im,
      Nat.cast_ofNat]
    rw [hnorm] at hne' ⊢
    field_simp
    ring
  · have h0 := hzero z hz
    have hx : (fun y ↦ u y * v y * (-y.re)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [h0] with y hy
      simp [hy]
    have hy : (fun y ↦ u y * v y * (-y.im)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [h0] with y hy
      simp [hy]
    have huz : u z = 0 := h0.self_of_nhds
    have hfu : fderiv ℝ u z = 0 := by
      rw [h0.fderiv_eq]
      simp
    rw [hx.fderiv_eq, hy.fderiv_eq]
    simp [v, huz, hfu]

/-- A continuous function which vanishes wherever `u` and its partial derivatives vanish is
integrable, if `u` has compact support. -/
private lemma integrable_of_eq_zero_of_fderiv {u g : ℂ → ℝ} (hc : HasCompactSupport u)
    (hg : Continuous g) (h0 : ∀ z, u z = 0 → fderiv ℝ u z = 0 → g z = 0) : Integrable g := by
  refine hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hc fun z hz ↦ ?_)
  by_contra h
  have h' : u =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 h
  have hfu : fderiv ℝ u z = 0 := by
    rw [h'.fderiv_eq]
    simp
  exact hz (h0 z h'.self_of_nhds hfu)

/-- Hardy's inequality for `v = u / (1 - |z|²)`: the integral of `v²` is at most the energy of `u`.
The integral of the divergence of the field vanishes, and it remains to complete two squares. -/
private lemma integral_hardy_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ ball 0 1) :
    ∫ z, (u z * (1 - ‖z‖ ^ 2)⁻¹) ^ 2 ≤ ∫ z, (fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2) := by
  obtain ⟨hv, hdiv⟩ := fderiv_hardy_field hu hs
  set v : ℂ → ℝ := fun z ↦ u z * (1 - ‖z‖ ^ 2)⁻¹ with hvdef
  set p : ℂ → ℝ := fun z ↦ fderiv ℝ u z 1 with hp
  set q : ℂ → ℝ := fun z ↦ fderiv ℝ u z I with hq
  have hpc : Continuous p := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hqc : Continuous q := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv0 (z : ℂ) (h : u z = 0) : v z = 0 := by simp [hvdef, h]
  have hvc' : Continuous v := hv.continuous
  have huc : Continuous u := hu.continuous
  have hsq : Integrable fun z ↦ v z ^ 2 :=
    integrable_of_eq_zero_of_fderiv hc (hvc'.pow 2) fun z h _ ↦ by simp [hv0 z h]
  have hE : Integrable fun z ↦ p z ^ 2 + q z ^ 2 :=
    integrable_of_eq_zero_of_fderiv hc ((hpc.pow 2).add (hqc.pow 2)) fun z _ h ↦ by
      simp [hp, hq, h]
  -- the integral of the divergence vanishes
  have hfield (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (fun y ↦ u y * v y * g y) ∧ HasCompactSupport (fun y ↦ u y * v y * g y) :=
    ⟨(hu.mul hv).mul hg, (hc.mul_right.mul_right : HasCompactSupport (u * v * g))⟩
  have hX := hfield (fun y ↦ -y.re) Complex.reCLM.contDiff.neg
  have hY := hfield (fun y ↦ -y.im) Complex.imCLM.contDiff.neg
  have hdint {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (w : ℂ) :
      Integrable fun z ↦ fderiv ℝ g z w :=
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply ℝ w)
  have h0 : ∫ z, (-(2 * v z * (z.re * p z + z.im * q z)) - 2 * (u z * v z)
      - 2 * ‖z‖ ^ 2 * v z ^ 2) = 0 := by
    simp_rw [hp, hq, ← hdiv]
    rw [integral_add (hdint hX.1 hX.2 1) (hdint hY.1 hY.2 I),
      integral_fderiv_apply_eq_zero hX.1 hX.2, integral_fderiv_apply_eq_zero hY.1 hY.2, add_zero]
  have hd : Integrable fun z ↦ -(2 * v z * (z.re * p z + z.im * q z)) - 2 * (u z * v z)
      - 2 * ‖z‖ ^ 2 * v z ^ 2 :=
    integrable_of_eq_zero_of_fderiv hc (by fun_prop) fun z h _ ↦ by simp [hv0 z h, h]
  -- the pointwise inequality
  have hle : ∫ z, v z ^ 2 ≤ ∫ z, ((p z ^ 2 + q z ^ 2) -
      (-(2 * v z * (z.re * p z + z.im * q z)) - 2 * (u z * v z) - 2 * ‖z‖ ^ 2 * v z ^ 2)) := by
    refine integral_mono hsq (hE.sub hd) fun z ↦ ?_
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have huv : u z * v z = v z ^ 2 * (1 - ‖z‖ ^ 2) := by
      by_cases h : u z = 0
      · simp [h, hv0 z h]
      have h1 := mem_ball_zero_iff.1 (hs (subset_tsupport u h))
      have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
      have : 1 - ‖z‖ ^ 2 ≠ 0 := by linarith
      simp only [hvdef]
      field_simp
    have hr : v z ^ 2 * ‖z‖ ^ 2 ≤ v z ^ 2 := by
      by_cases h : u z = 0
      · simp [hv0 z h]
      have h1 := mem_ball_zero_iff.1 (hs (subset_tsupport u h))
      have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
      exact mul_le_of_le_one_right (sq_nonneg _) this
    rw [huv]
    rw [hnorm] at hr ⊢
    nlinarith [sq_nonneg (p z + v z * z.re), sq_nonneg (q z + v z * z.im)]
  rwa [integral_sub hE hd, h0, sub_zero] at hle

/-- **Hardy's inequality in the disc.** -/
theorem lintegral_hardy_disc {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ ball 0 1) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖u z‖ₑ ^ 2 / ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) ≤
      ∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  set v : ℂ → ℝ := fun z ↦ u z * (1 - ‖z‖ ^ 2)⁻¹ with hvdef
  have hpc : Continuous fun z ↦ fderiv ℝ u z 1 :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hqc : Continuous fun z ↦ fderiv ℝ u z I :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hv0 (z : ℂ) (h : u z = 0) : v z = 0 := by simp [hvdef, h]
  have hsq : Integrable fun z ↦ v z ^ 2 :=
    integrable_of_eq_zero_of_fderiv hc ((fderiv_hardy_field hu hs).1.continuous.pow 2)
      fun z h _ ↦ by simp [show u z * (1 - ‖z‖ ^ 2)⁻¹ = 0 from hv0 z h, v]
  have hE : Integrable fun z ↦ fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 :=
    integrable_of_eq_zero_of_fderiv hc ((hpc.pow 2).add (hqc.pow 2)) fun z _ h ↦ by simp [h]
  have hmain : ∫ z, v z ^ 2 ≤ ∫ z, (fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2) :=
    integral_hardy_le hu hc hs
  -- back to lower integrals
  have hL : ∫⁻ z in ball (0 : ℂ) 1, ‖u z‖ₑ ^ 2 / ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2) =
      ENNReal.ofReal (∫ z, v z ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun z ↦ sq_nonneg _),
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · have : ‖z‖ ^ 2 < 1 :=
        pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
      have hpos : 0 < (1 - ‖z‖ ^ 2) ^ 2 := pow_pos (by linarith) 2
      rw [indicator_of_mem hz, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_div_of_pos hpos, Real.norm_eq_abs, sq_abs]
      congr 1
      simp only [hvdef]
      rw [mul_pow, inv_pow, div_eq_mul_inv]
    · have : u z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)
      rw [indicator_of_notMem hz, hv0 z this]
      simp
  rw [hL]
  refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun z ↦ by positivity)]
  refine lintegral_mono fun z ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sq_add_sq_le_norm_sq _)

/-- The Poincaré inequality with the inradius: Koebe's theorem bounds `|F'|`, and Hardy's
inequality and the conformal invariance of the energy conclude. -/
private lemma lintegral_enorm_sq_le_of_inradius {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) {R : ℝ} (hR : 0 < R)
    (hRD : inradius D = ENNReal.ofReal R) {u : ℂ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ D) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 ≤ ENNReal.ofReal (16 * R ^ 2) * ∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  obtain ⟨hv1, hv2, hv3⟩ := contDiff_indicator_comp hF hbij hu hc hs
  set v := (ball (0 : ℂ) 1).indicator (u ∘ F)
  rw [lintegral_enorm_sq_of_bijOn hF hbij hs]
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖deriv F z‖ₑ ^ 2 * ‖u (F z)‖ₑ ^ 2
      ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (16 * R ^ 2) *
          (‖v z‖ₑ ^ 2 / ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ 2)) := by
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
        have : ‖z‖ ^ 2 < 1 :=
          pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero
        have hpos : 0 < 1 - ‖z‖ ^ 2 := by linarith
        have hder : ‖deriv F z‖ ≤ 4 * R / (1 - ‖z‖ ^ 2) := by
          have h := ofReal_le_inradius hF hbij hz
          rw [hRD, ENNReal.ofReal_le_ofReal_iff hR.le] at h
          rw [le_div_iff₀ hpos]
          linarith
        have hvz : v z = u (F z) := indicator_of_mem hz _
        rw [hvz, ← ofReal_norm (deriv F z), ← ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.div_eq_inv_mul, ← mul_assoc,
          ← ENNReal.ofReal_inv_of_pos (pow_pos hpos 2),
          ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        refine (pow_le_pow_left₀ (norm_nonneg _) hder 2).trans_eq ?_
        rw [div_pow, div_eq_mul_inv]
        ring
    _ ≤ ENNReal.ofReal (16 * R ^ 2) * ∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_fderiv_comp_sq hF hbij hu1 hs]
        exact mul_le_mul_right
          (lintegral_hardy_disc (hv1.of_le (by exact_mod_cast le_top)) hv2 hv3) _

/-- **Theorem 5.1** with the constant `1 / 16`: the first eigenvalue of a simply connected domain
is at least `1 / (16 R_D²)`. -/
theorem dirichletEigenvalue_ge {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
    (1 / 16 : ℝ≥0∞) / inradius D ^ 2 ≤ dirichletEigenvalue D := by
  rcases eq_or_ne D univ with rfl | hne
  · simp [inradius_univ]
  obtain ⟨z₀, hz₀⟩ : D.Nonempty := hs.nonempty
  obtain ⟨F, hF, hbij, -⟩ := exists_conformal hD hs hne hz₀
  rcases eq_or_ne (inradius D) ⊤ with htop | htop
  · simp [htop]
  set R := (inradius D).toReal
  have hRD : inradius D = ENNReal.ofReal R := (ENNReal.ofReal_toReal htop).symm
  have hRpos : 0 < R := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hD z₀ hz₀
    refine ENNReal.ofReal_pos.1 (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr) ?_)
    exact hRD ▸ ofReal_le_inradius_of_ball_subset hsub
  unfold dirichletEigenvalue
  refine le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun hc ↦ le_iInf fun hsu ↦ le_iInf fun hu0 ↦ ?_
  have hc16 : (1 / 16 : ℝ≥0∞) / inradius D ^ 2 * ENNReal.ofReal (16 * R ^ 2) = 1 := by
    have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hRD, h16, ← ENNReal.ofReal_pow hRpos.le, ← ENNReal.ofReal_div_of_pos (pow_pos hRpos 2),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl (lintegral_enorm_sq_ne_zero hu.continuous hu0))
    (Or.inl (lintegral_enorm_sq_ne_top hu.continuous hc))]
  refine (mul_le_mul_right (lintegral_enorm_sq_le_of_inradius hF hbij hRpos hRD hu hc hsu)
    _).trans_eq ?_
  rw [← mul_assoc, hc16, one_mul]

end PolyaTchebotarev
