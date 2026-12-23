/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.Bessel
public import PolyaTchebotarev.Applications.Makai
public import TauCeti.Analysis.Complex.Conformal.Area
import AnalysisToolkit.Complex.Polar
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# An upper bound of the first eigenvalue

Lemma 5.2: the first eigenfunction of the disc, transplanted by the conformal map, is a test
function for the first eigenvalue of the domain.

See `blueprint/M24_TestFunction.md`.

## Implementation notes

* Parseval's identity for the power series of `F'` on a circle is obtained from the Fourier basis
  of `L²` of the circle of length `2 π`.
-/

open Complex Metric Set Filter MeasureTheory AnalysisToolkit
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A radial function `G (‖z‖²)` of the disc, with `G` smooth and zero near `1`, transplanted by
`F`, is a test function. -/
theorem dirichletEigenvalue_mul_le_of_radial {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) {G : ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) {r : ℝ} (hr : r < 1) (hGr : ∀ t, r ≤ t → G t = 0)
    (hG0 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0) :
    dirichletEigenvalue D *
        ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (G (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) ≤
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((2 * ‖z‖ * deriv G (‖z‖ ^ 2)) ^ 2) := by
  obtain ⟨t, ht, hGt⟩ := hG0
  set H := Function.invFunOn F (ball 0 1)
  have himg : F '' ball 0 1 = D := hbij.image_eq
  have hDo : IsOpen D := by
    rcases (hF.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
    · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        norm_num
      have := hbij.injOn h0 h1 ((hw _ h0).trans (hw _ h1).symm)
      norm_num at this
    · exact himg ▸ h _ Subset.rfl isOpen_ball
  have hHd : DifferentiableOn ℂ H D := by
    rw [← himg]
    exact _root_.DifferentiableOn.invFunOn hF isOpen_ball hbij.injOn
  have hHF {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : H (F z) = z := hbij.injOn.leftInvOn_invFunOn hz
  have hFH {w : ℂ} (hw : w ∈ D) : F (H w) = w := by
    rw [← himg] at hw
    exact Function.invFunOn_eq hw
  have hsq : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ ↦ G (‖z‖ ^ 2) := hG.comp (contDiff_norm_sq ℝ)
  set u : ℂ → ℝ := D.indicator fun w ↦ G (‖H w‖ ^ 2) with hu
  -- the support of `u` is compact and lies in `D`
  set ρ := √r with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    simpa using hr
  have hρball : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  set C := F '' closedBall (0 : ℂ) ρ
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn (hF.continuousOn.mono hρball)
  have hCD : C ⊆ D := himg ▸ image_mono hρball
  have hsupp : Function.support u ⊆ C := by
    intro w hw
    have hwD : w ∈ D := mem_of_indicator_ne_zero hw
    rw [Function.mem_support, hu, indicator_of_mem hwD] at hw
    refine ⟨H w, ?_, hFH hwD⟩
    have h : ‖H w‖ ^ 2 < r := lt_of_not_ge fun h ↦ hw (hGr _ h)
    rw [mem_closedBall_zero_iff, hρ]
    exact Real.le_sqrt_of_sq_le h.le
  have htsupp : tsupport u ⊆ C := closure_minimal hsupp hC.isClosed
  have hus : tsupport u ⊆ D := htsupp.trans hCD
  have huc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hC hsupp
  have hus' : ContDiff ℝ (⊤ : ℕ∞) u := by
    refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
    by_cases hw : w ∈ D
    · have hHw : ContDiffAt ℝ (⊤ : ℕ∞) H w :=
        ((hHd.analyticAt (hDo.mem_nhds hw)).contDiffAt).restrict_scalars ℝ
      refine (hsq.contDiffAt.comp w hHw).congr_of_eventuallyEq ?_
      filter_upwards [hDo.mem_nhds hw] with y hy
      exact indicator_of_mem hy _
    · have : u =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hw (hus h)
      exact contDiffAt_const.congr_of_eventuallyEq this
  have huF {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : u (F z) = G (‖z‖ ^ 2) := by
    rw [hu, indicator_of_mem (hbij.mapsTo hz), hHF hz]
  have hu0 : u ≠ 0 := by
    have hz : ((√t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_lt' one_pos]
      simpa using ht.2
    intro h
    have := huF hz
    rw [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ht.1.le] at this
    exact hGt this.symm
  -- the transplanted function is the radial function
  have hv : (ball (0 : ℂ) 1).indicator (u ∘ F) = fun z ↦ G (‖z‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, Function.comp_apply, huF hz]
    · rw [indicator_of_notMem hz, hGr]
      rw [mem_ball_zero_iff, not_lt] at hz
      exact hr.le.trans (one_le_pow₀ hz)
  have hgrad (z : ℂ) : ‖fderiv ℝ (fun y : ℂ ↦ G (‖y‖ ^ 2)) z‖ₑ =
      ENNReal.ofReal |2 * ‖z‖ * deriv G (‖z‖ ^ 2)| := by
    have h : HasFDerivAt (fun y : ℂ ↦ G (‖y‖ ^ 2))
        (deriv G (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z :=
      ((hG.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rw [h.fderiv, ← ofReal_norm, norm_smul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      innerSL_apply_norm, Real.norm_eq_abs, Real.norm_natCast, Nat.cast_ofNat, abs_mul, abs_mul,
      abs_two, abs_norm, mul_comm]
  set A := ∫⁻ w, ‖fderiv ℝ u w‖ₑ ^ 2 with hA
  set B := ∫⁻ w, ‖u w‖ₑ ^ 2 with hB
  have hAv : A = ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal ((2 * ‖z‖ * deriv G (‖z‖ ^ 2)) ^ 2) := by
    rw [hA, ← lintegral_fderiv_comp_sq hF hbij (hus'.of_le (by exact_mod_cast le_top)) hus, hv,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    rw [hgrad, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]
    have hz' : r < ‖z‖ ^ 2 := by
      rw [mem_ball_zero_iff, not_lt] at hz
      exact hr.trans_le (one_le_pow₀ hz)
    have h0 : G =ᶠ[𝓝 (‖z‖ ^ 2)] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hz'] with y hy
      exact hGr y (le_of_lt hy)
    rw [indicator_of_notMem hz, h0.deriv_eq]
    simp
  have hBv : B = ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (G (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) := by
    have h1 : B = ∫⁻ w in F '' ball 0 1, ‖u w‖ₑ ^ 2 := by
      refine (setLIntegral_eq_of_support_subset fun w hw ↦ ?_).symm
      rw [himg]
      refine hus (subset_tsupport u fun h ↦ hw ?_)
      simp [h]
    rw [h1, TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z hz ↦ hF.differentiableAt (isOpen_ball.mem_nhds hz)) measurableSet_ball hbij.injOn]
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    simp only [huF hz]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      Real.norm_eq_abs (G _), sq_abs, mul_comm]
  have huc' : Continuous u := hus'.continuous
  have hB0 : B ≠ 0 := by
    intro h
    rw [hB, lintegral_eq_zero_iff (by fun_prop)] at h
    refine hu0 ((Continuous.ae_eq_iff_eq volume huc' continuous_const).1 ?_)
    filter_upwards [h] with z hz
    exact (by simpa using hz : u z = 0)
  have hBtop : B ≠ ⊤ := by
    have h := (huc'.memLp_of_hasCompactSupport (p := 2) (μ := volume) huc).eLpNorm_lt_top
    have h' := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top h
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun z ↦ ?_) h')
    simp
  have hle : dirichletEigenvalue D ≤ A / B :=
    iInf_le_of_le u <| iInf_le_of_le hus' <| iInf_le_of_le huc <| iInf_le_of_le hus <|
      iInf_le_of_le hu0 le_rfl
  rw [← hAv, ← hBv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBtop)).1 hle

/-- **Parseval's identity** for an absolutely convergent power series on a circle. -/
private lemma integral_norm_tsum_exp_sq {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖) :
    ∫ θ in (0 : ℝ)..2 * π, ‖∑' n : ℕ, c n * cexp (n * θ * I)‖ ^ 2 =
      2 * π * ∑' n, ‖c n‖ ^ 2 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let e : ℕ → C(AddCircle (2 * π), ℂ) := fun n ↦ c n • AddCircle.fourier (n : ℤ)
  have he : Summable e := by
    refine Summable.of_norm (hc.congr fun n ↦ ?_)
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
  set f : C(AddCircle (2 * π), ℂ) := ∑' n, e n with hf
  set g := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f with hg
  have hgsum : HasSum (fun n : ℕ ↦ c n • AddCircle.fourierBasis (T := 2 * π) (n : ℤ)) g := by
    have h := he.hasSum.mapL (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ)
    refine h.congr_fun fun n ↦ ?_
    simp only [e, map_smul, AddCircle.coe_fourierBasis, AddCircle.fourierLp]
  have hcoeff (i : ℤ) : HasSum (fun n : ℕ ↦ if i = (n : ℤ) then c n else 0)
      (AddCircle.fourierCoeff g i) := by
    have h := hgsum.mapL (innerSL ℂ (AddCircle.fourierBasis (T := 2 * π) i))
    rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply]
    refine h.congr_fun fun n ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right,
      orthonormal_iff_ite.1 (AddCircle.fourierBasis (T := 2 * π)).orthonormal]
    split_ifs <;> simp
  have hpos (n : ℕ) : AddCircle.fourierCoeff g (n : ℤ) = c n := by
    refine (hcoeff n).unique ?_
    convert hasSum_ite_eq n (c n) using 2 with m
    by_cases h : m = n
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (by exact_mod_cast Ne.symm h)]
  have hneg (i : ℤ) (hi : i ∉ range ((↑) : ℕ → ℤ)) : ‖AddCircle.fourierCoeff g i‖ ^ 2 = 0 := by
    have : AddCircle.fourierCoeff g i = 0 := by
      refine (hcoeff i).unique (hasSum_zero.congr_fun fun n ↦ ?_)
      exact ite_eq_right fun h ↦ hi ⟨n, h.symm⟩
    simp [this]
  have h := (Nat.cast_injective.hasSum_iff hneg).2 (AddCircle.hasSum_sq_fourierCoeff g)
  have h' : ∑' n, ‖c n‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    (h.congr_fun fun n ↦ by rw [Function.comp_apply, hpos]).tsum_eq
  have hgf : ∫ t, ‖g t‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∫ t, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle f]
      with t ht
    rw [hg, ht]
  have hfθ (θ : ℝ) : f (θ : AddCircle (2 * π)) = ∑' n : ℕ, c n * cexp (n * θ * I) := by
    rw [hf, tsum_apply he]
    refine tsum_congr fun n ↦ ?_
    simp only [e, smul_apply, smul_eq_mul, AddCircle.fourier_coe_apply]
    congr 2
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h', hgf, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) 0,
    zero_add, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  simp_rw [hfθ]

/-- The mean of `‖F'‖²` on a circle of radius `s < 1`, in terms of the Taylor coefficients. -/
private lemma lintegral_circle_norm_deriv_sq {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (‖deriv F (circleMap 0 s θ)‖ ^ 2) =
      ∑' m : ℕ, ENNReal.ofReal (2 * π *
        ((m + 1 : ℕ) ^ 2 * ‖iteratedDeriv (m + 1) F 0 / (m + 1).factorial‖ ^ 2) *
          s ^ (2 * m)) := by
  set b : ℕ → ℂ := fun m ↦ iteratedDeriv (m + 1) F 0 / m.factorial with hb
  have hd : DifferentiableOn ℂ (deriv F) (ball 0 1) := hF.deriv isOpen_ball
  have hseries (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : HasSum (fun m ↦ b m * z ^ m) (deriv F z) := by
    refine (Complex.hasSum_taylorSeries_on_ball hd hz).congr_fun fun m ↦ ?_
    rw [iteratedDeriv_succ'.symm, sub_zero, smul_eq_mul, smul_eq_mul, hb]
    ring
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsum : Summable fun m ↦ ‖b m * (s : ℂ) ^ m‖ := (hseries _ hsb).summable.norm
  have hmem (θ : ℝ) : circleMap 0 s θ ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hs]
  have hval (θ : ℝ) : deriv F (circleMap 0 s θ) =
      ∑' m : ℕ, b m * (s : ℂ) ^ m * cexp (m * θ * I) := by
    rw [← (hseries _ (hmem θ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [circleMap_zero, mul_pow, ← Complex.exp_natCast_mul]
    ring_nf
  have hcont : Continuous fun θ ↦ ‖deriv F (circleMap 0 s θ)‖ ^ 2 :=
    (hd.continuousOn.comp_continuous (continuous_circleMap 0 s) hmem).norm.pow 2
  have hnorm (m : ℕ) : ‖b m * (s : ℂ) ^ m‖ ^ 2 =
      (m + 1 : ℕ) ^ 2 * ‖iteratedDeriv (m + 1) F 0 / (m + 1).factorial‖ ^ 2 * s ^ (2 * m) := by
    have hfac : b m = (m + 1 : ℕ) * (iteratedDeriv (m + 1) F 0 / (m + 1).factorial) := by
      have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have h2 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      rw [hb, Nat.factorial_succ]
      push_cast
      field_simp
    rw [hfac, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hs]
    ring
  have hsq : Summable fun m ↦ ‖b m * (s : ℂ) ^ m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m ↦ sq_nonneg _) (fun m ↦ ?_)
      (hsum.mul_left (∑' k, ‖b k * (s : ℂ) ^ k‖))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hsum.le_tsum m fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  have h2π : (0 : ℝ) ≤ 2 * π := Real.two_pi_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc) (ae_of_all _ fun _ ↦
      sq_nonneg _), ← intervalIntegral.integral_of_le h2π]
  simp_rw [hval]
  rw [integral_norm_tsum_exp_sq hsum, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg h2π (sq_nonneg _)) (hsq.mul_left _)]
  refine tsum_congr fun m ↦ ?_
  rw [hnorm]
  congr 1
  ring

/-- Integration in polar coordinates of a radial weight against `|F'|²`. -/
theorem lintegral_radial_mul_deriv_sq {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (g ‖z‖ ^ 2 * ‖deriv F z‖ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (2 * π * n ^ 2 * ‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 *
        ∫ r in (0 : ℝ)..1, g r ^ 2 * r ^ (2 * n - 1)) := by
  have hmeas : Measurable fun z : ℂ ↦ ENNReal.ofReal (g ‖z‖ ^ 2 * ‖deriv F z‖ ^ 2) :=
    (((hg.measurable.comp measurable_norm).pow_const 2).mul
      ((measurable_deriv F).norm.pow_const 2)).ennreal_ofReal
  set a : ℕ → ℝ := fun n ↦ ‖iteratedDeriv n F 0 / n.factorial‖ with ha
  set w : ℕ → ℝ := fun m ↦ 2 * π * ((m + 1 : ℕ) ^ 2 * a (m + 1) ^ 2) with hw
  have hw0 (m : ℕ) : 0 ≤ w m := by
    have := Real.pi_pos
    positivity
  have hcont (m : ℕ) : Continuous fun r : ℝ ↦ g r ^ 2 * r ^ (2 * m + 1) :=
    (hg.pow 2).mul (continuous_pow _)
  have hcircle (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal s * ∫⁻ θ in Ioc 0 (2 * π),
        ENNReal.ofReal (g ‖circleMap 0 s θ‖ ^ 2 * ‖deriv F (circleMap 0 s θ)‖ ^ 2) =
        ∑' m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal (g s ^ 2 * s ^ (2 * m + 1)) := by
    have hn (θ : ℝ) : ‖circleMap 0 s θ‖ = s := by
      rw [norm_circleMap_zero, abs_of_pos hs.1]
    simp_rw [hn, ENNReal.ofReal_mul (sq_nonneg (g s))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_circle_norm_deriv_sq hF hs.1.le hs.2, ← mul_assoc,
      ← ENNReal.ofReal_mul hs.1.le, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have := hs.1.le
    rw [← ENNReal.ofReal_mul (mul_nonneg this (sq_nonneg _)),
      ← ENNReal.ofReal_mul (sq_nonneg (g s)), ← ENNReal.ofReal_mul (hw0 m)]
    congr 1
    simp only [hw, ha]
    ring
  have hterm (m : ℕ) : ∫⁻ s in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (w m) * ENNReal.ofReal (g s ^ 2 * s ^ (2 * m + 1)) =
      ENNReal.ofReal (w m * ∫ r in (0 : ℝ)..1, g r ^ 2 * r ^ (2 * m + 1)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (hw0 m),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((hcont m).integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have := hr.1.le
    exact mul_nonneg (sq_nonneg _) (pow_nonneg this _)
  rw [setLIntegral_ball_eq_lintegral_circleMap 0 1 hmeas,
    setLIntegral_congr_fun measurableSet_Ioo hcircle, lintegral_tsum fun m ↦
      (((hcont m).measurable.ennreal_ofReal).const_mul _).aemeasurable,
    tsum_eq_zero_add' (f := fun n : ℕ ↦ ENNReal.ofReal (2 * π * n ^ 2 * a n ^ 2 *
      ∫ r in (0 : ℝ)..1, g r ^ 2 * r ^ (2 * n - 1))) CompleteLattice.summable]
  have h0 : ENNReal.ofReal (2 * π * (0 : ℕ) ^ 2 * a 0 ^ 2 *
      ∫ r in (0 : ℝ)..1, g r ^ 2 * r ^ (2 * 0 - 1)) = 0 := by simp
  rw [h0, zero_add]
  refine tsum_congr fun m ↦ ?_
  rw [hterm, show 2 * (m + 1) - 1 = 2 * m + 1 by lia]
  congr 1
  simp only [hw]
  ring


end PolyaTchebotarev
