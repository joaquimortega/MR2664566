/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
import AnalysisToolkit.Complex.Polar
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SquareRoots
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# The area theorem and Koebe's theorems

The area theorem for the first coefficient (`norm_deriv_le_of_injOn`), Bieberbach's bound of the
second coefficient (`norm_iteratedDeriv_two_le`), Koebe's one quarter theorem
(`ball_subset_image`) and the growth theorem (`norm_sub_le_growth`). The paper quotes these results.

See `blueprint/M06_Koebe.md`.

## Implementation notes

* Area theorem: the image of the annulus `ε < ‖z‖ < 1` lies in the ellipse `T (closedBall 0 M)`,
  `T u = u + μ ū`, because the exterior of the ellipse is connected, avoids the image of the circle
  of radius `ε`, and meets the image of the punctured disc, so it is contained in it.
* The two Fourier coefficients of Bessel's inequality are computed with the mean value property
  only.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The mean of `‖(-c / z² + h' z)‖²` over the circle of radius `s` is at least
`‖c‖² / s⁴ + ‖h' 0‖²`: Bessel's inequality for two Fourier coefficients. -/
private lemma le_integral_sq_circle {c : ℂ} {h' : ℂ → ℂ} (hh' : DifferentiableOn ℂ h' (ball 0 1))
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    2 * π * (‖c‖ ^ 2 / s ^ 4 + ‖h' 0‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..2 * π, ‖-c / circleMap 0 s θ ^ 2 + h' (circleMap 0 s θ)‖ ^ 2 := by
  have hsub : closedBall (0 : ℂ) |s| ⊆ ball 0 1 := by
    rw [abs_of_pos hs]
    exact closedBall_subset_ball hs1
  have hmem (θ : ℝ) : circleMap 0 s θ ∈ ball (0 : ℂ) 1 :=
    hsub (by rw [abs_of_pos hs]; exact circleMap_mem_closedBall 0 hs.le θ)
  have hne (θ : ℝ) : circleMap 0 s θ ≠ 0 := circleMap_ne_center hs.ne'
  have hcont : Continuous fun θ ↦ h' (circleMap 0 s θ) :=
    hh'.continuousOn.comp_continuous (continuous_circleMap 0 s) hmem
  have hmean (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 1)) :
      ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 s θ) = (2 * π) • g 0 := by
    have h1 : DiffContOnCl ℂ g (ball 0 |s|) :=
      (hg.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    rw [← h1.circleAverage, Real.circleAverage_def, smul_inv_smul₀ Real.two_pi_pos.ne']
  -- the two cross terms
  set A : ℂ := h' 0 with hA
  set v : ℝ → ℂ := fun θ ↦ -c / circleMap 0 s θ ^ 2 with hv
  have hvc : Continuous v :=
    continuous_const.div ((continuous_circleMap 0 s).pow 2) fun θ ↦ pow_ne_zero 2 (hne θ)
  have hvn (θ : ℝ) : ‖v θ‖ ^ 2 = ‖c‖ ^ 2 / s ^ 4 := by
    simp only [hv, norm_div, norm_neg, norm_pow, norm_circleMap_zero, abs_of_pos hs]
    ring
  have hsq : ∫ θ in (0 : ℝ)..2 * π, (starRingEnd ℂ) (v θ) * (h' (circleMap 0 s θ)) = 0 := by
    have hpt (θ : ℝ) : (starRingEnd ℂ) (v θ) * h' (circleMap 0 s θ) =
        (-(starRingEnd ℂ) c / s ^ 4) *
          (circleMap 0 s θ ^ 2 * h' (circleMap 0 s θ)) := by
      have hconj : (starRingEnd ℂ) (circleMap 0 s θ) * circleMap 0 s θ = (s : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_zero,
          abs_of_pos hs, Complex.ofReal_pow]
      have h0 := hne θ
      have h1 : (starRingEnd ℂ) (circleMap 0 s θ) = (s : ℂ) ^ 2 / circleMap 0 s θ :=
        eq_div_of_mul_eq h0 hconj
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      simp only [hv, map_div₀, map_neg, map_pow, h1]
      field_simp
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      hmean (fun z ↦ z ^ 2 * h' z) ((differentiableOn_id.pow 2).mul hh')]
    simp
  have hlin : ∫ θ in (0 : ℝ)..2 * π, (starRingEnd ℂ) A * (h' (circleMap 0 s θ)) =
      (2 * π) * (‖A‖ ^ 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, hmean h' hh', ← hA, Complex.real_smul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    push_cast
    ring
  have hint (w : ℝ → ℂ) (hw : Continuous w) :
      ∫ θ in (0 : ℝ)..2 * π, ((starRingEnd ℂ) (w θ) * h' (circleMap 0 s θ)).re =
        (∫ θ in (0 : ℝ)..2 * π, (starRingEnd ℂ) (w θ) * h' (circleMap 0 s θ)).re :=
    Complex.reCLM.intervalIntegral_comp_comm
      (((Complex.continuous_conj.comp hw).mul hcont).intervalIntegrable _ _)
  have hptw (θ : ℝ) : ‖c‖ ^ 2 / s ^ 4 - ‖A‖ ^ 2
      + 2 * ((starRingEnd ℂ) (v θ) * h' (circleMap 0 s θ)).re
      + 2 * ((starRingEnd ℂ) A * h' (circleMap 0 s θ)).re
      ≤ ‖v θ + h' (circleMap 0 s θ)‖ ^ 2 := by
    have h1 := sq_nonneg ‖h' (circleMap 0 s θ) - A‖
    rw [← hvn θ]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1 ⊢
    nlinarith
  have i1 : IntervalIntegrable (fun θ ↦ 2 * ((starRingEnd ℂ) (v θ) * h' (circleMap 0 s θ)).re)
      volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp hvc).mul hcont))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ ↦ 2 * ((starRingEnd ℂ) A * h' (circleMap 0 s θ)).re)
      volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul hcont))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((intervalIntegrable_const.add i1).add i2)
    (((hvc.add hcont).norm.pow 2).intervalIntegrable _ _) fun θ _ ↦ hptw θ
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add i1) i2,
    intervalIntegral.integral_add intervalIntegrable_const i1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint v hvc, hint (fun _ ↦ A) continuous_const,
    hsq, hlin] at hmono
  refine le_trans (le_of_eq ?_) hmono
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.zero_re, smul_eq_mul]
  ring

/-- The real linear map `u ↦ u + μ ū`. -/
private def shear (μ : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id + (LinearMap.mulLeft ℝ μ).comp Complex.conjAe.toLinearMap

private lemma shear_apply (μ u : ℂ) : shear μ u = u + μ * (starRingEnd ℂ) u := rfl

private lemma det_shear (μ : ℂ) : LinearMap.det (shear μ) = 1 - ‖μ‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm,
    Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, shear_apply]
  ring

/-- The area of the image of `closedBall 0 M` under `u ↦ u + μ ū`, `‖μ‖ ≤ 1`, is at most
`π M²`. -/
private lemma volume_shear_image_le {μ : ℂ} (hμ : ‖μ‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    volume (shear μ '' closedBall 0 M) ≤ ENNReal.ofReal (π * M ^ 2) := by
  rw [Measure.addHaar_image_linearMap, det_shear, Complex.volume_closedBall]
  have h1 : |1 - ‖μ‖ ^ 2| ≤ 1 := by
    have : ‖μ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hμ
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg ‖μ‖]
  calc ENNReal.ofReal |1 - ‖μ‖ ^ 2| * (ENNReal.ofReal M ^ 2 * NNReal.pi)
      ≤ 1 * (ENNReal.ofReal M ^ 2 * NNReal.pi) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 h1
    _ = ENNReal.ofReal (π * M ^ 2) := by
        rw [one_mul, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hM, mul_comm,
          ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- The inverse of `u ↦ u + μ ū`, for `‖μ‖ < 1`. -/
private lemma shear_inverse {μ : ℂ} (hμ : ‖μ‖ < 1) (w : ℂ) :
    shear μ ((w - μ * (starRingEnd ℂ) w) / (1 - ‖μ‖ ^ 2 : ℝ)) = w := by
  have hdet : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
  have hne : ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdet.ne'
  have hμμ : μ * (starRingEnd ℂ) μ = (‖μ‖ : ℂ) ^ 2 := Complex.mul_conj' μ
  rw [shear_apply, map_div₀, Complex.conj_ofReal, mul_div_assoc', ← add_div, div_eq_iff hne]
  simp only [map_sub, map_mul, Complex.conj_conj]
  push_cast
  linear_combination (-w) * hμμ

/-- A function `c / z + h z`, with `c ≠ 0` and `h` continuous at the origin, tends to infinity at
the origin. -/
lemma tendsto_div_add_cobounded {c : ℂ} {h : ℂ → ℂ} (hh : ContinuousAt h 0) (hc : c ≠ 0) :
    Tendsto (fun z ↦ c / z + h z) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
  intro R
  have h1 : Tendsto (fun z : ℂ ↦ ‖c / z‖) (𝓝[≠] 0) atTop := by
    simp_rw [norm_div, div_eq_mul_inv]
    refine Tendsto.const_mul_atTop (norm_pos_iff.2 hc) ?_
    simp_rw [← norm_inv]
    exact tendsto_norm_inv_nhdsNE_zero_atTop
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖h z‖ < ‖h 0‖ + 1 :=
    (hh.norm.eventually_lt_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1.eventually_ge_atTop (R + (‖h 0‖ + 1)), h2] with z hz1 hz2
  have := norm_sub_le_norm_add (c / z) (h z)
  linarith

/-- If `F` tends to infinity at the origin and is continuous on `S \ {0}`, with `S` compact, then
`F '' (S \ {0})` is closed. -/
lemma isClosed_image_sdiff_zero {F : ℂ → ℂ} {S : Set ℂ} (hS : IsCompact S)
    (hF : ContinuousOn F (S \ {0})) (h0 : Tendsto F (𝓝[≠] 0) (Bornology.cobounded ℂ)) :
    IsClosed (F '' (S \ {0})) := by
  refine isClosed_of_closure_subset fun w hw ↦ ?_
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖w‖ + 1 < ‖F z‖ :=
    (tendsto_norm_atTop_iff_cobounded.2 h0).eventually_gt_atTop _
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hKsub : S \ ball 0 δ ⊆ S \ {0} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_ball_self hδ))
  have himK : IsCompact (F '' (S \ ball 0 δ)) :=
    (hS.diff isOpen_ball).image_of_continuousOn (hF.mono hKsub)
  have hwK : w ∈ F '' (S \ ball 0 δ) := by
    rw [← himK.isClosed.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hw (min η 1) (lt_min hη one_pos)
    refine ⟨F z, ⟨z, ⟨hz.1, fun hzδ ↦ ?_⟩, rfl⟩, hd.trans_le (min_le_left _ _)⟩
    have h1 : ‖w‖ + 1 < ‖F z‖ := hδR ⟨hzδ, hz.2⟩
    have h2 : ‖F z‖ ≤ ‖w‖ + dist w (F z) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_norm_add_norm_sub' _ _
    linarith [hd.trans_le (min_le_right _ _)]
  exact image_mono hKsub hwK

/-- A connected set of values that reaches infinity and avoids the image of the circle of radius
`ε` lies in the image of the punctured disc of radius `ε` by `c / z + h z`. -/
private lemma subset_image_punctured_ball {c : ℂ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hc : c ≠ 0) (hinj : InjOn (fun z ↦ c / z + h z) (ball 0 1 \ {0})) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {S : Set ℂ} (hS : IsPreconnected S) (hSfar : ∃ R : ℝ, ∀ w, R < ‖w‖ → w ∈ S)
    (hSbd : ∀ z : ℂ, ‖z‖ = ε → c / z + h z ∉ S) :
    S ⊆ (fun z ↦ c / z + h z) '' (ball 0 ε \ {0}) := by
  set F : ℂ → ℂ := fun z ↦ c / z + h z
  have hsub : ball (0 : ℂ) ε \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball hε1.le)
  have hFd : DifferentiableOn ℂ F (ball 0 1 \ {0}) :=
    ((differentiableOn_const c).div differentiableOn_id
      fun z (hz : z ∈ ball (0 : ℂ) 1 \ {0}) ↦ hz.2).add
      (hh.mono sdiff_subset)
  have hopen : IsOpen (ball (0 : ℂ) ε \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hFa : AnalyticOnNhd ℂ F (ball 0 1 \ {0}) :=
    hFd.analyticOnNhd (isOpen_ball.sdiff isClosed_singleton)
  have himopen : IsOpen (F '' (ball 0 ε \ {0})) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    rcases (hFa z (hsub hz)).eventually_constant_or_nhds_le_map_nhds with hcst | hmap
    · have hev : ∀ᶠ y in 𝓝[≠] z, y = z := by
        have h1 : ∀ᶠ y in 𝓝 z, y ∈ ball (0 : ℂ) 1 \ {0} :=
          (isOpen_ball.sdiff isClosed_singleton).mem_nhds (hsub hz)
        filter_upwards [(hcst.and h1).filter_mono nhdsWithin_le_nhds] with y hy
        exact hinj hy.2 (hsub hz) hy.1
      obtain ⟨y, hy1, hy2⟩ := (hev.and self_mem_nhdsWithin).exists
      exact absurd hy1 hy2
    · exact hmap (image_mem_map (hopen.mem_nhds hz))
  have h0 : Tendsto F (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_div_add_cobounded (hh.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)) hc
  obtain ⟨R, hR⟩ := hSfar
  have hne : (S ∩ F '' (ball 0 ε \ {0})).Nonempty := by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) ε :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 hε)
    have hfar := (tendsto_norm_atTop_iff_cobounded.2 h0).eventually_gt_atTop R
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := ((hfar.and h1).and self_mem_nhdsWithin).exists
    exact ⟨F z, hR _ hz1, z, ⟨hz2, hz3⟩, rfl⟩
  refine hS.subset_of_closure_inter_subset himopen hne ?_
  rintro w ⟨hw, hwS⟩
  have hsub' : closedBall (0 : ℂ) ε \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (closedBall_subset_ball hε1)
  have hcl : IsClosed (F '' (closedBall 0 ε \ {0})) :=
    isClosed_image_sdiff_zero (isCompact_closedBall 0 ε) (hFd.continuousOn.mono hsub') h0
  obtain ⟨z, hz, rfl⟩ : w ∈ F '' (closedBall 0 ε \ {0}) :=
    closure_minimal (image_mono (sdiff_subset_sdiff_left ball_subset_closedBall)) hcl hw
  refine ⟨z, ⟨?_, hz.2⟩, rfl⟩
  rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hlt | heq
  · exact mem_ball_zero_iff.2 hlt
  · exact absurd hwS (hSbd z heq)

/-- Taylor's formula at the origin with a bounded remainder of order two. -/
private lemma exists_bound_taylor_two {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖h z - h 0 - deriv h 0 * z‖ ≤ C * ‖z‖ ^ 2 := by
  have h1 : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hh
  have h2 : DifferentiableOn ℂ (dslope (dslope h 0) 0) (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 h1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (h2.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  refine ⟨C, (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num))), fun z hz ↦ ?_⟩
  have e1 := sub_smul_dslope h 0 z
  have e2 := sub_smul_dslope (dslope h 0) 0 z
  rw [dslope_same, sub_zero, smul_eq_mul] at e2
  rw [sub_zero, smul_eq_mul] at e1
  have e : h z - h 0 - deriv h 0 * z = z ^ 2 * dslope (dslope h 0) 0 z := by
    linear_combination -e1 - z * e2
  rw [e, norm_mul, norm_pow, mul_comm]
  gcongr
  exact hC z (mem_closedBall_zero_iff.2 hz)

/-- The values on the annulus `ε < ‖z‖ < 1` of an injective function `c / z + k z`, where
`k z = h₁ z + O(z²)`, lie in the ellipse `T (closedBall 0 M)`, `T u = u + μ ū`,
`μ = h₁ ε² / c̄`, `M = ‖c‖ / ε + 2 C ε²`. -/
private lemma image_annulus_subset_shear {c h1 μ : ℂ} {k : ℂ → ℂ} {C ε M : ℝ}
    (hkd : DifferentiableOn ℂ k (ball 0 1)) (hc : c ≠ 0)
    (hFinj : InjOn (fun z ↦ c / z + k z) (ball 0 1 \ {0}))
    (hC : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖k z - h1 * z‖ ≤ C * ‖z‖ ^ 2)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (hμ : μ = h1 * ε ^ 2 / (starRingEnd ℂ) c) (hμn : ‖μ‖ ≤ 1 / 2)
    (hM : M = ‖c‖ / ε + 2 * C * ε ^ 2) :
    (fun z ↦ c / z + k z) '' (ball 0 1 \ closedBall 0 ε) ⊆ shear μ '' closedBall 0 M := by
  set F : ℂ → ℂ := fun z ↦ c / z + k z
  have hε1 : ε < 1 := hε2.trans (by norm_num)
  -- the values of `F` on a small punctured disc fill the outside of the ellipse
  set S : Set ℂ := shear μ '' {u | M < ‖u‖}
  have hSpre : IsPreconnected S :=
    IsPreconnected.image
      (by
        have h : {u : ℂ | M < ‖u‖} = (closedBall 0 M)ᶜ := by
          ext u
          simp
        rw [h]
        exact TauCeti.isPreconnected_compl_closedBall (by simp) 0 M)
      _ (shear μ).continuous_of_finiteDimensional.continuousOn
  have hinv := shear_inverse (show ‖μ‖ < 1 by linarith)
  have hSfar : ∃ R : ℝ, ∀ w, R < ‖w‖ → w ∈ S := by
    refine ⟨2 * M, fun w hw ↦ ⟨_, ?_, hinv w⟩⟩
    have h2 : ‖w‖ ≤ (1 + ‖μ‖) *
        ‖(w - μ * (starRingEnd ℂ) w) / (1 - ‖μ‖ ^ 2 : ℝ)‖ := by
      conv_lhs => rw [← hinv w, shear_apply]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, RCLike.norm_conj]
      ring
    rw [mem_ofPred_eq]
    by_contra hcon
    rw [not_lt] at hcon
    have h3 : (1 + ‖μ‖) * ‖(w - μ * (starRingEnd ℂ) w) / (1 - ‖μ‖ ^ 2 : ℝ)‖ ≤ 2 * M :=
      mul_le_mul (by linarith) hcon (norm_nonneg _) zero_le_two
    linarith
  have hSbd : ∀ z : ℂ, ‖z‖ = ε → c / z + k z ∉ S := by
    rintro z hz ⟨u, hu, huz⟩
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hε)
    set r : ℂ := k z - h1 * z with hr
    have hrn : ‖r‖ ≤ C * ε ^ 2 := by
      have := hC z (hz.trans_le hε2.le)
      rwa [hz] at this
    have hT : shear μ (c / z) = c / z + h1 * z := by
      have hzz : z * (starRingEnd ℂ) z = (ε : ℂ) ^ 2 := by rw [Complex.mul_conj', hz]
      have hcz : (starRingEnd ℂ) z ≠ 0 := by simpa using hz0
      have hcc : (starRingEnd ℂ) c ≠ 0 := by simpa using hc
      rw [shear_apply, map_div₀, hμ]
      congr 1
      rw [← hzz]
      field_simp
    have hd : shear μ (u - c / z) = r := by
      rw [map_sub, huz, hT, hr]
      ring
    have h2 : (1 - ‖μ‖) * ‖u - c / z‖ ≤ ‖r‖ := by
      rw [← hd, shear_apply]
      refine le_trans (le_of_eq ?_) (norm_sub_le_norm_add _ _)
      rw [norm_mul, RCLike.norm_conj]
      ring
    have h3 : ‖u - c / z‖ ≤ 2 * C * ε ^ 2 := by
      have : (1 / 2) * ‖u - c / z‖ ≤ (1 - ‖μ‖) * ‖u - c / z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    have h4 : ‖u‖ ≤ M := by
      have := norm_le_norm_add_norm_sub' u (c / z)
      rw [norm_div, hz] at this
      linarith
    exact absurd h4 (not_le.2 hu)
  have hSsub := subset_image_punctured_ball hkd hc hFinj hε hε1 hSpre hSfar hSbd
  -- hence the values on the annulus are inside the ellipse
  set An : Set ℂ := ball 0 1 \ closedBall 0 ε
  have hAnsub : An ⊆ ball 0 1 \ {0} := fun z hz ↦
    ⟨hz.1, fun h0 ↦ hz.2 (by
      rw [mem_singleton_iff] at h0
      rw [h0]
      exact mem_closedBall_self hε.le)⟩
  have himg : F '' An ⊆ shear μ '' closedBall 0 M := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, ?_, hinv (F z)⟩
    rw [mem_closedBall_zero_iff]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨y, hy, hyz⟩ := hSsub ⟨_, hcon, hinv (F z)⟩
    have hy1 : y ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball hε1.le hy.1, hy.2⟩
    have : y = z := hFinj hy1 (hAnsub hz) hyz
    exact hz.2 (this ▸ ball_subset_closedBall hy.1)
  exact himg

/-- The derivative of `c / z + (h z - h 0)`. -/
private lemma hasDerivAt_pole_add {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    HasDerivAt (fun w ↦ c / w + (h w - h 0)) (-c / z ^ 2 + deriv h z) z := by
  have d1 : HasDerivAt (fun w ↦ c / w) (-c / z ^ 2) z := by
    refine ((hasDerivAt_inv hz0).const_mul c).congr_deriv ?_
    ring
  exact d1.add ((hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const _)

/-- The integral of `‖F'‖²` over the annulus `ε < ‖z‖ < 1`, `F z = c / z + h z - h 0`, is at
least `π ‖c‖² (ε⁻² - 1) + π ‖h' 0‖² (1 - ε²)`. -/
private lemma le_lintegral_annulus_sq_enorm_deriv {c : ℂ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (π * ‖c‖ ^ 2 * ((ε ^ 2)⁻¹ - 1) + π * ‖deriv h 0‖ ^ 2 * (1 - ε ^ 2))
      ≤ ∫⁻ z in ball 0 1 \ closedBall 0 ε, ‖deriv (fun z ↦ c / z + (h z - h 0)) z‖ₑ ^ 2 := by
  set h1 := deriv h 0
  set F : ℂ → ℂ := fun z ↦ c / z + (h z - h 0)
  set An : Set ℂ := ball 0 1 \ closedBall 0 ε
  have hAnm : MeasurableSet An := measurableSet_ball.diff measurableSet_closedBall
  have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  have hFderiv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → HasDerivAt F (-c / z ^ 2 + deriv h z) z :=
    fun z hz hz0 ↦ hasDerivAt_pole_add hh c hz hz0
  have hmeas : Measurable (An.indicator fun z ↦ ‖deriv F z‖ₑ ^ 2) :=
    ((measurable_deriv F).eNorm.pow_const 2).indicator hAnm
  rw [← lintegral_indicator hAnm, AnalysisToolkit.lintegral_eq_lintegral_circleMap 0 hmeas]
  set g : ℝ → ℝ := fun s ↦ s * (2 * π * (‖c‖ ^ 2 / s ^ 4 + ‖h1‖ ^ 2)) with hg
  set G : ℝ → ℝ := fun s ↦ -(π * ‖c‖ ^ 2) * (s ^ 2)⁻¹ + π * ‖h1‖ ^ 2 * s ^ 2 with hG
  have hpos : ∀ s ∈ uIcc ε 1, 0 < s := fun s hs ↦ by
    rw [uIcc_of_le hε1.le] at hs
    exact hε.trans_le hs.1
  have hgc : ContinuousOn g (uIcc ε 1) :=
    continuousOn_id.mul (continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_pow 4) fun s hs ↦ pow_ne_zero 4 (hpos s hs).ne').add continuousOn_const))
  have hFTC : ∫ s in ε..1, g s = G 1 - G ε := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
      hgc.intervalIntegrable
    have hs0 := (hpos s hs).ne'
    have d1 := ((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).const_mul (-(π * ‖c‖ ^ 2))
    have d2 := (hasDerivAt_pow 2 s).const_mul (π * ‖h1‖ ^ 2)
    refine (d1.add d2).congr_deriv ?_
    simp only [hg, Nat.cast_ofNat]
    field_simp
    ring
  have hval : ENNReal.ofReal (π * ‖c‖ ^ 2 * ((ε ^ 2)⁻¹ - 1) + π * ‖h1‖ ^ 2 * (1 - ε ^ 2))
      = ∫⁻ s in Ioo ε 1, ENNReal.ofReal (g s) := by
    have hgi : IntegrableOn g (Ioo ε 1) :=
      (hgc.intervalIntegrable.1).mono_set Ioo_subset_Ioc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hgi,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε1.le, hFTC]
    · congr 1
      simp only [hG]
      ring
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs ↦ ?_)
      have : 0 < s := hε.trans hs.1
      simp only [hg, Pi.zero_apply]
      positivity
  rw [hval]
  refine le_trans ?_ (lintegral_mono_set (show Ioo ε 1 ⊆ Ioi 0 from fun s hs ↦ hε.trans hs.1))
  refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := hε.trans hs.1
  have hmem (θ : ℝ) : circleMap 0 s θ ∈ An := by
    refine ⟨?_, fun hcon ↦ ?_⟩
    · rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hs0]
      exact hs.2
    · rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hs0] at hcon
      exact absurd hcon (not_le.2 hs.1)
  have hcont : Continuous fun θ ↦
      ‖-c / circleMap 0 s θ ^ 2 + deriv h (circleMap 0 s θ)‖ ^ 2 :=
    ((continuous_const.div ((continuous_circleMap 0 s).pow 2)
      fun θ ↦ pow_ne_zero 2 (circleMap_ne_center hs0.ne')).add
      (hh'.continuousOn.comp_continuous (continuous_circleMap 0 s)
        fun θ ↦ (hmem θ).1)).norm.pow 2
  have heq (θ : ℝ) : An.indicator (fun z ↦ ‖deriv F z‖ₑ ^ 2) (circleMap 0 s θ) =
      ENNReal.ofReal (‖-c / circleMap 0 s θ ^ 2 + deriv h (circleMap 0 s θ)‖ ^ 2) := by
    rw [indicator_of_mem (hmem θ),
      (hFderiv _ (hmem θ).1 (circleMap_ne_center hs0.ne')).deriv,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ ↦
      ‖-c / circleMap 0 s θ ^ 2 + deriv h (circleMap 0 s θ)‖ ^ 2)
      (hcont.integrableOn_Ioc) (ae_of_all _ fun θ ↦ sq_nonneg _),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← ENNReal.ofReal_mul hs0.le]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_integral_sq_circle hh' hs0 hs.2) hs0.le)

/-- **The area theorem**, for the first coefficient: if `c / z + h z` is injective in the punctured
disc then `|h' 0| ≤ |c|`. -/
theorem norm_deriv_le_of_injOn {c : ℂ} {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hc : c ≠ 0) (hinj : InjOn (fun z ↦ c / z + h z) (ball 0 1 \ {0})) : ‖deriv h 0‖ ≤ ‖c‖ := by
  set h1 := deriv h 0
  -- subtract the constant term
  set k : ℂ → ℂ := fun z ↦ h z - h 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := hh.sub_const _
  set F : ℂ → ℂ := fun z ↦ c / z + k z with hF
  have hFinj : InjOn F (ball 0 1 \ {0}) := fun x hx y hy hxy ↦
    hinj hx hy (by simp only [hF, hk] at hxy; linear_combination hxy)
  obtain ⟨C, hC0, hC⟩ := exists_bound_taylor_two hh
  replace hC : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖k z - h1 * z‖ ≤ C * ‖z‖ ^ 2 := hC
  have main : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖h1‖ ^ 2 * (1 - ε ^ 2) ≤ ‖c‖ ^ 2 + 4 * C * ‖c‖ * ε + 4 * C ^ 2 * ε ^ 2 * ε ^ 2 := by
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 2 ∧ ‖h1‖ * ε ^ 2 ≤ ‖c‖ / 2 := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and (eventually_lt_nhds (by norm_num)) ?_)
      have : Tendsto (fun ε : ℝ ↦ ‖h1‖ * ε ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).const_mul ‖h1‖).tendsto (0 : ℝ)
      exact this.eventually_le_const (half_pos (norm_pos_iff.2 hc))
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε ⟨hε2, hεμ⟩ (hε : 0 < ε)
    have hε1 : ε < 1 := hε2.trans (by norm_num)
    set μ : ℂ := h1 * ε ^ 2 / (starRingEnd ℂ) c with hμ
    have hμn : ‖μ‖ ≤ 1 / 2 := by
      rw [hμ, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le,
        RCLike.norm_conj, div_le_iff₀ (norm_pos_iff.2 hc)]
      linarith
    set M : ℝ := ‖c‖ / ε + 2 * C * ε ^ 2 with hM
    have hM0 : 0 ≤ M := by positivity
    set An : Set ℂ := ball 0 1 \ closedBall 0 ε
    have hAnsub : An ⊆ ball 0 1 \ {0} := fun z hz ↦
      ⟨hz.1, fun h0 ↦ hz.2 (by
        rw [mem_singleton_iff] at h0
        rw [h0]
        exact mem_closedBall_self hε.le)⟩
    have hAnm : MeasurableSet An := measurableSet_ball.diff measurableSet_closedBall
    have himg : F '' An ⊆ shear μ '' closedBall 0 M :=
      image_annulus_subset_shear hkd hc hFinj hC hε hε2 hμ hμn hM
    have hupper : ∫⁻ z in An, ‖deriv F z‖ₑ ^ 2 ≤ ENNReal.ofReal (π * M ^ 2) := by
      rw [← TauCeti.volume_image_eq_lintegral_enorm_deriv_sq (s := An)
        (fun z hz ↦ (hasDerivAt_pole_add hh c hz.1 (hAnsub hz).2).differentiableAt)
        hAnm.nullMeasurableSet (hFinj.mono hAnsub)]
      exact (measure_mono himg).trans (volume_shear_image_le (hμn.trans (by norm_num)) hM0)
    have hlower := le_lintegral_annulus_sq_enorm_deriv (c := c) hh hε hε1
    have hfin := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlower.trans hupper)
    have hMsq : M ^ 2 = ‖c‖ ^ 2 * (ε ^ 2)⁻¹ + 4 * C * ‖c‖ * ε + 4 * C ^ 2 * ε ^ 2 * ε ^ 2 := by
      rw [hM]
      field_simp
      ring
    have h5 : ‖c‖ ^ 2 * ((ε ^ 2)⁻¹ - 1) + ‖h1‖ ^ 2 * (1 - ε ^ 2) ≤ M ^ 2 := by
      refine le_of_mul_le_mul_left ?_ Real.pi_pos
      linear_combination hfin
    rw [hMsq] at h5
    linear_combination h5
  have hlim : ‖h1‖ ^ 2 * (1 - (0 : ℝ) ^ 2) ≤
      ‖c‖ ^ 2 + 4 * C * ‖c‖ * 0 + 4 * C ^ 2 * (0 : ℝ) ^ 2 * (0 : ℝ) ^ 2 :=
    le_of_tendsto_of_tendsto
      ((Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      ((Continuous.tendsto (by fun_prop) (0 : ℝ)).mono_left nhdsWithin_le_nhds) main
  norm_num at hlim
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hlim

/-- If `k² = (f z - f 0) / z` with `f` injective, then `‖k' 0‖ ≤ ‖k 0‖`: the area theorem for
`1 / φ`, where `φ z = z k (z²)` is the odd square root of `f (z²) - f 0`. -/
private lemma norm_deriv_sqrt_dslope_le {f k : ℂ → ℂ}
    (hinj : InjOn f (ball 0 1)) (hkd : DifferentiableOn ℂ k (ball 0 1))
    (hk2 : EqOn (fun z ↦ k z ^ 2) (dslope f 0) (ball 0 1)) (hkne : ∀ z ∈ ball (0 : ℂ) 1, k z ≠ 0) :
    ‖deriv k 0‖ ≤ ‖k 0‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 ≠ 0 := hkne 0 h0
  have hfg (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
    have := sub_smul_dslope f 0 z
    rwa [sub_zero, smul_eq_mul] at this
  have hsqmem : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  -- the odd square root of `f (z ^ 2) - f 0`
  set φ : ℂ → ℂ := fun z ↦ z * k (z ^ 2) with hφ
  have hφ2 : ∀ z ∈ ball (0 : ℂ) 1, φ z ^ 2 = f (z ^ 2) - f 0 := by
    intro z hz
    have := hk2 (hsqmem z hz)
    simp only at this
    rw [← hfg, ← this, hφ]
    ring
  have hφne : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, φ z ≠ 0 := fun z hz ↦
    mul_ne_zero hz.2 (hkne _ (hsqmem z hz.1))
  have hφinj : InjOn φ (ball 0 1 \ {0}) := by
    intro x hx y hy hxy
    have h1 : x ^ 2 = y ^ 2 := by
      refine hinj (hsqmem x hx.1) (hsqmem y hy.1) ?_
      have := congrArg (· ^ 2) hxy
      simp only [hφ2 x hx.1, hφ2 y hy.1] at this
      linear_combination this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact h
    · have h2 : φ x = -φ y := by simp only [hφ, h, neg_sq, neg_mul]
      rw [hxy, eq_neg_iff_add_eq_zero, add_self_eq_zero] at h2
      exact absurd h2 (hφne y hy)
  -- the area theorem for `1 / φ`
  set q : ℂ → ℂ := dslope k 0
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hkd
  have hkq (w : ℂ) : w * q w = k w - k 0 := by
    have := sub_smul_dslope k 0 w
    rwa [sub_zero, smul_eq_mul] at this
  have hsqd : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (ball 0 1) := differentiableOn_id.pow 2
  set H : ℂ → ℂ := fun z ↦ -(z * q (z ^ 2)) / (k (z ^ 2) * k 0) with hH
  have hHd : DifferentiableOn ℂ H (ball 0 1) :=
    ((differentiableOn_id.mul (hqd.comp hsqd hsqmem)).neg).div
      ((hkd.comp hsqd hsqmem).mul_const _) fun z hz ↦ mul_ne_zero (hkne _ (hsqmem z hz)) hk0
  have hHeq : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, (k 0)⁻¹ / z + H z = (φ z)⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hkz := hkne _ (hsqmem z hz.1)
    have h1 := hkq (z ^ 2)
    simp only [hH, hφ]
    field_simp
    linear_combination -h1
  have harea := norm_deriv_le_of_injOn hHd (inv_ne_zero hk0) (by
    intro x hx y hy hxy
    refine hφinj hx hy (inv_injective ?_)
    rw [← hHeq x hx, ← hHeq y hy]
    exact hxy)
  have hH' : deriv H 0 = -q 0 / k 0 ^ 2 := by
    have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
    have hq' := (hqd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.comp_of_eq 0 hsq
      (zero_pow two_ne_zero).symm
    have hk' := (hkd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.comp_of_eq 0 hsq
      (zero_pow two_ne_zero).symm
    have d := (((hasDerivAt_id (0 : ℂ)).mul hq').neg).div
      (hk'.mul_const (k 0)) (by simpa using hk0)
    refine (d.congr_deriv ?_).deriv
    simp only [Pi.neg_apply, Pi.mul_apply, Function.comp_apply, id_eq, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    field_simp
    ring
  have hq0 : q 0 = deriv k 0 := dslope_same k 0
  rw [hH', hq0, norm_div, norm_neg, norm_pow, norm_inv,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 hk0) 2)] at harea
  refine harea.trans_eq ?_
  rw [sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hk0)]

/-- **Bieberbach's theorem**: `|a₂| ≤ 2 |a₁|` for an injective holomorphic function. -/
theorem norm_iteratedDeriv_two_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) : ‖iteratedDeriv 2 f 0‖ ≤ 4 * ‖deriv f 0‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- `f z = f 0 + z g z`, and `g = k ^ 2`
  set g : ℂ → ℂ := dslope f 0
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hf
  have hfg (z : ℂ) : z * g z = f z - f 0 := by
    have := sub_smul_dslope f 0 z
    rwa [sub_zero, smul_eq_mul] at this
  have hg0 : g 0 = deriv f 0 := dslope_same f 0
  have ha1 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj h0
  have hgne : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
    intro z hz h
    by_cases hz0 : z = 0
    · rw [hz0, hg0] at h
      exact ha1 h
    · have h1 := hfg z
      rw [h, mul_zero, eq_comm, sub_eq_zero] at h1
      exact hz0 (hinj hz h0 h1)
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    (convex_ball 0 1).isSimplyConnected (nonempty_ball.2 one_pos)
  obtain ⟨k, hkd, hk2⟩ := (hsc.hasHolomorphicSquareRoots isOpen_ball).exists_differentiableOn_sq_eq
    hgd (fun ⟨z, hz, h⟩ ↦ hgne z hz h)
  have hkne : ∀ z ∈ ball (0 : ℂ) 1, k z ≠ 0 := fun z hz h ↦
    hgne z hz (by rw [← hk2 hz]; simp [h])
  have hkk := norm_deriv_sqrt_dslope_le hinj hkd hk2 hkne
  -- the second derivative
  have hg' : deriv g 0 = 2 * k 0 * deriv k 0 := by
    have d := (hkd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.pow 2
    have e : (fun z ↦ k z ^ 2) =ᶠ[𝓝 0] g := hk2.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
    rw [← e.deriv_eq]
    refine d.deriv.trans ?_
    push_cast
    ring
  have hf2 : iteratedDeriv 2 f 0 = 2 * deriv g 0 := by
    have e : deriv f =ᶠ[𝓝 0] fun z ↦ g z + z * deriv g z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      have d := ((hasDerivAt_id z).mul
        (hgd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_add (f 0)
      have efg : (fun w ↦ f 0 + w * g w) = f := funext fun w ↦ by rw [hfg]; ring
      rw [← efg]
      refine d.deriv.trans ?_
      simp
    have d := (hgd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.add
      ((hasDerivAt_id (0 : ℂ)).mul
        ((hgd.deriv isOpen_ball).differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt)
    rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq]
    refine d.deriv.trans ?_
    simp
    ring
  have hk1 : k 0 ^ 2 = deriv f 0 := by rw [← hg0, ← hk2 h0]
  rw [hf2, hg', ← hk1, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hkk (norm_nonneg (k 0))]

/-- **Koebe's one quarter theorem.** -/
theorem ball_subset_image {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) : ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha1 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj h0
  intro w hw
  by_contra hcon
  set W : ℂ := w - f 0 with hW
  have hWne : W ≠ 0 := sub_ne_zero.2 fun h ↦ hcon ⟨0, h0, h.symm⟩
  set u : ℂ → ℂ := fun z ↦ f z - f 0 with hu
  have huW : ∀ z ∈ ball (0 : ℂ) 1, 1 - u z / W ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hWne] at h
    simp only [hu, hW, sub_left_inj] at h
    exact hcon ⟨z, hz, h⟩
  have hud : DifferentiableOn ℂ u (ball 0 1) := hf.sub_const _
  set f1 : ℂ → ℂ := fun z ↦ u z / (1 - u z / W) with hf1
  have hf1d : DifferentiableOn ℂ f1 (ball 0 1) := hud.div ((hud.div_const W).const_sub 1) huW
  have hf1inj : InjOn f1 (ball 0 1) := by
    intro x hx y hy hxy
    have h1 := huW x hx
    have h2 := huW y hy
    simp only [hf1] at hxy
    rw [div_eq_div_iff h1 h2] at hxy
    have h3 : u x = u y := by linear_combination hxy
    exact hinj hx hy (by simpa only [hu, sub_left_inj] using h3)
  have hd1 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f1 (deriv f z / (1 - u z / W) ^ 2) z := by
    intro z hz
    have du : HasDerivAt u (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const _
    refine (du.div ((du.div_const W).const_sub 1) (huW z hz)).congr_deriv ?_
    ring
  have hu0 : u 0 = 0 := sub_self _
  have hf1' : deriv f1 0 = deriv f 0 := by simp [(hd1 0 h0).deriv, hu0]
  have hf1'' : iteratedDeriv 2 f1 0 = iteratedDeriv 2 f 0 + 2 * deriv f 0 ^ 2 / W := by
    have e : deriv f1 =ᶠ[𝓝 0] fun z ↦ deriv f z / (1 - u z / W) ^ 2 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hd1 z hz).deriv
    have du : HasDerivAt u (deriv f 0) 0 :=
      (hf.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.sub_const _
    have d2 := ((hf.deriv isOpen_ball).differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.div
      (((du.div_const W).const_sub 1).pow 2) (pow_ne_zero 2 (huW 0 h0))
    rw [iteratedDeriv_succ (f := f1), iteratedDeriv_succ (f := f), iteratedDeriv_one,
      iteratedDeriv_one, e.deriv_eq]
    refine d2.deriv.trans ?_
    simp only [Pi.pow_apply, hu0, zero_div, sub_zero]
    push_cast
    ring
  have b1 := norm_iteratedDeriv_two_le hf hinj
  have b2 := norm_iteratedDeriv_two_le hf1d hf1inj
  rw [hf1', hf1''] at b2
  have b3 : ‖2 * deriv f 0 ^ 2 / W‖ ≤ 8 * ‖deriv f 0‖ := by
    have := norm_le_norm_add_norm_sub' (2 * deriv f 0 ^ 2 / W)
      (iteratedDeriv 2 f 0 + 2 * deriv f 0 ^ 2 / W)
    rw [sub_add_cancel_right, norm_neg] at this
    linarith
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat,
    div_le_iff₀ (norm_pos_iff.2 hWne)] at b3
  have hwW : ‖W‖ < ‖deriv f 0‖ / 4 := by rwa [mem_ball_iff_norm] at hw
  have ha := norm_pos_iff.2 ha1
  nlinarith

/-- The automorphism of the disc that takes `0` to `z`. -/
private def moebiusAt (z ζ : ℂ) : ℂ := (ζ + z) / (1 + (starRingEnd ℂ) z * ζ)

private lemma moebiusAt_zero (z : ℂ) : moebiusAt z 0 = z := by simp [moebiusAt]

private lemma moebiusAt_eq (z : ℂ) :
    moebiusAt z = fun ζ ↦ (ζ - -z) / (1 - (starRingEnd ℂ) (-z) * ζ) := by
  funext ζ
  simp [moebiusAt]

private lemma moebiusAt_den {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ < 1) :
    1 + (starRingEnd ℂ) z * ζ ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) z * ζ‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  have h2 : ‖z‖ * ‖ζ‖ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) hζ.le
  linarith

private lemma hasDerivAt_moebiusAt {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ < 1) :
    HasDerivAt (moebiusAt z)
      ((1 - (‖z‖ : ℂ) ^ 2) / (1 + (starRingEnd ℂ) z * ζ) ^ 2) ζ := by
  have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z) ζ (by
    simpa using moebiusAt_den hz hζ)
  rw [moebiusAt_eq]
  refine h.congr_deriv ?_
  rw [map_neg, neg_mul_neg, neg_mul, sub_neg_eq_add, Complex.conj_mul']

private lemma mapsTo_moebiusAt {z : ℂ} (hz : ‖z‖ < 1) :
    MapsTo (moebiusAt z) (ball 0 1) (ball 0 1) := by
  rw [moebiusAt_eq]
  exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by rwa [norm_neg])

private lemma injOn_moebiusAt {z : ℂ} (hz : ‖z‖ < 1) : InjOn (moebiusAt z) (ball 0 1) := by
  intro x hx y hy hxy
  rw [mem_ball_zero_iff] at hx hy
  rw [moebiusAt, moebiusAt, div_eq_div_iff (moebiusAt_den hz hx) (moebiusAt_den hz hy)] at hxy
  have h1 : (x - y) * (1 - (‖z‖ : ℂ) ^ 2) = 0 := by
    rw [← Complex.conj_mul']
    linear_combination hxy
  have h2 : (1 - (‖z‖ : ℂ) ^ 2) ≠ 0 := by
    have h3 : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.2 h3).ne'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- The composition of an injective holomorphic function with `moebiusAt z`: it is again
injective and holomorphic, and these are its first two derivatives at the origin. -/
private lemma comp_moebiusAt {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableOn ℂ (f ∘ moebiusAt z) (ball 0 1) ∧ InjOn (f ∘ moebiusAt z) (ball 0 1) ∧
      deriv (f ∘ moebiusAt z) 0 = (1 - (‖z‖ : ℂ) ^ 2) * deriv f z ∧
      iteratedDeriv 2 (f ∘ moebiusAt z) 0 = (1 - (‖z‖ : ℂ) ^ 2) *
        ((1 - (‖z‖ : ℂ) ^ 2) * deriv (deriv f) z - 2 * (starRingEnd ℂ) z * deriv f z) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hmd : DifferentiableOn ℂ (moebiusAt z) (ball 0 1) := fun ζ hζ ↦
    (hasDerivAt_moebiusAt hz (mem_ball_zero_iff.1 hζ)).differentiableAt.differentiableWithinAt
  have hd1 : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt (f ∘ moebiusAt z) (deriv f (moebiusAt z ζ) *
      ((1 - (‖z‖ : ℂ) ^ 2) / (1 + (starRingEnd ℂ) z * ζ) ^ 2)) ζ := fun ζ hζ ↦
    (hf.differentiableAt (isOpen_ball.mem_nhds (mapsTo_moebiusAt hz hζ))).hasDerivAt.comp ζ
      (hasDerivAt_moebiusAt hz (mem_ball_zero_iff.1 hζ))
  refine ⟨hf.comp hmd (mapsTo_moebiusAt hz),
    hinj.comp (injOn_moebiusAt hz) (mapsTo_moebiusAt hz), ?_, ?_⟩
  · rw [(hd1 0 (mem_ball_self one_pos)).deriv, moebiusAt_zero, mul_zero, add_zero, one_pow,
      div_one, mul_comm]
  · have e : deriv (f ∘ moebiusAt z) =ᶠ[𝓝 0] fun ζ ↦ deriv f (moebiusAt z ζ) *
        ((1 - (‖z‖ : ℂ) ^ 2) / (1 + (starRingEnd ℂ) z * ζ) ^ 2) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ using (hd1 ζ hζ).deriv
    have d1 : HasDerivAt (fun ζ ↦ deriv f (moebiusAt z ζ))
        (deriv (deriv f) z * (1 - (‖z‖ : ℂ) ^ 2)) 0 := by
      have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
      have d0 : HasDerivAt (deriv f) (deriv (deriv f) z) (moebiusAt z 0) := by
        rw [moebiusAt_zero]
        exact ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
      refine (d0.comp 0 (hasDerivAt_moebiusAt hz h0)).congr_deriv ?_
      simp
    have d2 : HasDerivAt (fun ζ ↦ (1 - (‖z‖ : ℂ) ^ 2) / (1 + (starRingEnd ℂ) z * ζ) ^ 2)
        (-(1 - (‖z‖ : ℂ) ^ 2) * (2 * (starRingEnd ℂ) z)) 0 := by
      have d3 := (((hasDerivAt_id (0 : ℂ)).const_mul ((starRingEnd ℂ) z)).const_add 1).pow 2
      refine ((hasDerivAt_const (0 : ℂ) (1 - (‖z‖ : ℂ) ^ 2)).div d3 (by simp)).congr_deriv ?_
      simp only [Pi.pow_apply, id_eq, mul_zero, add_zero, one_pow]
      push_cast
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, e.deriv_eq]
    refine (d1.mul d2).deriv.trans ?_
    rw [moebiusAt_zero, mul_zero, add_zero]
    ring

/-- Koebe's theorem at an arbitrary point of the disc. -/
theorem ball_subset_image_of_mem {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ball (f z) ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ / 4) ⊆ f '' ball 0 1 := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨hFd, hFinj, hF', -⟩ := comp_moebiusAt hf hinj hz'
  have h := ball_subset_image hFd hFinj
  have h1 : ‖(1 - (‖z‖ : ℂ) ^ 2)‖ = 1 - ‖z‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz'.le))]
  rw [hF', norm_mul, h1, Function.comp_apply, moebiusAt_zero] at h
  refine h.trans ?_
  rw [image_comp]
  exact image_mono (mapsTo_moebiusAt hz').image_subset

/-- Bieberbach's bound at the point `t u`: it bounds the radial derivative of `log ‖f'‖`. -/
private lemma re_deriv2_div_deriv_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (1 - t ^ 2) * (deriv (deriv f) (t * u) * u / deriv f (t * u)).re - 2 * t ≤ 4 := by
  have hnorm : ‖(t : ℂ) * u‖ = t := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have htu : ‖(t : ℂ) * u‖ < 1 := by rwa [hnorm]
  set v : ℝ → ℂ := fun t ↦ deriv f (t * u)
  change (1 - t ^ 2) * (deriv (deriv f) (t * u) * u / v t).re - 2 * t ≤ 4
  obtain ⟨hFd, hFinj, hF', hF''⟩ := comp_moebiusAt hf hinj htu
  have hb := norm_iteratedDeriv_two_le hFd hFinj
  rw [hF', hF'', norm_mul, norm_mul (1 - (‖(t : ℂ) * u‖ : ℂ) ^ 2),
    mul_left_comm (4 : ℝ)] at hb
  have h1 : 0 < 1 - t ^ 2 := by
    have := pow_lt_one₀ ht ht1 two_ne_zero
    linarith
  have h2 : 0 < ‖(1 - (‖(t : ℂ) * u‖ : ℂ) ^ 2)‖ := by
    rw [hnorm, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real]
    exact norm_pos_iff.2 h1.ne'
  have hb' := le_of_mul_le_mul_left hb h2
  rw [hnorm] at hb'
  set w : ℂ := deriv (deriv f) (t * u) * u / v t with hw
  have huu : (starRingEnd ℂ) u * u = 1 := by rw [Complex.conj_mul', hu]; simp
  have hvt : v t ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj
    (mem_ball_zero_iff.2 htu)
  have hkey : ‖(1 - (t : ℂ) ^ 2) * w - 2 * t‖ ≤ 4 := by
    have e : ((1 - (t : ℂ) ^ 2) * deriv (deriv f) (t * u)
        - 2 * (starRingEnd ℂ) (t * u) * deriv f (t * u)) * u =
        ((1 - (t : ℂ) ^ 2) * w - 2 * t) * v t := by
      have hwv : w * v t = deriv (deriv f) (t * u) * u := div_mul_cancel₀ _ hvt
      have hvv : deriv f (t * u) = v t := rfl
      rw [map_mul, Complex.conj_ofReal, hvv]
      linear_combination (-(1 - (t : ℂ) ^ 2)) * hwv - 2 * (t : ℂ) * v t * huu
    have := congrArg norm e
    rw [norm_mul, hu, mul_one, norm_mul] at this
    rw [this] at hb'
    exact le_of_mul_le_mul_right hb' (norm_pos_iff.2 hvt)
  change (1 - t ^ 2) * w.re - 2 * t ≤ 4
  refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans hkey)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul (2 : ℝ), Complex.sub_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]

/-- The distortion bound `‖f' z‖ ≤ ‖f' 0‖ (1 + ‖z‖) / (1 - ‖z‖) ^ 3`, along a radius. -/
private lemma norm_deriv_le_distortion {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {u : ℂ} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ‖deriv f (s * u)‖ ≤ ‖deriv f 0‖ * ((1 + s) / (1 - s) ^ 3) := by
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖(t : ℂ) * u‖ = t := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have hmem (t : ℝ) (ht : t ∈ Icc 0 s) : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm t ht.1]
    exact ht.2.trans_lt hs1
  have hne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hz
  set v : ℝ → ℂ := fun t ↦ deriv f (t * u) with hv
  have hdv (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt v (deriv (deriv f) (t * u) * u) t := by
    have d1 := ((hf.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    have d2 : HasDerivAt (fun w : ℂ ↦ w * u) u (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const u
    exact (d1.comp (t : ℂ) d2).comp_ofReal
  set L : ℝ → ℝ := fun t ↦
    Real.log (‖v t‖ ^ 2) / 2 - Real.log (1 + t) + 3 * Real.log (1 - t) with hL
  have hvne (t : ℝ) (ht : t ∈ Icc 0 s) : ‖v t‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hne _ (hmem t ht)))
  have hdL (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt L
      ((deriv (deriv f) (t * u) * u / v t).re - (1 + t)⁻¹ - 3 * (1 - t)⁻¹) t := by
    have h1 : (1 + t) ≠ 0 := by linarith [ht.1]
    have h2 : (1 - t) ≠ 0 := by linarith [ht.2]
    have d1 := (((hdv t ht).norm_sq.log (hvne t ht)).div_const 2)
    have d2 := ((hasDerivAt_id t).const_add 1).log h1
    have d3 := (((hasDerivAt_id t).const_sub 1).log h2).const_mul 3
    refine ((d1.sub d2).add d3).congr_deriv ?_
    have e : inner ℝ (v t) (deriv (deriv f) (t * u) * u) / ‖v t‖ ^ 2 =
        (deriv (deriv f) (t * u) * u / v t).re := by
      rw [Complex.inner, Complex.sq_norm, Complex.div_re, ← add_div, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [← e]
    simp only [id_eq]
    ring
  have hL' (t : ℝ) (ht : t ∈ Icc 0 s) :
      (deriv (deriv f) (t * u) * u / v t).re - (1 + t)⁻¹ - 3 * (1 - t)⁻¹ ≤ 0 := by
    have ht1 : t < 1 := ht.2.trans_lt hs1
    have h1 : 0 < 1 - t ^ 2 := by
      have := pow_lt_one₀ ht.1 ht1 two_ne_zero
      linarith
    have h3 : (1 + t) ≠ 0 := by linarith [ht.1]
    have h4 : (1 - t) ≠ 0 := by linarith
    have e : (1 + t)⁻¹ + 3 * (1 - t)⁻¹ = (4 + 2 * t) / (1 - t ^ 2) := by
      rw [eq_div_iff h1.ne']
      field_simp
      ring
    have : (deriv (deriv f) (t * u) * u / v t).re ≤ (4 + 2 * t) / (1 - t ^ 2) := by
      rw [le_div_iff₀ h1]
      linarith [re_deriv2_div_deriv_le hf hinj hu ht.1 ht1]
    linarith
  have hanti : AntitoneOn L (Icc 0 s) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s)
      (fun t ht ↦ (hdL t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdL t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hL' t (interior_subset ht))
  have h := hanti (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
  have h0 : v 0 = deriv f 0 := by simp [hv]
  simp only [hL, add_zero, Real.log_one, sub_zero, mul_zero, Real.log_pow, Nat.cast_ofNat,
    h0] at h
  have hvs : 0 < ‖v s‖ := norm_pos_iff.2 (hne _ (hmem s (right_mem_Icc.2 hs)))
  have hd0 : 0 < ‖deriv f 0‖ := norm_pos_iff.2 (hne 0 (mem_ball_self one_pos))
  have h1s : 0 < 1 + s := by linarith
  have : 0 < 1 - s := by linarith
  have hpos : 0 < ‖deriv f 0‖ * ((1 + s) / (1 - s) ^ 3) := by positivity
  refine (Real.log_le_log_iff hvs hpos).1 ?_
  rw [Real.log_mul hd0.ne' (by positivity), Real.log_div h1s.ne' (by positivity), Real.log_pow]
  push_cast
  linarith

/-- **The growth theorem.** -/
theorem norm_sub_le_growth {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ ‖deriv f 0‖ * ‖z‖ / (1 - ‖z‖) ^ 2 := by
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  set r : ℝ := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz0
  set u : ℂ := z / r with hu
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← hr, div_self hr0.ne']
  have hru : (r : ℂ) * u = z := mul_div_cancel₀ z hrne
  have hmem (t : ℝ) (ht : t ∈ Icc 0 r) : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hr1
  have hd (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt (fun x : ℝ ↦ f (x * u) - f 0) (deriv f (t * u) * u) t := by
    have d1 := (hf.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    have d2 : HasDerivAt (fun w : ℂ ↦ w * u) u (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const u
    exact ((d1.comp (t : ℂ) d2).comp_ofReal).sub_const _
  have hB (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt (fun x : ℝ ↦ ‖deriv f 0‖ * (x / (1 - x) ^ 2))
      (‖deriv f 0‖ * ((1 + t) / (1 - t) ^ 3)) t := by
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have d := (hasDerivAt_id t).div (((hasDerivAt_id t).const_sub 1).pow 2) (pow_ne_zero 2 h1)
    refine (d.const_mul ‖deriv f 0‖).congr_deriv ?_
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]
    field_simp
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun x : ℝ ↦ f (x * u) - f 0) (f' := fun t ↦ deriv f (t * u) * u) (a := 0) (b := r)
    (B := fun x : ℝ ↦ ‖deriv f 0‖ * (x / (1 - x) ^ 2))
    (B' := fun t ↦ ‖deriv f 0‖ * ((1 + t) / (1 - t) ^ 3))
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_mul, hu1, mul_one]
      exact norm_deriv_le_distortion hf hinj hu1 ht.1 (ht.2.trans hr1))
    (right_mem_Icc.2 hr0.le)
  rw [hru] at h
  rwa [mul_div_assoc]

end PolyaTchebotarev
