/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.Dirichlet
public import PolyaTchebotarev.Gluing.FoldSolution
public import PolyaTchebotarev.Gluing.LinearProblem

/-!
# A maximum principle for functions invariant under a fold

`IsFold.re_le_of_frontier`: let `F = polarMap z₀ a` have finite Dirichlet integral and boundary
values invariant under `σ`, and let `U` be an open subset of the disc, away from the pole and from
the origin, that meets the circle in a set invariant under `σ`. If `Re F < t` on the part of the
boundary of `U` that is in the open disc, then `Re F ≤ t` in `U`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {σ : ℝ → ℝ} {L : ℝ≥0}

/-! ### The truncation function -/

/-- The derivative of the truncation function. -/
private def chi' (s : ℝ) : ℝ := 1 - ((1 + max s 0)⁻¹) ^ 2

/-- A `C¹` function that vanishes on `(-∞, 0]`, is increasing after `0` and is `1`-Lipschitz. -/
private def chi (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, chi' u

/-- `chi'` is continuous. -/
private lemma continuous_chi' : Continuous chi' := by
  unfold chi'
  refine continuous_const.sub ((Continuous.inv₀ (by fun_prop) fun s ↦ ?_).pow 2)
  have := le_max_right s 0
  positivity

/-- `chi'` takes values in `[0, 1]`. -/
private lemma chi'_mem (s : ℝ) : chi' s ∈ Icc (0 : ℝ) 1 := by
  have h1 : 1 ≤ 1 + max s 0 := le_add_of_nonneg_right (le_max_right _ _)
  have h2 : (1 + max s 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : 0 ≤ (1 + max s 0)⁻¹ := inv_nonneg.2 (zero_le_one.trans h1)
  exact ⟨sub_nonneg.2 (pow_le_one₀ h3 h2), sub_le_self _ (sq_nonneg _)⟩

/-- `chi'` is positive on the positive numbers. -/
private lemma chi'_pos {s : ℝ} (hs : 0 < s) : 0 < chi' s := by
  have h1 : 1 < 1 + max s 0 := by
    rw [max_eq_left hs.le]
    linarith
  exact sub_pos.2 (pow_lt_one₀ (inv_nonneg.2 (zero_le_one.trans h1.le))
    (inv_lt_one_of_one_lt₀ h1) two_ne_zero)

/-- The derivative of `chi`. -/
private lemma hasDerivAt_chi (s : ℝ) : HasDerivAt chi (chi' s) s :=
  continuous_chi'.integral_hasStrictDerivAt 0 s |>.hasDerivAt

/-- `chi` is of class `C¹`. -/
private lemma contDiff_chi : ContDiff ℝ 1 chi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_chi s).differentiableAt, ?_⟩
  rw [show deriv chi = chi' from funext fun s ↦ (hasDerivAt_chi s).deriv]
  exact continuous_chi'

/-- `chi` vanishes on `(-∞, 0]`. -/
private lemma chi_of_nonpos {s : ℝ} (hs : s ≤ 0) : chi s = 0 := by
  rw [chi, intervalIntegral.integral_congr (g := fun _ ↦ 0), intervalIntegral.integral_zero]
  intro u hu
  rw [uIcc_of_ge hs] at hu
  simp [chi', max_eq_right hu.2]

/-- `chi` is `1`-Lipschitz. -/
private lemma abs_chi_sub_le (s s' : ℝ) : |chi s - chi s'| ≤ |s - s'| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := chi') (C := 1) (a := s')
    (b := s) fun u _ ↦ by
      rw [Real.norm_of_nonneg (chi'_mem u).1]
      exact (chi'_mem u).2
  rwa [one_mul, ← intervalIntegral.integral_interval_sub_left
    (continuous_chi'.intervalIntegrable 0 s) (continuous_chi'.intervalIntegrable 0 s'),
    Real.norm_eq_abs] at h

/-- `|chi s| ≤ |s|`. -/
private lemma abs_chi_le (s : ℝ) : |chi s| ≤ |s| := by
  simpa [chi_of_nonpos le_rfl] using abs_chi_sub_le s 0

/-! ### The truncated function -/

/-- The function `χ (Re G - t)` in `U`, extended by `0`. -/
private def cut (G : ℂ → ℂ) (t : ℝ) (U : Set ℂ) (z : ℂ) : ℝ :=
  U.indicator (fun z ↦ chi ((G z).re - t)) z

/-- The truncated function is of class `C¹` in the disc. -/
private lemma contDiffOn_cut {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U) (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) :
    ContDiffOn ℝ 1 (cut G t U) (ball 0 1) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hzU : z ∈ closure U
  swap
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzU] with y hy
    exact indicator_of_notMem (fun h ↦ hy (subset_closure h)) _
  have hne : z ≠ z₀ := fun h ↦ hz₀ (h ▸ hzU)
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hGz : ContDiffAt ℝ 1 G z :=
    (((hG.analyticOnNhd hopen) z ⟨hz, hne⟩).contDiffAt).restrict_scalars ℝ
  have hc : ContDiffAt ℝ 1 (fun y ↦ chi ((G y).re - t)) z :=
    contDiff_chi.contDiffAt.comp z
      ((reCLM.contDiff.contDiffAt.comp z hGz).sub contDiffAt_const)
  by_cases hzU' : z ∈ U
  · refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hzU'] with y hy
    exact indicator_of_mem hy _
  have hlt : (G z).re < t := hfr z ⟨by rw [hU.frontier_eq]; exact ⟨hzU, hzU'⟩, hz⟩
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun y ↦ (G y).re) z :=
    continuous_re.continuousAt.comp hGz.continuousAt
  filter_upwards [hcont.eventually_lt_const hlt] with y hy
  by_cases hyU : y ∈ U
  · rw [cut, indicator_of_mem hyU, chi_of_nonpos (by linarith)]
  · exact indicator_of_notMem hyU _

/-- The chain rule for `G (e^{iζ})`. -/
private lemma hasDerivAt_comp_cexp {G : ℂ → ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) {ζ : ℂ}
    (hζ : cexp (ζ * I) ∈ ball (0 : ℂ) 1 \ {z₀}) :
    HasDerivAt (fun ζ ↦ G (cexp (ζ * I))) (deriv G (cexp (ζ * I)) * (cexp (ζ * I) * I)) ζ := by
  have hexp : HasDerivAt (fun ζ : ℂ ↦ cexp (ζ * I)) (cexp (ζ * I) * I) ζ := by
    simpa using! ((hasDerivAt_id ζ).mul_const I).cexp
  exact HasDerivAt.comp (h₂ := G) ζ (hG.differentiableAt
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hζ)).hasDerivAt hexp

/-- The gradient of `χ (Re G (e^{iζ}) - t)`. -/
private lemma gradC_cut {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) {ζ : ℂ} (h1 : ‖cexp (ζ * I)‖ < 1)
    (hne : cexp (ζ * I) ≠ z₀) :
    gradC (fun ζ ↦ cut G t U (cexp (ζ * I))) ζ =
      ofReal (U.indicator (fun z ↦ chi' ((G z).re - t)) (cexp (ζ * I))) * I *
        (starRingEnd ℂ) (deriv (fun ζ ↦ G (cexp (ζ * I))) ζ) := by
  set z := cexp (ζ * I)
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
  have hexp : HasDerivAt (fun ζ : ℂ ↦ cexp (ζ * I)) (z * I) ζ := by
    simpa using ((hasDerivAt_id ζ).mul_const I).cexp
  have hH : HasDerivAt (fun ζ ↦ G (cexp (ζ * I))) (deriv G z * (z * I)) ζ :=
    hasDerivAt_comp_cexp hG ⟨hzb, hne⟩
  by_cases hzU : z ∈ U
  · have heq : (fun ζ ↦ cut G t U (cexp (ζ * I))) =ᶠ[𝓝 ζ]
        fun ζ ↦ chi ((G (cexp (ζ * I))).re - t) := by
      filter_upwards [hexp.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)] with y hy
      exact indicator_of_mem (show cexp (y * I) ∈ U from hy) _
    have hd := (hasDerivAt_chi ((G z).re - t)).comp_hasFDerivAt ζ
      ((reCLM.hasFDerivAt.comp ζ (hH.complexToReal_fderiv)).sub_const t)
    have e : ∀ v : ℂ, fderiv ℝ (fun ζ ↦ cut G t U (cexp (ζ * I))) ζ v =
        chi' ((G z).re - t) * (deriv G z * (z * I) * v).re := fun v ↦ by
      rw [heq.fderiv_eq]
      exact congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T v) hd.fderiv
    rw [gradC, e, e, indicator_of_mem hzU, hH.deriv]
    apply Complex.ext <;> simp [mul_re, mul_im] <;> ring
  · have h0 : (fun ζ ↦ cut G t U (cexp (ζ * I))) =ᶠ[𝓝 ζ] fun _ ↦ 0 := by
      by_cases hcl : z ∈ closure U
      · have hlt : (G z).re < t := hfr z ⟨by rw [hU.frontier_eq]; exact ⟨hcl, hzU⟩, hzb⟩
        have hcont : ContinuousAt (fun ζ ↦ (G (cexp (ζ * I))).re) ζ :=
          continuous_re.continuousAt.comp hH.continuousAt
        filter_upwards [hcont.eventually_lt_const hlt] with y hy
        by_cases hyU : cexp (y * I) ∈ U
        · rw [cut, indicator_of_mem hyU, chi_of_nonpos (by linarith)]
        · exact indicator_of_notMem hyU _
      · filter_upwards [hexp.continuousAt.preimage_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hcl)] with y hy
        exact indicator_of_notMem
          (show cexp (y * I) ∉ U from fun h ↦ hy (subset_closure h)) _
    rw [gradC, h0.fderiv_eq, indicator_of_notMem hzU]
    simp

/-! ### The Dirichlet integral -/

/-- The area formula for `ζ ↦ e^{iζ}` in a period. -/
private lemma lintegral_exp_rect_le (η Y : ℝ) (Q : ℂ → ℝ≥0∞) :
    ∫⁻ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y, ‖cexp (ζ * I)‖ₑ ^ 2 * Q (cexp (ζ * I)) ≤
      ∫⁻ z, Q z := by
  set R : Set ℂ := Ioc 0 (2 * π) ×ℂ Ioc η Y
  set f : ℂ → ℂ := fun ζ ↦ cexp (ζ * I)
  set f' : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦
    (ContinuousLinearMap.toSpanSingleton ℂ (cexp (ζ * I) * I)).restrictScalars ℝ
  have hRm : MeasurableSet R :=
    (measurableSet_Ioc.preimage measurable_re).inter (measurableSet_Ioc.preimage measurable_im)
  have hf' : ∀ ζ ∈ R, HasFDerivWithinAt f (f' ζ) R ζ := by
    intro ζ _
    have h : HasDerivAt f (cexp (ζ * I) * I) ζ := by
      simpa using! ((hasDerivAt_id ζ).mul_const I).cexp
    exact (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn f R := by
    intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hxy
    have h1 : x = y + n * (2 * π : ℝ) := by
      refine mul_right_cancel₀ I_ne_zero (hn.trans ?_)
      push_cast
      ring
    have h2 : x.re = y.re + n * (2 * π) := by
      have := congrArg re h1
      simpa using this
    have hx1 := (show x.re ∈ Ioc 0 (2 * π) from hx.1)
    have hy1 := (show y.re ∈ Ioc 0 (2 * π) from hy.1)
    have h3 : (n : ℝ) < 1 := by
      refine lt_of_mul_lt_mul_right ?_ Real.two_pi_pos.le
      linarith [hx1.2, hy1.1]
    have h4 : (-1 : ℝ) < n := by
      refine lt_of_mul_lt_mul_right ?_ Real.two_pi_pos.le
      linarith [hx1.1, hy1.2]
    have h5 : n = 0 := by
      have h6 : n < 1 := by exact_mod_cast h3
      have h7 : -1 < n := by exact_mod_cast h4
      omega
    simpa [h5] using h1
  have hdet : ∀ ζ, ENNReal.ofReal |(f' ζ).det| = ‖cexp (ζ * I)‖ₑ ^ 2 := by
    intro ζ
    have h1 : (f' ζ).det = normSq (cexp (ζ * I) * I) := by
      change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ
        (cexp (ζ * I) * I) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
      rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
      congr 1
      have e : (ContinuousLinearMap.toSpanSingleton ℂ (cexp (ζ * I) * I) : ℂ →ₗ[ℂ] ℂ) =
          (cexp (ζ * I) * I) • LinearMap.id := by
        ext
        simp
      rw [e, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
    rw [h1, abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq, norm_mul, norm_I, mul_one,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hRm hf' hinj Q
  simp_rw [hdet] at key
  exact key.symm.trans_le (setLIntegral_le_lintegral _ _)

/-! ### The truncations on the circles -/

/-- The truncated function on the circles tends in `L²` to its boundary values. -/
private lemma tendsto_lintegral_cut_sub {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (β : ℂ) (t : ℝ) {U : Set ℂ} (hU : IsOpen U) {A : Set ℝ}
    (hA : MeasurableSet A) (hAU : ∀ᵐ θ : ℝ, ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ * cis θ ∈ U ↔ θ ∈ A)
    {ρ : ℕ → ℝ} (hρ : ∀ j, ‖z₀‖ < ρ j ∧ ρ j < 1) (hρ1 : Tendsto ρ atTop (𝓝 1))
    (hf : MemLp (fun θ ↦ chi ((β * w θ).re - t)) 2 (volume.restrict (Ioc 0 (2 * π)))) :
    Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖cut (fun z ↦ β * polarMap z₀ a z) t U (ρ j * cis θ) -
      A.indicator (fun θ ↦ chi ((β * w θ).re - t)) θ‖ₑ ^ 2) atTop (𝓝 0) := by
  set μ := volume.restrict (Ioc 0 (2 * π))
  set f : ℝ → ℝ := fun θ ↦ chi ((β * w θ).re - t)
  set E : ℕ → ℝ → ℝ := fun j θ ↦ ({θ : ℝ | ρ j * cis θ ∈ U}.indicator 1 θ - A.indicator 1 θ) * f θ
  have hUj : ∀ j, MeasurableSet {θ : ℝ | ρ j * cis θ ∈ U} := fun j ↦
    (hU.preimage (by unfold cis; fun_prop)).measurableSet
  have hEm : ∀ j, AEMeasurable (fun θ ↦ ‖E j θ‖ₑ ^ 2) μ := fun j ↦
    (((measurable_one.indicator (hUj j)).sub
      (measurable_one.indicator hA)).aemeasurable.mul hf.aemeasurable).eNorm.pow_const 2
  have hE : Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖E j θ‖ₑ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun j θ ↦ ‖E j θ‖ₑ ^ 2) (f := fun _ ↦ 0) (fun θ ↦ ‖f θ‖ₑ ^ 2) hEm
      (fun j ↦ ae_of_all _ fun θ ↦ by
        refine pow_le_pow_left (eNorm_le_iff_norm_le.2 ?_) 2
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases h1 : ρ j * cis θ ∈ U <;> by_cases h2 : θ ∈ A <;> simp [h1, h2])
      (by
        have h2 := (hf.integrable_norm_pow two_ne_zero).hasFiniteIntegral
        refine ne_of_lt ((lintegral_congr fun θ ↦ ?_).trans_lt h2)
        rw [eNorm_pow, eNorm_norm])
      (by
        filter_upwards [ae_restrict_of_ae hAU] with θ hθ
        have hρ' : Tendsto ρ atTop (𝓝[<] 1) :=
          tendsto_nhdsWithin_iff.2 ⟨hρ1, Eventually.of_forall fun j ↦ (hρ j).2⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hρ'.eventually hθ] with j hj
        have h0 : E j θ = 0 := by
          by_cases h2 : θ ∈ A
          · simp [E, h2, hj.2 h2]
          · have h1 : ρ j * cis θ ∉ U := fun h ↦ h2 (hj.1 h)
            simp [E, h1, h2]
        simp [h0])
    rwa [lintegral_zero] at h
  have hF := hs.tendsto_lintegral_circle_sub hρ hρ1
  have hle : ∀ j θ, ‖cut (fun z ↦ β * polarMap z₀ a z) t U (ρ j * cis θ) - A.indicator f θ‖ₑ ^ 2
      ≤ 2 * (‖β‖ₑ ^ 2 * ‖polarMap z₀ a (ρ j * cis θ) - w θ‖ₑ ^ 2 + ‖E j θ‖ₑ ^ 2) := by
    intro j θ
    set z : ℂ := ρ j * cis θ with hz
    set d := U.indicator (fun z ↦ chi ((β * polarMap z₀ a z).re - t) - f θ) z
    have e : cut (fun z ↦ β * polarMap z₀ a z) t U z - A.indicator f θ = d + E j θ := by
      by_cases h1 : z ∈ U <;> by_cases h2 : θ ∈ A <;>
        simp [cut, d, E, ← hz, h1, h2]
    have hdle : ‖d‖ₑ ≤ ‖β‖ₑ * ‖polarMap z₀ a z - w θ‖ₑ := by
      rw [← eNorm_mul, eNorm_le_iff_norm_le, mul_sub]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      refine (abs_chi_sub_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← sub_re]
      exact abs_re_le_norm _
    rw [e]
    refine (pow_le_pow_left (eNorm_add_le _ _) 2).trans ((ennreal_add_sq_le _ _).trans ?_)
    rw [← mul_pow ‖β‖ₑ]
    gcongr
  have hFm : ∀ j, AEMeasurable (fun θ ↦ ‖β‖ₑ ^ 2 * ‖polarMap z₀ a (ρ j * cis θ) - w θ‖ₑ ^ 2)
      μ := by
    intro j
    have hc := hs.continuous_circle (hρ j).1 (hρ j).2
    have hm := hc.aestronglyMeasurable.sub (μ := μ) hs.coeff.memLp.aestronglyMeasurable
    exact (hm.eNorm.pow_const 2).const_mul _
  have hlim : Tendsto (fun j ↦ 2 * (‖β‖ₑ ^ 2 *
      (∫⁻ θ in Ioc 0 (2 * π), ‖polarMap z₀ a (ρ j * cis θ) - w θ‖ₑ ^ 2) +
      ∫⁻ θ in Ioc 0 (2 * π), ‖E j θ‖ₑ ^ 2)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ‖β‖ₑ ^ 2) hF
      (Or.inr (ENNReal.pow_ne_top eNorm_ne_top))
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (h1.add hE) (Or.inr (by norm_num))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun j ↦ ?_
  refine (lintegral_mono (hle j)).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (hFm j),
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]

/-- The boundary values of the truncated function are square integrable. -/
private lemma memLp_chi_boundary {w : ℝ → ℂ} (β : ℂ) (t : ℝ)
    (hw : MemLp w 2 (volume.restrict (Ioc 0 (2 * π)))) :
    MemLp (fun θ ↦ chi ((β * w θ).re - t)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
  refine MemLp.of_le ((hw.norm.const_mul ‖β‖).add (memLp_const |t|))
    ((contDiff_chi.continuous.comp (by fun_prop : Continuous fun z : ℂ ↦ (β * z).re - t)
      ).comp_aestronglyMeasurable hw.aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
  have h : |(β * w θ).re - t| ≤ ‖β‖ * ‖w θ‖ + |t| :=
    (abs_sub _ _).trans (add_le_add ((abs_re_le_norm _).trans (norm_mul _ _).le) le_rfl)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact ((abs_chi_le _).trans h).trans (le_abs_self _)

/-- The Dirichlet integral of the truncated function is bounded, uniformly in the rectangle. -/
private lemma exists_setIntegral_sq_gradC_cut_le {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (β : ℂ) (t : ℝ) {U : Set ℂ} (hU : IsOpen U)
    (hUb : U ⊆ ball 0 1) {r : ℝ} (hr : ‖z₀‖ < r) (hUr : ∀ z ∈ U, r ≤ ‖z‖)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (β * polarMap z₀ a z).re < t) :
    ∃ D : ℝ, ∀ η Y : ℝ, (∀ ζ ∈ Ioc 0 (2 * π) ×ℂ Ioc η Y,
        ‖cexp (ζ * I)‖ < 1 ∧ cexp (ζ * I) ≠ z₀) →
      ContinuousOn (gradC fun ζ ↦ cut (fun z ↦ β * polarMap z₀ a z) t U (cexp (ζ * I)))
        (Icc 0 (2 * π) ×ℂ Icc η Y) →
      ∫ ζ in Ioc 0 (2 * π) ×ℂ Ioc η Y,
        ‖gradC (fun ζ ↦ cut (fun z ↦ β * polarMap z₀ a z) t U (cexp (ζ * I))) ζ‖ ^ 2 ≤ D := by
  set G : ℂ → ℂ := fun z ↦ β * polarMap z₀ a z
  set Q : ℂ → ℝ≥0∞ := U.indicator fun z ↦ ‖β‖ₑ ^ 2 * ‖deriv (polarMap z₀ a) z‖ₑ ^ 2
  have hQ : ∫⁻ z, Q z ≠ ∞ := by
    rw [lintegral_indicator hU.measurableSet,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
      (hs.setLIntegral_sq_deriv_ne_top hU.measurableSet hUb hr hUr)
  refine ⟨(∫⁻ z, Q z).toReal, fun η Y hR hc ↦ ?_⟩
  set R : Set ℂ := Ioc 0 (2 * π) ×ℂ Ioc η Y
  have hRm : MeasurableSet R :=
    (measurableSet_Ioc.preimage measurable_re).inter (measurableSet_Ioc.preimage measurable_im)
  have hRK : R ⊆ Icc 0 (2 * π) ×ℂ Icc η Y := fun ζ hζ ↦
    ⟨Ioc_subset_Icc_self hζ.1, Ioc_subset_Icc_self hζ.2⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)]
  swap
  · exact (((hc.norm.pow 2).aestronglyMeasurable
      (isCompact_Icc.reProdIm isCompact_Icc).measurableSet).mono_set hRK)
  refine ENNReal.toReal_mono hQ ((setLIntegral_mono' hRm fun ζ hζ ↦ ?_).trans
    (lintegral_exp_rect_le η Y Q))
  obtain ⟨h1, hne⟩ := hR ζ hζ
  set z := cexp (ζ * I) with hz
  have hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀}) := hs.differentiableOn.const_mul β
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    gradC_cut hG hU hfr (hz ▸ h1) (hz ▸ hne), ← hz]
  by_cases hzU : z ∈ U
  swap
  · simp [indicator_of_notMem hzU]
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hF : DifferentiableAt ℂ (polarMap z₀ a) z :=
    hs.differentiableOn.differentiableAt (hopen.mem_nhds ⟨hzb, hne⟩)
  have hH : deriv (fun ζ ↦ G (cexp (ζ * I))) ζ = β * deriv (polarMap z₀ a) z * (z * I) := by
    rw [(hasDerivAt_comp_cexp hG ⟨hzb, hne⟩).deriv, ← hz, deriv_const_mul _ hF]
  have hQz : Q z = ‖β‖ₑ ^ 2 * ‖deriv (polarMap z₀ a) z‖ₑ ^ 2 := indicator_of_mem hzU _
  rw [hQz, ← mul_pow, ← mul_pow, indicator_of_mem hzU, hH]
  refine pow_le_pow_left ?_ 2
  have h2 : ‖(chi' ((G z).re - t) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, norm_real,
      Real.norm_of_nonneg (chi'_mem _).1]
    exact ENNReal.ofReal_le_ofReal (chi'_mem _).2
  have hI : ‖I‖ₑ = 1 := by rw [← ofReal_norm, norm_I, ENNReal.ofReal_one]
  rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj, eNorm_mul, eNorm_mul, eNorm_mul, hI, mul_one,
    mul_one, mul_comm ‖z‖ₑ]
  exact mul_le_of_le_one_left' h2

/-! ### Green's formula for the truncated function -/

/-- The part of the half plane `0 < Im ζ` in which `‖z₀‖ < ‖e^{iζ}‖`. -/
private def poleStrip (z₀ : ℂ) : Set ℂ := {ζ | 0 < ζ.im ∧ ‖z₀‖ < Real.exp (-ζ.im)}

/-- The density `χ' (Re G - t) |d/dζ G (e^{iζ})|²`. -/
private def dens (G : ℂ → ℂ) (t : ℝ) (U : Set ℂ) (ζ : ℂ) : ℝ :=
  U.indicator (fun z ↦ chi' ((G z).re - t)) (cexp (ζ * I)) *
    ‖deriv (fun ζ ↦ G (cexp (ζ * I))) ζ‖ ^ 2

/-- A rectangle of one period in `x`. -/
private def rect (η Y : ℝ) : Set ℂ := Ioc 0 (2 * π) ×ℂ Ioc η Y

/-- `e^{iζ}` has period `2π`. -/
private lemma cexp_add_two_pi_mul_I (ζ : ℂ) : cexp ((ζ + (2 * π : ℝ)) * I) = cexp (ζ * I) := by
  push_cast
  exact exp_mul_I_periodic ζ

/-- The modulus of `e^{iζ}`. -/
private lemma norm_cexp_mul_I (ζ : ℂ) : ‖cexp (ζ * I)‖ = Real.exp (-ζ.im) := by
  rw [norm_exp, mul_I_re]

/-- `poleStrip` is open. -/
private lemma isOpen_poleStrip (z₀ : ℂ) : IsOpen (poleStrip z₀) :=
  (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_const (Real.continuous_exp.comp continuous_im.neg))

/-- `e^{iζ}` maps `poleStrip z₀` into the disc without the pole. -/
private lemma cexp_mem_of_mem_poleStrip {z₀ ζ : ℂ} (hζ : ζ ∈ poleStrip z₀) :
    cexp (ζ * I) ∈ ball (0 : ℂ) 1 \ {z₀} := by
  refine ⟨mem_ball_zero_iff.2 ?_, fun h ↦ ?_⟩
  · rw [norm_cexp_mul_I]
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos hζ.1)
  · have h2 := hζ.2
    rw [← show cexp (ζ * I) = z₀ from h, norm_cexp_mul_I] at h2
    exact h2.false

/-- The strips between two circles around the pole are in `poleStrip`. -/
private lemma strip_subset_poleStrip {z₀ : ℂ} {r' ρ : ℝ} (hr' : ‖z₀‖ < r') (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    {ζ : ℂ | -Real.log ρ ≤ ζ.im ∧ ζ.im ≤ -Real.log r'} ⊆ poleStrip z₀ := by
  intro ζ hζ
  have hr'0 : 0 < r' := (norm_nonneg _).trans_lt hr'
  refine ⟨(neg_pos.2 (Real.log_neg hρ0 hρ1)).trans_le hζ.1, hr'.trans_le ?_⟩
  rw [← Real.exp_log hr'0]
  exact Real.exp_le_exp.2 (by linarith [hζ.2])

/-- `G (e^{iζ})` is holomorphic in `poleStrip`. -/
private lemma differentiableOn_comp_cexp {G : ℂ → ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) :
    DifferentiableOn ℂ (fun ζ ↦ G (cexp (ζ * I))) (poleStrip z₀) := fun _ hζ ↦
  (hasDerivAt_comp_cexp hG
    (cexp_mem_of_mem_poleStrip hζ)).differentiableAt.differentiableWithinAt

/-- The truncated function of `ζ` is of class `C¹` in `poleStrip`. -/
private lemma contDiffOn_cut_cexp {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U) (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) :
    ContDiffOn ℝ 1 (fun ζ ↦ cut G t U (cexp (ζ * I))) (poleStrip z₀) :=
  (contDiffOn_cut hG hU hz₀ hfr).comp ((contDiff_id.mul contDiff_const).cexp).contDiffOn
    fun _ hζ ↦ (cexp_mem_of_mem_poleStrip hζ).1

/-- The integrand of Green's formula is `i` times the density. -/
private lemma gradC_mul_deriv {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) {ζ : ℂ} (hζ : ζ ∈ poleStrip z₀) :
    gradC (fun ζ ↦ cut G t U (cexp (ζ * I))) ζ * deriv (fun ζ ↦ G (cexp (ζ * I))) ζ =
      I * dens G t U ζ := by
  have h := cexp_mem_of_mem_poleStrip hζ
  rw [gradC_cut hG hU hfr (mem_ball_zero_iff.1 h.1) h.2, dens, ofReal_mul, ofReal_pow,
    ← conj_mul']
  ring

/-- The density is nonnegative. -/
private lemma dens_nonneg (G : ℂ → ℂ) (t : ℝ) (U : Set ℂ) (ζ : ℂ) : 0 ≤ dens G t U ζ :=
  mul_nonneg (indicator_nonneg (fun _ _ ↦ (chi'_mem _).1) _) (sq_nonneg _)

/-- The density is continuous. -/
private lemma continuousOn_dens {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U) (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) :
    ContinuousOn (dens G t U) (poleStrip z₀) := by
  have hO := isOpen_poleStrip z₀
  have h2 := continuousOn_gradC hO (contDiffOn_cut_cexp hG hU hz₀ hfr)
  refine (continuous_re.comp_continuousOn ((continuousOn_const (c := -I)).mul
    (h2.mul ((differentiableOn_comp_cexp hG).deriv hO).continuousOn))).congr fun ζ hζ ↦ ?_
  simp only [Function.comp_apply, Pi.mul_apply, gradC_mul_deriv hG hU hfr hζ]
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, ofReal_re]

/-- The density is integrable on the rectangles. -/
private lemma integrableOn_dens {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U) (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) {η Y : ℝ}
    (hsub : {ζ : ℂ | η ≤ ζ.im ∧ ζ.im ≤ Y} ⊆ poleStrip z₀) :
    IntegrableOn (dens G t U) (rect η Y) := by
  have hK : Icc 0 (2 * π) ×ℂ Icc η Y ⊆ poleStrip z₀ := fun ζ hζ ↦ hsub ⟨hζ.2.1, hζ.2.2⟩
  exact (((continuousOn_dens hG hU hz₀ hfr).mono hK).integrableOn_compact
    (isCompact_Icc.reProdIm isCompact_Icc)).mono_set
    fun ζ hζ ↦ ⟨Ioc_subset_Icc_self hζ.1, Ioc_subset_Icc_self hζ.2⟩

/-- The rectangles are measurable. -/
private lemma measurableSet_rect (η Y : ℝ) : MeasurableSet (rect η Y) :=
  (measurableSet_Ioc.preimage measurable_re).inter (measurableSet_Ioc.preimage measurable_im)

/-- The line `Im ζ = -log ρ` is the circle of radius `ρ`. -/
private lemma cexp_add_neg_log {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    cexp ((θ + (-Real.log ρ : ℝ) * I) * I) = ρ * cis θ := by
  have e : ((θ : ℂ) + (-Real.log ρ : ℝ) * I) * I = (Real.log ρ : ℂ) + θ * I := by
    rw [ofReal_neg]
    linear_combination (-(Real.log ρ : ℂ)) * I_sq
  rw [e, Complex.exp_add, ← ofReal_exp, Real.exp_log hρ, cis]

/-- Green's formula: the integral of the density over a rectangle is the boundary term on the
circle of radius `ρ`. -/
private lemma setIntegral_dens_eq {z₀ : ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1 \ {z₀}))
    (β : ℂ) (t : ℝ) {U : Set ℂ} (hU : IsOpen U) {r r' ρ : ℝ} (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (β * F z).re < t) (hUr : ∀ z ∈ U, r ≤ ‖z‖)
    (hr' : ‖z₀‖ < r') (hr'r : r' < r) (hρ : r' < ρ) (hρ1 : ρ < 1) :
    ((∫ ζ in rect (-Real.log ρ) (-Real.log r'),
        dens (fun z ↦ β * F z) t U ζ : ℝ) : ℂ) =
      β * ∫ θ in (0 : ℝ)..2 * π,
        cut (fun z ↦ β * F z) t U (ρ * cis θ) * (ρ * cis θ * deriv F (ρ * cis θ)) := by
  set G : ℂ → ℂ := fun z ↦ β * F z
  have hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀}) := hF.const_mul β
  have hr'0 : 0 < r' := (norm_nonneg _).trans_lt hr'
  have hρ0 : 0 < ρ := hr'0.trans hρ
  have hηY : -Real.log ρ ≤ -Real.log r' := neg_le_neg (Real.log_le_log hr'0 hρ.le)
  have hsub := strip_subset_poleStrip hr' hρ0 hρ1
  set Ψ : ℂ → ℝ := fun ζ ↦ cut G t U (cexp (ζ * I)) with hΨdef
  set H : ℂ → ℂ := fun ζ ↦ G (cexp (ζ * I)) with hHdef
  have hkp : ∀ ζ : ℂ, deriv H (ζ + (2 * π : ℝ)) = deriv H ζ := fun ζ ↦ by
    rw [← deriv_comp_add_const]
    congr 2
    funext y
    simp only [hHdef, cexp_add_two_pi_mul_I]
  have hΨ0 : ∀ ζ : ℂ, ζ.im = -Real.log r' → Ψ ζ = 0 := by
    intro ζ hζ
    refine indicator_of_notMem (fun h ↦ ?_) _
    have h1 := hUr _ h
    rw [norm_cexp_mul_I, hζ, neg_neg, Real.exp_log hr'0] at h1
    exact (h1.trans_lt hr'r).false
  have h1 := integral_mul_deriv_eq (Ψ := Ψ) (k := deriv H) hηY (isOpen_poleStrip z₀) hsub
    (contDiffOn_cut_cexp hG hU hz₀ hfr)
    ((differentiableOn_comp_cexp hG).deriv (isOpen_poleStrip z₀))
    (fun ζ ↦ by simp only [hΨdef, cexp_add_two_pi_mul_I]) hkp hΨ0
  have h2 : ∫ ζ in rect (-Real.log ρ) (-Real.log r'), gradC Ψ ζ * deriv H ζ =
      I * ((∫ ζ in rect (-Real.log ρ) (-Real.log r'), dens G t U ζ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_rect _ _) fun ζ hζ ↦ gradC_mul_deriv hG hU hfr
      (hsub ⟨(show ζ.im ∈ Ioc _ _ from hζ.2).1.le, (show ζ.im ∈ Ioc _ _ from hζ.2).2⟩)
  have h3 : ∀ θ : ℝ, (Ψ (θ + (-Real.log ρ : ℝ) * I) : ℂ) * deriv H (θ + (-Real.log ρ : ℝ) * I) =
      I * (β * (cut G t U (ρ * cis θ) * (ρ * cis θ * deriv F (ρ * cis θ)))) := by
    intro θ
    have hz := cexp_add_neg_log hρ0 θ
    have hmem := cexp_mem_of_mem_poleStrip
      (hsub (show (θ : ℂ) + (-Real.log ρ : ℝ) * I ∈ {ζ : ℂ | _ ∧ _} by
        simpa [-ofReal_neg] using! hηY))
    have hd : deriv H (θ + (-Real.log ρ : ℝ) * I) =
        β * deriv F (ρ * cis θ) * (ρ * cis θ * I) := by
      rw [(hasDerivAt_comp_cexp hG hmem).deriv, hz]
      rw [hz] at hmem
      rw [deriv_const_mul _ (hF.differentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hmem))]
    simp only [hd, hΨdef, hz]
    ring
  change ∫ x in (0 : ℝ)..2 * π, (Ψ (x + (-Real.log ρ : ℝ) * I) : ℂ) *
    deriv H (x + (-Real.log ρ : ℝ) * I) =
      ∫ ζ in rect (-Real.log ρ) (-Real.log r'), gradC Ψ ζ * deriv H ζ at h1
  simp only [h3, intervalIntegral.integral_const_mul] at h1
  exact (mul_left_cancel₀ I_ne_zero (h1.trans h2)).symm

/-- The integrals of the density over the rectangles tend to `0`. -/
private lemma tendsto_setIntegral_dens (h : IsFold σ L) {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (β : ℂ) (t : ℝ) {U : Set ℂ} (hU : IsOpen U)
    (hUb : U ⊆ ball 0 1) {r r' : ℝ} (hr' : ‖z₀‖ < r') (hr'r : r' < r) (hUr : ∀ z ∈ U, r ≤ ‖z‖)
    (hz₀ : z₀ ∉ closure U) {A : Set ℝ} (hA : MeasurableSet A)
    (hAp : ∀ θ, θ + 2 * π ∈ A ↔ θ ∈ A) (hAσ : ∀ᵐ θ, σ θ ∈ A ↔ θ ∈ A)
    (hAU : ∀ᵐ θ : ℝ, ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ * cis θ ∈ U ↔ θ ∈ A)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (β * polarMap z₀ a z).re < t)
    {ρ : ℕ → ℝ} (hρ : ∀ j, r < ρ j ∧ ρ j < 1) (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    Tendsto (fun j ↦ ∫ ζ in rect (-Real.log (ρ j)) (-Real.log r'),
      dens (fun z ↦ β * polarMap z₀ a z) t U ζ) atTop (𝓝 0) := by
  set G : ℂ → ℂ := fun z ↦ β * polarMap z₀ a z
  have hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀}) := hs.differentiableOn.const_mul β
  have hr'0 : 0 < r' := (norm_nonneg _).trans_lt hr'
  have hρr' : ∀ j, r' < ρ j := fun j ↦ hr'r.trans (hρ j).1
  have hρ' : ∀ j, ‖z₀‖ < ρ j ∧ ρ j < 1 := fun j ↦ ⟨hr'.trans (hρr' j), (hρ j).2⟩
  have hρ0 : ∀ j, 0 < ρ j := fun j ↦ hr'0.trans (hρr' j)
  have hηY : ∀ j, -Real.log (ρ j) ≤ -Real.log r' := fun j ↦
    neg_le_neg (Real.log_le_log hr'0 (hρr' j).le)
  have hsub := fun j ↦ strip_subset_poleStrip hr' (hρ0 j) (hρ j).2
  have hO := isOpen_poleStrip z₀
  set Ψ : ℂ → ℝ := fun ζ ↦ cut G t U (cexp (ζ * I)) with hΨdef
  have hΨ : ContDiffOn ℝ 1 Ψ (poleStrip z₀) := contDiffOn_cut_cexp hG hU hz₀ hfr
  have hper : ∀ ζ : ℂ, Ψ (ζ + (2 * π : ℝ)) = Ψ ζ := fun ζ ↦ by
    simp only [hΨdef, cexp_add_two_pi_mul_I]
  have hΨ0 : ∀ ζ : ℂ, ζ.im = -Real.log r' → Ψ ζ = 0 := by
    intro ζ hζ
    refine indicator_of_notMem (fun h ↦ ?_) _
    have h1 := hUr _ h
    rw [norm_cexp_mul_I, hζ, neg_neg, Real.exp_log hr'0] at h1
    exact (h1.trans_lt hr'r).false
  have hΨval : ∀ (j : ℕ) (θ : ℝ),
      Ψ (θ + (-Real.log (ρ j) : ℝ) * I) = cut G t U (ρ j * cis θ) := fun j θ ↦ by
    simp only [hΨdef, cexp_add_neg_log (hρ0 j)]
  have hPc : ∀ j, Continuous fun θ : ℝ ↦ cut G t U (ρ j * cis θ) := fun j ↦ by
    refine (hΨ.continuousOn.comp_continuous (f := fun θ : ℝ ↦ θ + (-Real.log (ρ j) : ℝ) * I)
      (by fun_prop) fun θ ↦ hsub j ?_).congr fun θ ↦ hΨval j θ
    simpa [-ofReal_neg] using! hηY j
  have hPp : ∀ j, Function.Periodic (fun θ : ℝ ↦ cut G t U (ρ j * cis θ)) (2 * π) := fun j θ ↦ by
    simp only [cis_add_two_pi]
  obtain ⟨D, hD⟩ := exists_setIntegral_sq_gradC_cut_le hs β t hU hUb (hr'.trans hr'r) hUr hfr
  have hM : ∀ j, ∀ s : Finset ℤ, ∑ n ∈ s, |(n : ℝ)| *
      ‖circleCoeff (fun θ ↦ cut G t U (ρ j * cis θ)) n‖ ^ 2 ≤ D / (2 * π) := by
    intro j s
    have hK : Icc 0 (2 * π) ×ℂ Icc (-Real.log (ρ j)) (-Real.log r') ⊆ poleStrip z₀ :=
      fun ζ hζ ↦ hsub j ⟨hζ.2.1, hζ.2.2⟩
    have hc := continuousOn_gradC hO hΨ
    have h1 := sum_abs_mul_sq_circleCoeff_le (hηY j) hO (hsub j) hΨ hper hΨ0
      (hD _ _ (fun ζ hζ ↦
        have h2 := cexp_mem_of_mem_poleStrip
          (hK ⟨Ioc_subset_Icc_self hζ.1, Ioc_subset_Icc_self hζ.2⟩)
        ⟨mem_ball_zero_iff.1 h2.1, h2.2⟩) (hc.mono hK)) s
    simpa only [hΨval] using h1
  set v : ℝ → ℝ := A.indicator fun θ ↦ chi ((β * w θ).re - t) with hv
  have hvp : Function.Periodic v (2 * π) := fun θ ↦ by
    have e : w (θ + 2 * π) = w θ := hs.coeff.periodic θ
    by_cases hθ : θ ∈ A
    · rw [hv, indicator_of_mem hθ, indicator_of_mem ((hAp θ).2 hθ), e]
    · rw [hv, indicator_of_notMem hθ, indicator_of_notMem (mt (hAp θ).1 hθ)]
  have hvσ : ∀ᵐ θ, v (σ θ) = v θ := by
    filter_upwards [hAσ, hs.invariant] with θ h1 h2
    by_cases hθ : θ ∈ A
    · rw [hv, indicator_of_mem hθ, indicator_of_mem (h1.2 hθ), h2]
    · rw [hv, indicator_of_notMem hθ, indicator_of_notMem (mt h1.1 hθ)]
  have hfm := memLp_chi_boundary β t hs.coeff.memLp
  have hpair := h.tendsto_pairing hs.norm_lt hs.coeff hs.summable hs.invariant
    (v := v) hρ' hρ1 hPc hPp hM (hfm.indicator hA.nullMeasurableSet) hvp hvσ
    (tendsto_lintegral_cut_sub hs β t hU hA hAU hρ' hρ1 hfm)
  have heq := fun j ↦ setIntegral_dens_eq hs.differentiableOn β t hU hz₀ hfr hUr hr' hr'r
    (hρr' j) (hρ j).2
  have h4 := hpair.const_mul β
  rw [mul_zero] at h4
  have h5 := (continuous_re.tendsto 0).comp (h4.congr fun j ↦ (heq j).symm)
  simpa only [Function.comp_def, ofReal_re, zero_re] using h5

/-- A continuous nonnegative density with zero integral vanishes on the closed rectangle. -/
private lemma eqOn_dens_zero {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U) (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) {η Y : ℝ} (hηY : η < Y)
    (hsub : {ζ : ℂ | η ≤ ζ.im ∧ ζ.im ≤ Y} ⊆ poleStrip z₀)
    (h0 : ∫ ζ in rect η Y, dens G t U ζ = 0) :
    EqOn (dens G t U) 0 (Icc 0 (2 * π) ×ℂ Icc η Y) := by
  have hgc := continuousOn_dens hG hU hz₀ hfr
  have hK : Icc 0 (2 * π) ×ℂ Icc η Y ⊆ poleStrip z₀ := fun ζ hζ ↦ hsub ⟨hζ.2.1, hζ.2.2⟩
  set R₀ : Set ℂ := Ioo 0 (2 * π) ×ℂ Ioo η Y
  have hR₀ : R₀ ⊆ rect η Y := fun ζ hζ ↦ ⟨Ioo_subset_Ioc_self hζ.1, Ioo_subset_Ioc_self hζ.2⟩
  have hR₀K : R₀ ⊆ Icc 0 (2 * π) ×ℂ Icc η Y := fun ζ hζ ↦
    ⟨Ioo_subset_Icc_self hζ.1, Ioo_subset_Icc_self hζ.2⟩
  have h1 : dens G t U =ᵐ[volume.restrict (rect η Y)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (dens_nonneg G t U))
      (integrableOn_dens hG hU hz₀ hfr hsub)).1 h0
  have h2 : EqOn (dens G t U) 0 R₀ :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hR₀ h1)
      (isOpen_Ioo.reProdIm isOpen_Ioo) (hgc.mono (hR₀K.trans hK)) continuousOn_const
  refine h2.of_subset_closure (hgc.mono hK) continuousOn_const hR₀K ?_
  rw [closure_reProdIm, closure_Ioo Real.two_pi_pos.ne, closure_Ioo hηY.ne]

/-- A point of the ring is `e^{iζ}` for a point `ζ` of the closed rectangle. -/
private lemma exists_mem_rect_cexp_eq {r' ρ : ℝ} {z : ℂ} (hr' : 0 < r') (h1 : r' ≤ ‖z‖)
    (h2 : ‖z‖ ≤ ρ) :
    ∃ ζ ∈ Icc 0 (2 * π) ×ℂ Icc (-Real.log ρ) (-Real.log r'), cexp (ζ * I) = z := by
  have hz0 : 0 < ‖z‖ := hr'.trans_le h1
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ Icc 0 (2 * π), cexp (x * I) = cexp (arg z * I) := by
    rcases le_or_gt 0 (arg z) with h0 | h0
    · exact ⟨arg z, ⟨h0, (arg_le_pi z).trans (by linarith [Real.pi_pos])⟩, rfl⟩
    · refine ⟨arg z + 2 * π, ⟨by linarith [neg_pi_lt_arg z, Real.pi_pos], by linarith⟩, ?_⟩
      rw [ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [exp_two_pi_mul_I, mul_one]
  refine ⟨x + (-Real.log ‖z‖ : ℝ) * I, ?_, ?_⟩
  · rw [mem_reProdIm]
    have e1 : (x + (-Real.log ‖z‖ : ℝ) * I).re = x := by simp [-ofReal_neg]
    have e2 : (x + (-Real.log ‖z‖ : ℝ) * I).im = -Real.log ‖z‖ := by simp [-ofReal_neg]
    rw [e1, e2]
    exact ⟨hx, neg_le_neg (Real.log_le_log hz0 h2), neg_le_neg (Real.log_le_log hr' h1)⟩
  · have e : (x + (-Real.log ‖z‖ : ℝ) * I) * I = (Real.log ‖z‖ : ℂ) + x * I := by
      rw [ofReal_neg]
      linear_combination (-(Real.log ‖z‖ : ℂ)) * I_sq
    rw [e, Complex.exp_add, ← ofReal_exp, Real.exp_log hz0, hxz, norm_mul_exp_arg_mul_I]

/-- If the density has zero integral, then `G' = 0` where `Re G > t`. -/
private lemma deriv_eq_zero_of_setIntegral_dens {G : ℂ → ℂ} {t : ℝ} {U : Set ℂ} {z₀ : ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀})) (hU : IsOpen U) (hz₀ : z₀ ∉ closure U)
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (G z).re < t) {r' ρ : ℝ} (hr' : ‖z₀‖ < r')
    (hr'ρ : r' < ρ) (hρ1 : ρ < 1)
    (h0 : ∫ ζ in rect (-Real.log ρ) (-Real.log r'), dens G t U ζ = 0) {z : ℂ} (hzU : z ∈ U)
    (h1 : r' ≤ ‖z‖) (h2 : ‖z‖ ≤ ρ) (hzt : t < (G z).re) : deriv G z = 0 := by
  have hr'0 : 0 < r' := (norm_nonneg _).trans_lt hr'
  have hsub := strip_subset_poleStrip hr' (hr'0.trans hr'ρ) hρ1
  obtain ⟨ζ, hζK, hζz⟩ := exists_mem_rect_cexp_eq hr'0 h1 h2
  have hmem := cexp_mem_of_mem_poleStrip (hsub ⟨hζK.2.1, hζK.2.2⟩)
  have h3 : dens G t U ζ = 0 := eqOn_dens_zero hG hU hz₀ hfr
    (neg_lt_neg (Real.log_lt_log hr'0 hr'ρ)) hsub h0 hζK
  rw [dens, hζz, indicator_of_mem hzU] at h3
  have h4 : deriv (fun ζ ↦ G (cexp (ζ * I))) ζ = 0 := by
    have := (mul_eq_zero.1 h3).resolve_left (chi'_pos (sub_pos.2 hzt)).ne'
    simpa using this
  rw [(hasDerivAt_comp_cexp hG hmem).deriv, hζz] at h4
  exact (mul_eq_zero.1 h4).resolve_right
    (mul_ne_zero (norm_pos_iff.1 (hr'0.trans_le h1)) I_ne_zero)

/-- If `G = β F` takes the value `G z₁` near `z₁`, then it takes it in the whole punctured disc. -/
private lemma eq_of_eventually_eq {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (β : ℂ) {z₁ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hne : z₁ ≠ z₀)
    (h : ∀ᶠ z in 𝓝 z₁, β * polarMap z₀ a z = β * polarMap z₀ a z₁) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) 1) (hyne : y ≠ z₀) :
    β * polarMap z₀ a y = β * polarMap z₀ a z₁ := by
  set c := β * polarMap z₀ a z₁
  set P : ℂ → ℂ := fun z ↦ β + (z - z₀) * (β * (∑' m : ℕ, a m * z ^ m) - c) with hPdef
  have hPG : ∀ z, z ≠ z₀ → P z = (z - z₀) * (β * polarMap z₀ a z - c) := by
    intro z hz
    have := sub_ne_zero.2 hz
    simp only [hPdef, polarMap]
    field_simp
    ring
  have hP : AnalyticOnNhd ℂ P (ball 0 1) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_ball
    have h1 := hs.differentiableOn_tsum.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (((differentiableAt_id.sub_const z₀).mul
      ((h1.const_mul β).sub_const c)).const_add β).differentiableWithinAt
  have hP0 : EqOn P 0 (ball 0 1) := by
    refine hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      hz₁ ?_
    filter_upwards [h, isOpen_ne.mem_nhds hne] with z hz hzne
    rw [hPG z hzne, hz, sub_self, mul_zero, Pi.zero_apply]
  have h1 := (hPG y hyne).symm.trans (hP0 hy)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hyne))

/-- An open set of the disc that does not contain `0` has a boundary point in the disc. -/
private lemma frontier_inter_ball_nonempty {U : Set ℂ} (hU : IsOpen U) (hUb : U ⊆ ball 0 1)
    (hne : U.Nonempty) (h0 : (0 : ℂ) ∉ U) : (frontier U ∩ ball (0 : ℂ) 1).Nonempty := by
  by_contra h
  obtain ⟨z, hz⟩ := hne
  have h1 : ball (0 : ℂ) 1 ⊆ U :=
    (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
      ⟨z, hUb hz, hz⟩ fun y hy ↦ by_contra fun hyU ↦
        h ⟨y, by rw [hU.frontier_eq]; exact ⟨hy.1, hyU⟩, hy.2⟩
  exact h0 (h1 (mem_ball_self one_pos))

/-- The maximum principle for the real part of a constant multiple of the solution. -/
theorem IsFold.re_le_of_frontier (h : IsFold σ L) {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (β : ℂ) {U : Set ℂ} (hU : IsOpen U) (hUb : U ⊆ ball 0 1) {r : ℝ}
    (hr : ‖z₀‖ < r) (hUr : ∀ z ∈ U, r ≤ ‖z‖) {A : Set ℝ} (hA : MeasurableSet A)
    (hAp : ∀ θ, θ + 2 * π ∈ A ↔ θ ∈ A) (hAσ : ∀ᵐ θ, σ θ ∈ A ↔ θ ∈ A)
    (hAU : ∀ᵐ θ : ℝ, ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ * cis θ ∈ U ↔ θ ∈ A) {t : ℝ}
    (hfr : ∀ z ∈ frontier U ∩ ball 0 1, (β * polarMap z₀ a z).re < t) :
    ∀ z ∈ U, (β * polarMap z₀ a z).re ≤ t := by
  intro z₁ hz₁
  by_contra! hlt
  set G : ℂ → ℂ := fun z ↦ β * polarMap z₀ a z with hGdef
  have hG : DifferentiableOn ℂ G (ball 0 1 \ {z₀}) := hs.differentiableOn.const_mul β
  have hz₁1 : ‖z₁‖ < 1 := mem_ball_zero_iff.1 (hUb hz₁)
  have hr1 : r < 1 := (hUr z₁ hz₁).trans_lt hz₁1
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hr
  have hz₀cl : z₀ ∉ closure U := fun h ↦ (hr.trans_le
    (closure_minimal (show U ⊆ {z : ℂ | r ≤ ‖z‖} from hUr)
      (isClosed_le continuous_const continuous_norm) h)).false
  set r' := (‖z₀‖ + r) / 2 with hr'
  have hzr' : ‖z₀‖ < r' := by rw [hr']; linarith
  have hr'r : r' < r := by rw [hr']; linarith
  obtain ⟨ρ, hρmono, hρ, hρ1⟩ := exists_seq_strictMono_tendsto' hr1
  have hIto := tendsto_setIntegral_dens h hs β t hU hUb hzr' hr'r hUr hz₀cl hA hAp hAσ hAU hfr
    hρ hρ1
  rw [← hGdef] at hIto
  -- the integral of the density over a fixed rectangle vanishes
  obtain ⟨j₀, hj₀⟩ := (hρ1.eventually_const_lt hz₁1).exists
  have hρ0 : ∀ j, 0 < ρ j := fun j ↦ hr0.trans (hρ j).1
  have hI0 : ∫ ζ in rect (-Real.log (ρ j₀)) (-Real.log r'), dens G t U ζ = 0 := by
    refine le_antisymm (ge_of_tendsto hIto ?_) (integral_nonneg (dens_nonneg G t U))
    filter_upwards [eventually_ge_atTop j₀] with j hj
    refine setIntegral_mono_set (integrableOn_dens hG hU hz₀cl hfr
      (strip_subset_poleStrip hzr' (hρ0 j) (hρ j).2)) (ae_of_all _ (dens_nonneg G t U))
      (Eventually.of_forall ?_)
    have hη : -Real.log (ρ j) ≤ -Real.log (ρ j₀) :=
      neg_le_neg (Real.log_le_log (hρ0 j₀) (hρmono.monotone hj))
    exact fun ζ (hζ : ζ ∈ rect _ _) ↦ ⟨hζ.1, hη.trans_lt hζ.2.1, hζ.2.2⟩
  -- hence `G' = 0` where `Re G > t`, and `G` is constant
  set V : Set ℂ := U ∩ {z | ‖z‖ < ρ j₀} ∩ {z | t < (G z).re}
  have hV : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage (t := Ioi t) (f := fun z ↦ (G z).re) ?_
      (hU.inter (isOpen_lt continuous_norm continuous_const)) isOpen_Ioi
    refine continuous_re.comp_continuousOn (hG.continuousOn.mono fun z hz ↦ ⟨hUb hz.1, ?_⟩)
    exact fun h ↦ hz₀cl (h ▸ subset_closure hz.1)
  have hdG : ∀ z ∈ V, deriv G z = 0 := fun z hz ↦
    deriv_eq_zero_of_setIntegral_dens hG hU hz₀cl hfr hzr' (hr'r.trans (hρ j₀).1) (hρ j₀).2 hI0
      hz.1.1 (hr'r.le.trans (hUr z hz.1.1)) (le_of_lt hz.1.2) hz.2
  have hz₁V : z₁ ∈ V := ⟨⟨hz₁, hj₀⟩, hlt⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV z₁ hz₁V
  have hz₁ne : z₁ ≠ z₀ := fun h ↦ hz₀cl (h ▸ subset_closure hz₁)
  have hconst : ∀ᶠ z in 𝓝 z₁, G z = G z₁ := by
    filter_upwards [ball_mem_nhds z₁ hδ] with z hz
    refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₁ δ).isPreconnected
      (hG.mono fun y hy ↦ ?_) (fun y hy ↦ hdG y (hδV hy)) hz (mem_ball_self hδ)
    exact ⟨hUb (hδV hy).1.1, fun h ↦ hz₀cl (h ▸ subset_closure (hδV hy).1.1)⟩
  obtain ⟨y, hyf, hyb⟩ := frontier_inter_ball_nonempty hU hUb ⟨z₁, hz₁⟩ fun h ↦ by
    have h2 := hUr 0 h
    rw [norm_zero] at h2
    exact (hr0.trans_le h2).false
  have hyne : y ≠ z₀ := fun h ↦ hz₀cl (h ▸ frontier_subset_closure hyf)
  have h2 : G y = G z₁ := eq_of_eventually_eq hs β (hUb hz₁) hz₁ne hconst hyb hyne
  have h3 : (G y).re < t := hfr y ⟨hyf, hyb⟩
  rw [h2] at h3
  exact lt_asymm h3 hlt

end PolyaTchebotarev
