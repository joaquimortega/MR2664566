/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.BrownianGrid
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Optional stopping for planar Brownian motion

The first exit from a bounded open set, or the time `t` if this is earlier: the values of bounded
harmonic functions at this point have the mean of the starting point, and the second moment of the
displacement is twice the expected time. Both facts are used for Lemma 5.3 of the paper. The method
(dyadic grids) is the one of `UnavoidableBalls/Brownian.lean`, in the formalization of the paper
MR2297888 by the same author.

See `blueprint/M25_ExitTime.md`.

## Implementation notes

The grid argument is in `BrownianGrid`, for functions with increments `f y + 2 λ δ + O(δ²)`; the
stopping time does not depend on `f`. For the second moment no cut-off near `closure D` and no
Gaussian tail estimate is needed: the local identity is only used on discs inside `D`, so `f` can
be `min (‖w‖²) R²` with `D ⊆ B(0, R)`, and there `f (y + w) - f y - ‖w‖²` is odd in `w`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℂ}

/-- The integral of an odd function over a disc centred at the origin vanishes. -/
private lemma setIntegral_ball_eq_zero_of_odd {h : ℂ → ℝ} (ρ : ℝ) (hodd : ∀ w, h (-w) = -h w) :
    ∫ w in ball 0 ρ, h w = 0 := by
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding h (ball 0 ρ)
  have h2 : (Neg.neg : ℂ → ℂ) ⁻¹' ball 0 ρ = ball 0 ρ := by
    ext w
    simp
  rw [h2] at h1
  simp only [hodd, integral_neg] at h1
  linarith

/-- The mean value property, for the increments of a harmonic function. -/
private lemma setIntegral_ball_sub_eq_zero {f : ℂ → ℝ} (hf : Continuous f) {y : ℂ} {ρ : ℝ}
    (hharm : InnerProductSpace.HarmonicOnNhd f (closedBall y ρ)) :
    ∫ z in ball 0 ρ, (f (y + z) - f y) = 0 := by
  have h1 : ∫ z in ball 0 ρ, f (y + z) = volume.real (ball y ρ) • f y := by
    have h2 := (measurePreserving_add_left volume y).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft y).measurableEmbedding f (ball y ρ)
    rw [preimage_add_ball, sub_self] at h2
    rw [h2]
    exact hharm.setIntegral_ball_eq
  have h3 : IntegrableOn (fun z ↦ f (y + z)) (ball 0 ρ) :=
    ((by fun_prop : Continuous fun z ↦ f (y + z)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) ρ)).mono_set ball_subset_closedBall
  rw [integral_sub h3 (integrableOn_const measure_ball_lt_top.ne), h1,
    setIntegral_const, Measure.addHaar_real_ball_center, Measure.addHaar_real_ball_center,
    sub_self]

/-- The stopping time of the grid argument for `K = Dᶜ` is `min (exit time) t`. -/
private lemma exists_stopping_min (hB : IsPlanarBrownianMotion B P) {D : Set ℂ} (hD : IsOpen D)
    (z : ℂ) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧ (∀ ω, S ω ≤ t) ∧
      (∀ᵐ ω ∂P, (S ω : ℝ≥0∞) = min (exitTime B z D ω) t) ∧
      ∀ (f : ℂ → ℝ) (lam : ℝ), Continuous f → (∃ M, ∀ y, |f y| ≤ M) → 0 ≤ lam →
        (∀ (y : ℂ) (ρ : ℝ), 0 < ρ → closedBall y ρ ⊆ D →
          ∫ w in ball 0 ρ, (f (y + w) - f y - lam * ‖w‖ ^ 2) = 0) →
        ∫ ω, (f (z + B (S ω) ω) - 2 * lam * (S ω : ℝ)) ∂P = f z := by
  obtain ⟨S, hSm, hBS, hSt, hae, hdrift⟩ := exists_stopping_drift hB hD.isClosed_compl z t
  rw [compl_compl] at hdrift
  refine ⟨S, hSm, hBS, hSt, ?_, hdrift⟩
  filter_upwards [hae] with ω h
  refine le_antisymm (le_min ?_ (ENNReal.coe_le_coe.2 (hSt ω))) ?_
  · refine le_iInf₂ fun s hs ↦ ENNReal.coe_le_coe.2 (le_of_not_gt fun hlt ↦ ?_)
    exact h.1 s hlt hs
  · rcases h.2 with h2 | h2
    · exact (min_le_left _ _).trans (iInf₂_le (S ω) h2)
    · rw [h2]
      exact min_le_right _ _

/-- The second moment as a lower integral. -/
lemma lintegral_enorm_sq_eq_ofReal_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) :
    ∫⁻ a, ‖f a‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ a, ‖f a‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [MeasurableSpace Ω] in
/-- Up to the exit time, a continuous path started in `D` is in the closure of `D`. -/
lemma mem_closure_of_le_exitTime {D : Set ℂ} {z : ℂ} (hz : z ∈ D) {ω : Ω}
    (hc : Continuous (B · ω)) (h0 : B 0 ω = 0) {S : ℝ≥0} (hS : (S : ℝ≥0∞) ≤ exitTime B z D ω) :
    z + B S ω ∈ closure D := by
  rcases eq_zero_or_pos S with rfl | hpos
  · rw [h0, add_zero]
    exact subset_closure hz
  have := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  refine mem_closure_of_tendsto (b := 𝓝[<] S) (f := fun s ↦ z + B s ω)
    (((hc.tendsto _).const_add z).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  by_contra hsD
  exact (((ENNReal.coe_lt_coe.2 hs).trans_le hS).trans_le (iInf₂_le s hsD)).false

/-- A bounded random variable has a bounded second moment. -/
private lemma integrable_norm_sq_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {X : α → ℂ} (hX : AEStronglyMeasurable X μ) {C : ℝ}
    (h : ∀ᵐ a ∂μ, ‖X a‖ ≤ C) : Integrable (fun a ↦ ‖X a‖ ^ 2) μ := by
  refine Integrable.of_bound (hX.norm.pow 2) (C ^ 2) ?_
  filter_upwards [h] with a ha
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ha 2

/-- The second moment of the stopped position: `E |z + B_S|² = |z|² + 2 E S`. -/
private lemma integral_norm_add_sq_of_stopping {D : Set ℂ} {z : ℂ} {R : ℝ} (hz : z ∈ D)
    (hR : D ⊆ ball 0 R) {S : Ω → ℝ≥0} [IsFiniteMeasure P]
    (hBS : AEMeasurable (fun ω ↦ B (S ω) ω) P) (hSi : Integrable (fun ω ↦ (S ω : ℝ)) P)
    (hR' : ∀ᵐ ω ∂P, ‖z + B (S ω) ω‖ ≤ R)
    (hdrift : ∀ (f : ℂ → ℝ) (lam : ℝ), Continuous f → (∃ M, ∀ y, |f y| ≤ M) → 0 ≤ lam →
      (∀ (y : ℂ) (ρ : ℝ), 0 < ρ → closedBall y ρ ⊆ D →
        ∫ w in ball 0 ρ, (f (y + w) - f y - lam * ‖w‖ ^ 2) = 0) →
      ∫ ω, (f (z + B (S ω) ω) - 2 * lam * (S ω : ℝ)) ∂P = f z) :
    ∫ ω, ‖z + B (S ω) ω‖ ^ 2 ∂P = ‖z‖ ^ 2 + 2 * ∫ ω, (S ω : ℝ) ∂P := by
  have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.1 (hR hz)).le
  have hsq := integrable_norm_sq_of_norm_le (hBS.aestronglyMeasurable.const_add z) hR'
  set g : ℂ → ℝ := fun w ↦ min (‖w‖ ^ 2) (R ^ 2)
  have hgeq : ∀ w : ℂ, ‖w‖ ≤ R → g w = ‖w‖ ^ 2 := fun w hw ↦
    min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have hquad := hdrift g 1 (by fun_prop)
    ⟨R ^ 2, fun w ↦ by
      rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _⟩ zero_le_one fun y ρ _ hsub ↦ by
    have h : ∀ w ∈ ball (0 : ℂ) ρ, g (y + w) - g y - 1 * ‖w‖ ^ 2
        = 2 * (y.re * w.re + y.im * w.im) := by
      intro w hw
      have h1 : y + w ∈ closedBall y ρ := by
        rw [mem_closedBall, dist_self_add_left]
        exact (mem_ball_zero_iff.1 hw).le
      have h2 : y ∈ closedBall y ρ :=
        mem_closedBall_self (dist_nonneg.trans (mem_closedBall.1 h1))
      rw [hgeq _ (mem_ball_zero_iff.1 (hR (hsub h1))).le,
        hgeq _ (mem_ball_zero_iff.1 (hR (hsub h2))).le]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring
    rw [setIntegral_congr_fun measurableSet_ball h]
    exact setIntegral_ball_eq_zero_of_odd ρ fun w ↦ by
      simp only [Complex.neg_re, Complex.neg_im]
      ring
  have h : (fun ω ↦ g (z + B (S ω) ω) - 2 * 1 * (S ω : ℝ))
      =ᵐ[P] fun ω ↦ ‖z + B (S ω) ω‖ ^ 2 - 2 * (S ω : ℝ) := by
    filter_upwards [hR'] with ω h
    rw [hgeq _ h, mul_one]
  rw [integral_congr_ae h, integral_sub hsq (hSi.const_mul 2), integral_const_mul,
    hgeq z hzR] at hquad
  linarith

/-- The mean of the linear function `w ↦ Re (z̄ w)` of the stopped position is `|z|²`. -/
private lemma integral_re_conj_mul_of_stopping {D : Set ℂ} {z : ℂ} {R : ℝ} (hz : z ∈ D)
    (hR : D ⊆ ball 0 R) {S : Ω → ℝ≥0} (hR' : ∀ᵐ ω ∂P, ‖z + B (S ω) ω‖ ≤ R)
    (hharm : ∀ f : ℂ → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      InnerProductSpace.HarmonicOnNhd f D → ∫ ω, f (z + B (S ω) ω) ∂P = f z) :
    ∫ ω, (starRingEnd ℂ z * (z + B (S ω) ω)).re ∂P = ‖z‖ ^ 2 := by
  have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.1 (hR hz)).le
  set N : ℝ := ‖z‖ * R
  set l : ℂ → ℝ := fun w ↦ (starRingEnd ℂ z * w).re with hl
  set k : ℂ → ℝ := fun w ↦ max (-N) (min N (l w)) with hk
  have hkeq : ∀ w : ℂ, ‖w‖ ≤ R → k w = l w := by
    intro w hw
    have h : |l w| ≤ N := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    rw [abs_le] at h
    simp only [hk, min_eq_right h.2, max_eq_right h.1]
  have hN0 : 0 ≤ N := mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hzR)
  have hlin := hharm k (by fun_prop)
    ⟨N, fun w ↦ abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self hN0) (min_le_left _ _)⟩⟩
    fun w hw ↦ by
      have h1 : InnerProductSpace.HarmonicAt l w :=
        ((analyticAt_const.mul analyticAt_id).harmonicAt_re :)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1
      filter_upwards [isOpen_ball.mem_nhds (hR hw)] with v hv
      exact hkeq v (mem_ball_zero_iff.1 hv).le
  have hlz : l z = ‖z‖ ^ 2 := by
    simp only [hl, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have h : (fun ω ↦ k (z + B (S ω) ω)) =ᵐ[P] fun ω ↦ l (z + B (S ω) ω) := by
    filter_upwards [hR'] with ω h using hkeq _ h
  change ∫ ω, l (z + B (S ω) ω) ∂P = ‖z‖ ^ 2
  rw [← integral_congr_ae h, hlin, hkeq z hzR, hlz]

/-- **Optional stopping** at the first exit from `D`, or at the time `t`. -/
theorem IsPlanarBrownianMotion.exists_stopping {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ}
    (hD : IsOpen D) (hbd : Bornology.IsBounded D) {z : ℂ} (hz : z ∈ D) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧
      (∀ᵐ ω ∂P, (S ω : ℝ≥0∞) = min (exitTime B z D ω) t) ∧
      (∀ f : ℂ → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) → InnerProductSpace.HarmonicOnNhd f D →
        ∫ ω, f (z + B (S ω) ω) ∂P = f z) ∧
      ∫⁻ ω, ‖B (S ω) ω‖ₑ ^ 2 ∂P = 2 * ∫⁻ ω, (S ω : ℝ≥0∞) ∂P := by
  have := hB.isProbabilityMeasure
  obtain ⟨S, hSm, hBS, hSt, hmin, hdrift⟩ := exists_stopping_min hB hD z t
  obtain ⟨R, -, hDR⟩ := hbd.subset_ball_lt 0 0
  have hR : ∀ᵐ ω ∂P, ‖z + B (S ω) ω‖ ≤ R := by
    filter_upwards [hmin, hB.ae_continuous] with ω h hω
    have hcl : z + B (S ω) ω ∈ closure D :=
      mem_closure_of_le_exitTime hz hω.1 hω.2 (h.le.trans (min_le_left _ _))
    exact mem_closedBall_zero_iff.1 (closure_minimal (hDR.trans ball_subset_closedBall)
      isClosed_closedBall hcl)
  have hR1 : D ⊆ ball 0 (R + 1) := hDR.trans (ball_subset_ball (le_add_of_nonneg_right zero_le_one))
  -- the harmonic case
  have hharm : ∀ f : ℂ → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
      InnerProductSpace.HarmonicOnNhd f D → ∫ ω, f (z + B (S ω) ω) ∂P = f z := by
    intro f hf hfb hfD
    have h := hdrift f 0 hf hfb le_rfl fun y ρ _ hsub ↦ by
      simp only [zero_mul, sub_zero]
      exact setIntegral_ball_sub_eq_zero hf (hfD.mono hsub)
    simpa only [mul_zero, zero_mul, sub_zero] using h
  refine ⟨S, hSm, hBS, hmin, hharm, ?_⟩
  -- the squared modulus and the linear part
  have hBm : AEStronglyMeasurable (fun ω ↦ B (S ω) ω) P := hBS.aestronglyMeasurable
  have hSi : Integrable (fun ω ↦ (S ω : ℝ)) P :=
    Integrable.of_bound hSm.coe_nnreal_real.aestronglyMeasurable (t : ℝ)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
        exact hSt ω)
  have hR' : ∀ᵐ ω ∂P, ‖z + B (S ω) ω‖ ≤ R + 1 := by
    filter_upwards [hR] with ω h using h.trans (le_add_of_nonneg_right zero_le_one)
  have hsq := integrable_norm_sq_of_norm_le (hBm.const_add z) hR'
  set l : ℂ → ℝ := fun w ↦ (starRingEnd ℂ z * w).re with hl
  have hli : Integrable (fun ω ↦ l (z + B (S ω) ω)) P := by
    refine Integrable.of_bound ((by fun_prop : Continuous l).comp_aestronglyMeasurable
      (hBm.const_add z)) (‖z‖ * (R + 1)) ?_
    filter_upwards [hR'] with ω h
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have e1 : ∫ ω, ‖z + B (S ω) ω‖ ^ 2 ∂P = ‖z‖ ^ 2 + 2 * ∫ ω, (S ω : ℝ) ∂P :=
    integral_norm_add_sq_of_stopping hz hR1 hBS hSi hR' hdrift
  have e2 : ∫ ω, l (z + B (S ω) ω) ∂P = ‖z‖ ^ 2 :=
    integral_re_conj_mul_of_stopping hz hR1 hR' hharm
  have hpt : ∀ ω, ‖B (S ω) ω‖ ^ 2
      = ‖z + B (S ω) ω‖ ^ 2 - 2 * l (z + B (S ω) ω) + ‖z‖ ^ 2 := by
    intro ω
    simp only [hl, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im]
    ring
  have hBi : Integrable (fun ω ↦ ‖B (S ω) ω‖ ^ 2) P := by
    simp only [hpt]
    exact (hsq.sub (hli.const_mul 2)).add (integrable_const _)
  have e3 : ∫ ω, ‖B (S ω) ω‖ ^ 2 ∂P = 2 * ∫ ω, (S ω : ℝ) ∂P := by
    simp only [hpt]
    rw [integral_add (f := fun ω ↦ ‖z + B (S ω) ω‖ ^ 2 - 2 * l (z + B (S ω) ω))
        (hsq.sub (hli.const_mul 2)) (integrable_const _),
      integral_sub hsq (hli.const_mul 2), integral_const_mul, integral_const, probReal_univ,
      one_smul, e1, e2]
    ring
  rw [lintegral_enorm_sq_eq_ofReal_integral hBi, e3, lintegral_coe_eq_integral _ hSi,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- The exit time is measurable. -/
theorem IsPlanarBrownianMotion.aemeasurable_exitTime {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ}
    (hD : IsOpen D) (z : ℂ) : AEMeasurable (exitTime B z D) P := by
  have h (n : ℕ) : ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧
      ∀ᵐ ω ∂P, (S ω : ℝ≥0∞) = min (exitTime B z D ω) n := by
    obtain ⟨S, hS, -, -, hmin, -⟩ := exists_stopping_min hB hD z (n : ℝ≥0)
    exact ⟨S, hS, hmin⟩
  choose S hSm hS using h
  refine (AEMeasurable.iSup fun n ↦ (hSm n).coe_nnreal_ennreal).congr ?_
  filter_upwards [ae_all_iff.2 hS] with ω hω
  simp only [hω]
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

end PolyaTchebotarev
