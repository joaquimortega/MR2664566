/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.BrownianStopping
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# The expected exit time of Brownian motion

Lemma 5.3 of the paper (Bañuelos–Carroll) for the image of a smaller disc, and the expected exit
time from a disc. The exit point of a bounded domain is obtained as the limit of the positions at
the stopping times of `BrownianStopping`; it satisfies the mean value property of harmonic
functions, and the expected exit time is half its second moment. No stochastic integrals are used.
For `D = F '' ball 0 r` the exit point is `F Y` with `|Y| = r`, the means of the powers of `Y`
vanish, and Parseval's identity gives the series.

See `blueprint/M25_ExitTime.md`.

## Implementation notes

The orthogonality of the powers of `Y` is applied to the partial sums of the power series, followed
by dominated convergence, instead of to the double series.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℂ}

omit [MeasurableSpace Ω] in
/-- The exit time increases with the domain. -/
private lemma exitTime_mono {D D' : Set ℂ} (h : D ⊆ D') (z : ℂ) (ω : Ω) :
    exitTime B z D ω ≤ exitTime B z D' ω :=
  le_iInf₂ fun t ht ↦ iInf₂_le t (mt (@h _) ht)

omit [MeasurableSpace Ω] in
/-- A continuous path is outside the open set `D` at its exit time, if this is finite. -/
private lemma notMem_at_exitTime {D : Set ℂ} (hD : IsOpen D) {z : ℂ} {ω : Ω}
    (hc : Continuous (B · ω)) (h : exitTime B z D ω ≠ ⊤) :
    z + B (exitTime B z D ω).toNNReal ω ∉ D := by
  set s : Set ℝ≥0 := {t | z + B t ω ∉ D}
  have hne : s.Nonempty := by
    by_contra h0
    refine h (iInf₂_eq_top.2 fun t ht ↦ ?_)
    exact absurd ⟨t, ht⟩ h0
  have heq : exitTime B z D ω = ((sInf s : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_sInf hne).symm
  have hcl : IsClosed s := hD.isClosed_compl.preimage (continuous_const.add hc)
  rw [heq, ENNReal.toNNReal_coe]
  exact hcl.csInf_mem hne (OrderBot.bddBelow _)

/-- A harmonic function on a neighbourhood `U` of a compact set `K` agrees on `K` with a bounded
continuous function on the plane. -/
private lemma exists_bounded_continuous_eqOn {K U : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : ℂ → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f U) :
    ∃ g : ℂ → ℝ, Continuous g ∧ (∃ M, ∀ x, |g x| ≤ M) ∧ ∀ w ∈ K, g w = f w := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set χ : ℂ → ℝ := fun w ↦ max 0 (min 1 (2 - 2 * infDist w (K) / δ)) with hχ
  set g : ℂ → ℝ := fun w ↦ χ w * f w with hg
  have hχc : Continuous χ := by
    have := continuous_infDist_pt (K)
    fun_prop
  have hχ0 : ∀ w, w ∉ cthickening δ (K) → χ w = 0 := by
    intro w hw
    have h1 : δ < infDist w (K) := by
      rw [cthickening_eq_biUnion_closedBall _ hδ.le, hK.isClosed.closure_eq] at hw
      by_contra h
      obtain ⟨y, hy, hyd⟩ := hK.exists_infDist_eq_dist hne w
      exact hw (mem_biUnion hy (mem_closedBall.2 (hyd ▸ not_lt.1 h)))
    have h2 : 2 - 2 * infDist w (K) / δ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hδ]
      linarith
    exact max_eq_left ((min_le_right _ _).trans h2)
  have hgD : ∀ w ∈ K, g w = f w := by
    intro w hw
    have : χ w = 1 := by
      simp only [hχ, infDist_zero_of_mem hw, mul_zero, zero_div, sub_zero]
      norm_num
    simp only [hg, this, one_mul]
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    by_cases hw : w ∈ U
    · exact hχc.continuousAt.mul (hf w hw).1.continuousAt
    · have h0 : g =ᶠ[𝓝 w] fun _ ↦ 0 := by
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds
          (fun h ↦ hw (hδU h))] with v hv
        simp only [hg, hχ0 v hv, zero_mul]
      exact continuousAt_const.congr h0.symm
  have hgs : HasCompactSupport g :=
    HasCompactSupport.intro (hK.cthickening (r := δ)) fun w hw ↦ by
      simp only [hg, hχ0 w hw, zero_mul]
  obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hgc
  exact ⟨g, hgc, ⟨M, hM⟩, hgD⟩

/-- The mean value identity passes from the stopping times to the exit point. -/
private lemma integral_harmonic_exitPoint [IsProbabilityMeasure P] {D U : Set ℂ} (hD : IsOpen D)
    (hbd : Bornology.IsBounded D) (hU : IsOpen U) (hcl : closure D ⊆ U) {z : ℂ} (hz : z ∈ D)
    {S : ℕ → Ω → ℝ≥0} {τ : Ω → ℝ≥0}
    (hBS : ∀ n, AEMeasurable (fun ω ↦ B (S n ω) ω) P)
    (hharm : ∀ n, ∀ g : ℂ → ℝ, Continuous g → (∃ M, ∀ x, |g x| ≤ M) →
      InnerProductSpace.HarmonicOnNhd g D → ∫ ω, g (z + B (S n ω) ω) ∂P = g z)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B (S n ω) ω) atTop (𝓝 (B (τ ω) ω)))
    (hXfr : ∀ᵐ ω ∂P, z + B (τ ω) ω ∈ frontier D) {f : ℂ → ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f U) : ∫ ω, f (z + B (τ ω) ω) ∂P = f z := by
  obtain ⟨g, hgc, ⟨M, hM⟩, hgD⟩ := exists_bounded_continuous_eqOn hbd.isCompact_closure
    ⟨z, subset_closure hz⟩ hU hcl hf
  have hgharm : InnerProductSpace.HarmonicOnNhd g D := by
    intro w hw
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hf w (hcl (subset_closure hw)))
    filter_upwards [hD.mem_nhds hw] with v hv using hgD v (subset_closure hv)
  have h1 : Tendsto (fun n ↦ ∫ ω, g (z + B (S n ω) ω) ∂P) atTop
      (𝓝 (∫ ω, g (z + B (τ ω) ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ hgc.comp_aestronglyMeasurable ((hBS n).const_add z).aestronglyMeasurable)
      (integrable_const _) (fun _ ↦ ae_of_all _ fun _ ↦ hM _) ?_
    filter_upwards [hlim] with ω h
    exact (hgc.tendsto _).comp (h.const_add z)
  have h2 (n : ℕ) : ∫ ω, g (z + B (S n ω) ω) ∂P = g z :=
    hharm n g hgc ⟨M, hM⟩ hgharm
  simp only [h2] at h1
  rw [← hgD z (subset_closure hz), tendsto_nhds_unique tendsto_const_nhds h1]
  refine integral_congr_ae ?_
  filter_upwards [hXfr] with ω h using (hgD _ (frontier_subset_closure h)).symm

/-- **The exit point** of a bounded domain. -/
theorem IsPlanarBrownianMotion.exists_exitPoint {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D U : Set ℂ}
    (hD : IsOpen D) (hbd : Bornology.IsBounded D) (hU : IsOpen U) (hcl : closure D ⊆ U) {z : ℂ}
    (hz : z ∈ D) :
    ∃ X : Ω → ℂ, AEMeasurable X P ∧ (∀ᵐ ω ∂P, X ω ∈ frontier D) ∧
      (∀ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f U → ∫ ω, f (X ω) ∂P = f z) ∧
      ∫⁻ ω, exitTime B z D ω ∂P = 2⁻¹ * ∫⁻ ω, ‖X ω - z‖ₑ ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  choose S hSm hBS hmin hharm hsq using fun n : ℕ ↦ hB.exists_stopping hD hbd hz (n : ℝ≥0)
  obtain ⟨R, -, hDR⟩ := hbd.subset_ball_lt 0 0
  have hclR : closure D ⊆ closedBall 0 R :=
    closure_minimal (hDR.trans ball_subset_closedBall) isClosed_closedBall
  have hmem : ∀ᵐ ω ∂P, ∀ n, z + B (S n ω) ω ∈ closure D := by
    filter_upwards [hB.ae_continuous, ae_all_iff.2 hmin] with ω hω h n
    exact mem_closure_of_le_exitTime hz hω.1 hω.2 ((h n).le.trans (min_le_left _ _))
  have hbound : ∀ᵐ ω ∂P, ∀ n, ‖B (S n ω) ω‖ₑ ^ 2 ≤ ENNReal.ofReal (R + R) ^ 2 := by
    filter_upwards [hmem] with ω h n
    refine pow_le_pow_left ?_ 2
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mem_closedBall_zero_iff.1 (hclR (h n))
    have h2 := mem_closedBall_zero_iff.1 (hclR (subset_closure hz))
    calc ‖B (S n ω) ω‖ = ‖z + B (S n ω) ω - z‖ := by rw [add_sub_cancel_left]
      _ ≤ R + R := (norm_sub_le _ _).trans (add_le_add h1 h2)
  -- the exit time is the increasing limit of the stopping times
  have hsup : ∀ᵐ ω ∂P, Monotone (fun n ↦ (S n ω : ℝ≥0∞)) ∧
      ⨆ n, (S n ω : ℝ≥0∞) = exitTime B z D ω := by
    filter_upwards [ae_all_iff.2 hmin] with ω h
    simp only [h]
    refine ⟨fun m n hmn ↦ min_le_min le_rfl (by exact_mod_cast hmn), ?_⟩
    simp only [ENNReal.coe_natCast]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hmct : Tendsto (fun n ↦ ∫⁻ ω, (S n ω : ℝ≥0∞) ∂P) atTop
      (𝓝 (∫⁻ ω, exitTime B z D ω ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hSm n).coe_nnreal_ennreal)
      (hsup.mono fun ω h ↦ h.1) (hsup.mono fun ω h ↦ h.2 ▸ tendsto_atTop_iSup h.1)
  have hhalf (n : ℕ) : ∫⁻ ω, (S n ω : ℝ≥0∞) ∂P = 2⁻¹ * ∫⁻ ω, ‖B (S n ω) ω‖ₑ ^ 2 ∂P := by
    rw [hsq n, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hconst : ∫⁻ _, ENNReal.ofReal (R + R) ^ 2 ∂P ≠ ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hfin : ∫⁻ ω, exitTime B z D ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) hconst)
      (le_of_tendsto' hmct fun n ↦ ?_)
    rw [hhalf n]
    exact mul_le_mul_right (lintegral_mono_ae (hbound.mono fun ω h ↦ h n)) _
  have hlt : ∀ᵐ ω ∂P, exitTime B z D ω < ⊤ :=
    ae_lt_top' (hB.aemeasurable_exitTime hD z) hfin
  -- the exit point
  set τ : Ω → ℝ≥0 := fun ω ↦ (exitTime B z D ω).toNNReal with hτ
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, S n ω = τ ω := by
    filter_upwards [hlt, ae_all_iff.2 hmin] with ω h hm
    obtain ⟨N, hN⟩ := exists_nat_ge (τ ω)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : exitTime B z D ω ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal h.ne]
      exact ENNReal.coe_le_coe.2 (hN.trans (by exact_mod_cast hn))
    have h2 := hm n
    rw [min_eq_left h1] at h2
    rw [hτ]
    simp only [← h2, ENNReal.toNNReal_coe]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B (S n ω) ω) atTop (𝓝 (B (τ ω) ω)) := by
    filter_upwards [hev] with ω h
    exact tendsto_const_nhds.congr' (h.mono fun n hn ↦ by simp only [hn])
  have hBτ : AEMeasurable (fun ω ↦ B (τ ω) ω) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hBS hlim
  have hXfr : ∀ᵐ ω ∂P, z + B (τ ω) ω ∈ frontier D := by
    filter_upwards [hB.ae_continuous, hlt] with ω hω h
    rw [hD.frontier_eq]
    refine ⟨mem_closure_of_le_exitTime hz hω.1 hω.2 ?_, notMem_at_exitTime hD hω.1 h.ne⟩
    exact (ENNReal.coe_toNNReal h.ne).le
  refine ⟨fun ω ↦ z + B (τ ω) ω, hBτ.const_add z, hXfr, fun f hf ↦
    integral_harmonic_exitPoint hD hbd hU hcl hz hBS hharm hlim hXfr hf, ?_⟩
  · have hdct : Tendsto (fun n ↦ ∫⁻ ω, ‖B (S n ω) ω‖ₑ ^ 2 ∂P) atTop
        (𝓝 (∫⁻ ω, ‖B (τ ω) ω‖ₑ ^ 2 ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal (R + R) ^ 2)
        (fun n ↦ (hBS n).eNorm.pow_const 2) (fun n ↦ hbound.mono fun ω h ↦ h n) hconst ?_
      filter_upwards [hlim] with ω h
      exact ((ENNReal.continuous_pow 2).tendsto _).comp h.eNorm
    simp only [add_sub_cancel_left]
    refine tendsto_nhds_unique hmct ?_
    simp only [hhalf]
    exact ENNReal.Tendsto.const_mul hdct (Or.inr (ENNReal.inv_ne_top.2 two_ne_zero))

/-- The exit times of an increasing exhaustion. -/
theorem IsPlanarBrownianMotion.lintegral_exitTime_iUnion {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : ℕ → Set ℂ}
    (hD : ∀ k, IsOpen (D k)) (hDm : Monotone D) (z : ℂ) :
    ∫⁻ ω, exitTime B z (⋃ k, D k) ω ∂P = ⨆ k, ∫⁻ ω, exitTime B z (D k) ω ∂P := by
  have hpath : ∀ᵐ ω ∂P, Monotone (fun k ↦ exitTime B z (D k) ω) ∧
      exitTime B z (⋃ k, D k) ω = ⨆ k, exitTime B z (D k) ω := by
    filter_upwards [hB.ae_continuous] with ω hω
    have hm : Monotone fun k ↦ exitTime B z (D k) ω :=
      fun i j hij ↦ exitTime_mono (hDm hij) z ω
    refine ⟨hm, le_antisymm (le_of_not_gt fun hlt ↦ ?_)
      (iSup_le fun k ↦ exitTime_mono (subset_iUnion D k) z ω)⟩
    set T := ⨆ k, exitTime B z (D k) ω
    have hTt : T ≠ ⊤ := hlt.ne_top
    have hfin (k : ℕ) : exitTime B z (D k) ω ≠ ⊤ :=
      ne_top_of_le_ne_top hTt (le_iSup (fun k ↦ exitTime B z (D k) ω) k)
    have hmemT : z + B T.toNNReal ω ∈ ⋃ k, D k := by
      by_contra h
      refine hlt.not_ge ?_
      rw [← ENNReal.coe_toNNReal hTt]
      exact iInf₂_le T.toNNReal h
    obtain ⟨m, hm'⟩ := mem_iUnion.1 hmemT
    have hτ : Tendsto (fun k ↦ (exitTime B z (D k) ω).toNNReal) atTop (𝓝 T.toNNReal) :=
      (ENNReal.tendsto_toNNReal hTt).comp (tendsto_atTop_iSup hm)
    have hev := (((hω.1.tendsto _).comp hτ).const_add z).eventually ((hD m).mem_nhds hm')
    obtain ⟨k, hk, hkm⟩ := (hev.and (eventually_ge_atTop m)).exists
    exact notMem_at_exitTime (hD k) hω.1 (hfin k) (hDm hkm hk)
  rw [lintegral_congr_ae (hpath.mono fun ω h ↦ h.2),
    lintegral_iSup' (fun k ↦ hB.aemeasurable_exitTime (hD k) z) (hpath.mono fun ω h ↦ h.1)]

/-- The preimage `Y` in the circle `|y| = r` of the exit point of `F '' ball 0 r`: the means of
its powers vanish. -/
private lemma exists_preimage_exitPoint [IsProbabilityMeasure P] {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hinj : InjOn F (ball 0 1)) {r : ℝ}
    (hr1 : r < 1) (hD : IsOpen (F '' ball 0 r))
    (hclK : closure (F '' ball 0 r) ⊆ F '' closedBall 0 r) {X : Ω → ℂ} (hXm : AEMeasurable X P)
    (hXfr : ∀ᵐ ω ∂P, X ω ∈ frontier (F '' ball 0 r))
    (hXh : ∀ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f (F '' ball 0 1) →
      ∫ ω, f (X ω) ∂P = f (F 0)) :
    ∃ Y : Ω → ℂ, AEMeasurable Y P ∧ (∀ᵐ ω ∂P, ‖Y ω‖ = r ∧ F (Y ω) = X ω) ∧
      ∀ k ≠ 0, ∫ ω, Y ω ^ k ∂P = 0 := by
  have hrU : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  set D := F '' ball 0 r
  set U := F '' ball 0 1
  have hU : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hF hinj
  set G := Function.invFunOn F (ball 0 1)
  have hGd : DifferentiableOn ℂ G U := DifferentiableOn.invFunOn hF isOpen_ball hinj
  have hG0 : G (F 0) = 0 := hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
  classical
  set Y : Ω → ℂ := fun ω ↦ U.piecewise G (fun _ ↦ 0) (X ω)
  have hYm : AEMeasurable Y P :=
    (hGd.continuousOn.measurable_piecewise continuousOn_const
      hU.measurableSet).comp_aemeasurable hXm
  have hYX : ∀ᵐ ω ∂P, ‖Y ω‖ = r ∧ F (Y ω) = X ω ∧ X ω ∈ U ∧ Y ω = G (X ω) := by
    filter_upwards [hXfr] with ω h
    rw [hD.frontier_eq] at h
    obtain ⟨y, hy, hyX⟩ := hclK h.1
    have hyr : ‖y‖ = r := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hy) (le_of_not_gt fun hlt ↦ h.2 ?_)
      exact ⟨y, mem_ball_zero_iff.2 hlt, hyX⟩
    have hXU : X ω ∈ U := ⟨y, hrU hy, hyX⟩
    have hYG : Y ω = G (X ω) := piecewise_eq_of_mem _ _ _ hXU
    have hGX : G (X ω) = y := by
      rw [← hyX]
      exact hinj.leftInvOn_invFunOn (hrU hy)
    rw [hYG, hGX]
    exact ⟨hyr, hyX, hXU, rfl⟩
  have hYi (k : ℕ) : Integrable (fun ω ↦ Y ω ^ k) P := by
    refine Integrable.of_bound (hYm.pow_const k).aestronglyMeasurable (r ^ k) ?_
    filter_upwards [hYX] with ω h
    rw [norm_pow, h.1]
  -- the means of the powers
  have hmean (k : ℕ) (hk : k ≠ 0) : ∫ ω, Y ω ^ k ∂P = 0 := by
    have han : ∀ w ∈ U, AnalyticAt ℂ (fun w ↦ G w ^ k) w :=
      fun w hw ↦ (hGd.analyticOnNhd hU w hw).pow k
    have h0 : G (F 0) ^ k = 0 := by rw [hG0, zero_pow hk]
    have hre : ∫ ω, (Y ω ^ k).re ∂P = 0 := by
      have h := hXh (fun w ↦ (G w ^ k).re) fun w hw ↦ (han w hw).harmonicAt_re
      rw [h0, Complex.zero_re] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [hYX] with ω hω
      rw [hω.2.2.2]
    have him : ∫ ω, (Y ω ^ k).im ∂P = 0 := by
      have h := hXh (fun w ↦ (G w ^ k).im) fun w hw ↦ (han w hw).harmonicAt_im
      rw [h0, Complex.zero_im] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [hYX] with ω hω
      rw [hω.2.2.2]
    refine Complex.ext ?_ ?_
    · have h := integral_re (hYi k)
      simp only [RCLike.re_to_complex] at h
      rw [← h, hre, Complex.zero_re]
    · have h := integral_im (hYi k)
      simp only [RCLike.im_to_complex] at h
      rw [← h, him, Complex.zero_im]
  exact ⟨Y, hYm, hYX.mono fun ω h ↦ ⟨h.1, h.2.1⟩, hmean⟩

/-- Orthogonality: if `|Y| = r` and the means of the powers of `Y` vanish, then the second moment
of a polynomial in `Y` without constant term is given by Parseval's identity. -/
private lemma integral_norm_sum_mul_pow_sq [IsProbabilityMeasure P] {Y : Ω → ℂ}
    (hYm : AEMeasurable Y P) {r : ℝ} (hY : ∀ᵐ ω ∂P, ‖Y ω‖ = r)
    (hmean : ∀ k ≠ 0, ∫ ω, Y ω ^ k ∂P = 0) (a : ℕ → ℂ) (N : ℕ) :
    ∫ ω, ‖∑ n ∈ Finset.range N, a n * Y ω ^ (n + 1)‖ ^ 2 ∂P
      = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * (n + 1)) := by
  set c : ℕ → ℕ → Ω → ℂ := fun n l ω ↦ Y ω ^ n * starRingEnd ℂ (Y ω ^ l) with hc
  have hci (n l : ℕ) : Integrable (c n l) P := by
    refine Integrable.of_bound ((hYm.pow_const n).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (hYm.pow_const l).aestronglyMeasurable)) (r ^ n * r ^ l) ?_
    filter_upwards [hY] with ω h
    rw [hc]
    simp only [norm_mul, Complex.norm_conj, norm_pow, h, le_refl]
  have horth_gt (n l : ℕ) (h : l < n) : ∫ ω, c n l ω ∂P = 0 := by
    have e : c n l =ᵐ[P] fun ω ↦ ((r : ℂ) ^ 2) ^ l * Y ω ^ (n - l) := by
      filter_upwards [hY] with ω hω
      have h2 : Y ω * starRingEnd ℂ (Y ω) = (r : ℂ) ^ 2 := by rw [Complex.mul_conj', hω]
      simp only [hc, map_pow]
      rw [← h2, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [integral_congr_ae e, integral_const_mul, hmean _ (Nat.sub_ne_zero_of_lt h), mul_zero]
  have horth (n l : ℕ) : ∫ ω, c n l ω ∂P = if n = l then (r : ℂ) ^ (2 * n) else 0 := by
    split_ifs with h
    · subst h
      have e : c n n =ᵐ[P] fun _ ↦ (r : ℂ) ^ (2 * n) := by
        filter_upwards [hY] with ω hω
        simp only [hc, Complex.mul_conj', norm_pow, hω, Complex.ofReal_pow, ← pow_mul,
          mul_comm n]
      rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
    rcases lt_or_gt_of_ne h with h | h
    · have e : (fun ω ↦ c n l ω) = fun ω ↦ starRingEnd ℂ (c l n ω) := by
        ext ω
        simp only [hc, map_mul, Complex.conj_conj, mul_comm]
      rw [e, integral_conj, horth_gt l n h, map_zero]
    · exact horth_gt n l h
  apply Complex.ofReal_injective
  have e (ω : Ω) : ((‖∑ n ∈ Finset.range N, a n * Y ω ^ (n + 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ l ∈ Finset.range N,
      a n * starRingEnd ℂ (a l) * c (n + 1) (l + 1) ω := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hc, map_mul]
    ring
  have hi (n l : ℕ) :
      Integrable (fun ω ↦ a n * starRingEnd ℂ (a l) * c (n + 1) (l + 1) ω) P :=
    (hci _ _).const_mul _
  rw [← integral_complex_ofReal]
  simp only [e]
  rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun l _ ↦ hi n l,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hi n l]
  simp only [integral_const_mul, horth, Nat.add_right_cancel_iff, mul_ite, mul_zero,
    Finset.sum_ite_eq, ite_eq_left hn, Complex.mul_conj']
  push_cast
  ring

/-- Lemma 5.3 in the image of a smaller disc. -/
theorem IsPlanarBrownianMotion.lintegral_exitTime_ball {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hinj : InjOn F (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ ω, exitTime B (F 0) (F '' ball 0 r) ω ∂P =
      2⁻¹ * ∑' n : ℕ, ENNReal.ofReal
        (‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ ^ 2 * r ^ (2 * (n + 1))) := by
  have := hB.isProbabilityMeasure
  obtain ⟨hr0, hr1⟩ := hr
  have hrU : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hrD : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_closedBall.trans hrU
  set D := F '' ball 0 r
  set U := F '' ball 0 1
  have hD : IsOpen D := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hF.mono hrD) (hinj.mono hrD)
  have hU : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hF hinj
  have hK : IsCompact (F '' closedBall 0 r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hF.continuousOn.mono hrU)
  have hDK : D ⊆ F '' closedBall 0 r := image_mono ball_subset_closedBall
  have hclK : closure D ⊆ F '' closedBall 0 r := closure_minimal hDK hK.isClosed
  have hz : F 0 ∈ D := mem_image_of_mem F (mem_ball_self hr0)
  obtain ⟨X, hXm, hXfr, hXh, hXe⟩ := hB.exists_exitPoint hD (hK.isBounded.subset hDK) hU
    (hclK.trans (image_mono hrU)) hz
  -- the preimage of the exit point
  obtain ⟨Y, hYm, hY, hmean⟩ := exists_preimage_exitPoint hF hinj hr1 hD hclK hXm hXfr hXh
  have hYr : ∀ᵐ ω ∂P, ‖Y ω‖ = r := hY.mono fun ω h ↦ h.1
  -- the power series
  set a : ℕ → ℂ := fun n ↦ iteratedDeriv (n + 1) F 0 / (n + 1).factorial with ha
  have hser : ∀ y ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * y ^ (n + 1)) (F y - F 0) := by
    intro y hy
    have h := Complex.hasSum_taylorSeries_on_ball hF hy
    rw [← hasSum_nat_add_iff' 1] at h
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, iteratedDeriv_zero, sub_zero, smul_eq_mul, one_mul] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [ha]
    ring
  have hsum : Summable fun n ↦ ‖a n‖ * r ^ (n + 1) := by
    have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h := (hser (r : ℂ) (hrU (mem_closedBall_zero_iff.2 hrn.le))).summable.norm
    simpa only [norm_mul, norm_pow, hrn] using h
  set Q : ℕ → Ω → ℂ := fun N ω ↦ ∑ n ∈ Finset.range N, a n * Y ω ^ (n + 1)
  have hQm (N : ℕ) : AEStronglyMeasurable (Q N) P :=
    (Finset.aemeasurable_fun_sum _ fun n _ ↦
      (hYm.pow_const (n + 1)).const_mul (a n)).aestronglyMeasurable
  have hQsq (N : ℕ) : ∫ ω, ‖Q N ω‖ ^ 2 ∂P
      = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * (n + 1)) :=
    integral_norm_sum_mul_pow_sq hYm hYr hmean a N
  set M : ℝ := ∑' n, ‖a n‖ * r ^ (n + 1)
  have hlim : Tendsto (fun N ↦ ∫ ω, ‖Q N ω‖ ^ 2 ∂P) atTop (𝓝 (∫ ω, ‖X ω - F 0‖ ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun N ↦ (hQm N).norm.pow 2) (integrable_const _) (fun N ↦ ?_) ?_
    · filter_upwards [hYr] with ω h
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
      simp only [norm_mul, norm_pow, h]
      exact hsum.sum_le_tsum _ fun n _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)
    · filter_upwards [hY] with ω h
      have h1 := (hser (Y ω) (hrU (mem_closedBall_zero_iff.2 h.1.le))).tendsto_sum_nat
      rw [h.2] at h1
      exact h1.norm.pow 2
  simp only [hQsq] at hlim
  have hnn (n : ℕ) : 0 ≤ ‖a n‖ ^ 2 * r ^ (2 * (n + 1)) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _)
  have htsum := (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 hlim
  have hXi : Integrable (fun ω ↦ ‖X ω - F 0‖ ^ 2) P := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine Integrable.of_bound ((hXm.sub_const _).norm.pow_const 2).aestronglyMeasurable
      ((R + ‖F 0‖) ^ 2) ?_
    filter_upwards [hXfr] with ω h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) 2
    exact hR _ (hclK (frontier_subset_closure h))
  rw [hXe, lintegral_enorm_sq_eq_ofReal_integral hXi, ← htsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hnn htsum.summable]

/-- The expected exit time from a disc. -/
theorem lintegral_exitTime_ball_eq_aux {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ}
    {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫⁻ ω, exitTime B z (ball 0 R) ω ∂P = ENNReal.ofReal ((R ^ 2 - ‖z‖ ^ 2) / 2) := by
  have := hB.isProbabilityMeasure
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 hz
  have hR : 0 < R := (norm_nonneg z).trans_lt hzR
  obtain ⟨X, hXm, hXfr, hXh, hXe⟩ := hB.exists_exitPoint isOpen_ball isBounded_ball isOpen_univ
    (subset_univ _) hz
  have hX : ∀ᵐ ω ∂P, ‖X ω‖ = R := by
    filter_upwards [hXfr] with ω h
    rwa [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at h
  have hXi : Integrable X P :=
    Integrable.of_bound hXm.aestronglyMeasurable R (hX.mono fun ω h ↦ h.le)
  have hre : ∫ ω, (X ω).re ∂P = z.re :=
    hXh (fun w ↦ w.re) fun _ _ ↦ analyticAt_id.harmonicAt_re
  have him : ∫ ω, (X ω).im ∂P = z.im :=
    hXh (fun w ↦ w.im) fun _ _ ↦ analyticAt_id.harmonicAt_im
  have hri : Integrable (fun ω ↦ 2 * z.re * (X ω).re) P := hXi.re.const_mul _
  have hii : Integrable (fun ω ↦ 2 * z.im * (X ω).im) P := hXi.im.const_mul _
  have e : (fun ω ↦ ‖X ω - z‖ ^ 2)
      =ᵐ[P] fun ω ↦ R ^ 2 + ‖z‖ ^ 2 - (2 * z.re * (X ω).re + 2 * z.im * (X ω).im) := by
    filter_upwards [hX] with ω h
    rw [← h]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hi : Integrable (fun ω ↦ ‖X ω - z‖ ^ 2) P :=
    ((integrable_const _).sub (hri.add hii)).congr e.symm
  have hval : ∫ ω, ‖X ω - z‖ ^ 2 ∂P = R ^ 2 - ‖z‖ ^ 2 := by
    rw [integral_congr_ae e, integral_sub (g := fun ω ↦ 2 * z.re * (X ω).re
        + 2 * z.im * (X ω).im) (integrable_const _) (hri.add hii),
      integral_add hri hii, integral_const_mul, integral_const_mul, hre, him, integral_const,
      probReal_univ, one_smul, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hXe, lintegral_enorm_sq_eq_ofReal_integral hi, hval, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

end PolyaTchebotarev
