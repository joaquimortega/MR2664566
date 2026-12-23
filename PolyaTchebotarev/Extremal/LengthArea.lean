/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.QuadraticDifferential
public import PolyaTchebotarev.Capacity.Problems
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Weldings are extremal

Comparison of areas in the metric `|q| |dw|²`: an exterior welding has the smallest residue among
the exterior maps that omit the images of its leaves, and it is the only one up to rotations.

See `blueprint/M17_LengthArea.md`.

## The argument

* Both theorems use `IsExteriorWelding.exists_density`: the density `p z = z² q (G z) G' z²`, with
  `p 0 = 1`, and the upper bound `∫_{ε<|z|<1} |p| |z|⁻² ≤ 2π log (1 / (κ ε))` for `κ |d| < |c|`.
* The integrals are written as lower integrals in polar coordinates (`setLIntegral_annulus`).
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

namespace IsExteriorMap

variable {G : ℂ → ℂ} {d : ℂ}

/-- `z G z → d`, `z G' z / G z → -1`, and `1 / G` extends holomorphically to `0`. -/
private lemma local_data (h : IsExteriorMap G d) :
    Tendsto (fun z ↦ z * G z) (𝓝[≠] 0) (𝓝 d) ∧
    Tendsto (fun z ↦ z * deriv G z / G z) (𝓝[≠] 0) (𝓝 (-1)) ∧
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = d⁻¹ ∧
      ∀ᶠ z in 𝓝[≠] 0, ψ z = (G z)⁻¹ := by
  obtain ⟨hd, k, hk, hGk⟩ := h.hasSimplePole
  have hkan : AnalyticAt ℂ k 0 := hk.analyticAt (ball_mem_nhds _ one_pos)
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * G z = d + z * k z ∧
      z ^ 2 * deriv G z = -d + z ^ 2 * deriv k z := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds (0 : ℂ) one_pos) {0}] with z hz
    have hz0 : z ≠ 0 := hz.2
    refine ⟨by rw [hGk z hz]; field_simp, ?_⟩
    have he : G =ᶠ[𝓝 z] fun y ↦ d * y⁻¹ + k y := by
      filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with y hy
      rw [hGk y hy, div_eq_mul_inv]
    have hder : HasDerivAt (fun y ↦ d * y⁻¹ + k y) (d * -(z ^ 2)⁻¹ + deriv k z) z :=
      ((hasDerivAt_inv hz0).const_mul d).add
        (hk.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt
    rw [he.deriv_eq, hder.deriv]
    field_simp
  have hcont : Tendsto (fun z ↦ d + z * k z) (𝓝[≠] 0) (𝓝 d) := by
    have : ContinuousAt (fun z ↦ d + z * k z) 0 :=
      continuousAt_const.add (continuousAt_id.mul hkan.continuousAt)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z ↦ z * G z) (𝓝[≠] 0) (𝓝 d) :=
    hcont.congr' (hev.mono fun z hz ↦ hz.1.symm)
  refine ⟨h1, ?_, fun z ↦ z / (d + z * k z), ?_, by simp, ?_, ?_⟩
  · have h2 : Tendsto (fun z ↦ -d + z ^ 2 * deriv k z) (𝓝[≠] 0) (𝓝 (-d)) := by
      have : ContinuousAt (fun z ↦ -d + z ^ 2 * deriv k z) 0 :=
        continuousAt_const.add ((continuousAt_id.pow 2).mul hkan.deriv.continuousAt)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h2.div h1 hd
    rw [neg_div, div_self hd] at h3
    refine h3.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hz0
    have hz0 : z ≠ 0 := hz0
    rw [Pi.div_apply, ← hz.2, pow_two, mul_assoc, mul_div_mul_left _ _ hz0]
  · exact analyticAt_id.div (analyticAt_const.add (analyticAt_id.mul hkan)) (by simpa using hd)
  · have hden : HasDerivAt (fun z ↦ d + z * k z) (1 * k 0 + 0 * deriv k 0) 0 :=
      ((hasDerivAt_id 0).mul hkan.differentiableAt.hasDerivAt).const_add d
    have := (hasDerivAt_id (0 : ℂ)).fun_div hden (by simpa using hd)
    refine this.deriv.trans ?_
    simp only [id_eq, zero_mul, add_zero, sub_zero, one_mul]
    field_simp
  · filter_upwards [hev, self_mem_nhdsWithin] with z hz hz0
    rw [← hz.1, div_mul_cancel_left₀ hz0]

/-- The large values are taken near the pole. -/
private lemma eventually_exists_preimage (h : IsExteriorMap G d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in Bornology.cobounded ℂ, ∃ z ∈ ball (0 : ℂ) 1 \ {0}, ‖z‖ < ε ∧ G z = w := by
  obtain ⟨-, -, ψ, hψ, hψ0, hψd, hev⟩ := h.local_data
  have hs : HasStrictDerivAt ψ d⁻¹ 0 := hψd ▸ hψ.hasStrictDerivAt
  have hmap := hs.map_nhds_eq (inv_ne_zero h.hasSimplePole.1)
  rw [hψ0] at hmap
  have hW : {z : ℂ | ‖z‖ < ε ∧ ‖z‖ < 1 ∧ (z ≠ 0 → ψ z = (G z)⁻¹)} ∈ 𝓝 (0 : ℂ) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < ε :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    exact h1.and (h2.and (eventually_nhdsWithin_iff.1 hev))
  have himg := image_mem_map (m := ψ) hW
  rw [hmap] at himg
  have h0 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 := Bornology.eventually_ne_cobounded 0
  filter_upwards [tendsto_inv₀_cobounded.eventually himg, h0] with w hw hw0
  obtain ⟨z, ⟨hz1, hz2, hz3⟩, he⟩ := hw
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [hψ0] at he
    exact hw0 (inv_eq_zero.1 he.symm)
  refine ⟨z, ⟨mem_ball_zero_iff.2 hz2, hz0⟩, hz1, ?_⟩
  exact inv_injective ((hz3 hz0).symm.trans he)

private lemma isOpen_image (h : IsExteriorMap G d) {s : Set ℂ} (hs : IsOpen s)
    (hsub : s ⊆ ball (0 : ℂ) 1 \ {0}) : IsOpen (G '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have han : AnalyticAt ℂ G z := h.differentiableOn.analyticAt
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hsub hz))
  rw [← han.hasStrictDerivAt.map_nhds_eq (h.deriv_ne_zero (hsub hz))]
  exact image_mem_map (hs.mem_nhds hz)

end IsExteriorMap

/-- The integral on an annulus in polar coordinates. -/
private lemma setLIntegral_annulus {g : ℂ → ℝ≥0∞} (hg : Measurable g) {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, g z / ‖z‖ₑ ^ 2 =
      ∫⁻ r in Ioo a b, (∫⁻ θ in Ioo (-π) π, g (r * cis θ)) / ENNReal.ofReal r := by
  set A := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hf : Measurable (A.indicator fun z ↦ g z / ‖z‖ₑ ^ 2) :=
    (hg.div (measurable_eNorm.pow_const 2)).indicator hA
  have h1 : ∀ r ∈ Ioi (0 : ℝ), TauCeti.circleLIntegral (A.indicator fun z ↦ g z / ‖z‖ₑ ^ 2) 0 r =
      (Ioo a b).indicator
        (fun r : ℝ ↦ (∫⁻ θ in Ioo (-π) π, g (r * cis θ)) / ENNReal.ofReal r) r := by
    intro r (hr : 0 < r)
    have hr' : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
    have hc : ∀ θ, circleMap 0 r θ = r * cis θ := fun θ ↦ by simp [circleMap, cis]
    have hn : ∀ θ, ‖(r : ℂ) * cis θ‖ = r := fun θ ↦ by
      rw [norm_mul, norm_cis, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hmem : ∀ θ, (r : ℂ) * cis θ ∈ A ↔ r ∈ Ioo a b := fun θ ↦ by
      simp only [A, mem_ofPred_eq, hn, mem_Ioo]
    simp only [TauCeti.circleLIntegral_def, hc, indicator, hmem]
    split_ifs
    · simp only [← ofReal_norm, hn, div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (pow_ne_zero 2 hr')), pow_two,
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        mul_left_comm, ← mul_assoc (ENNReal.ofReal r),
        ENNReal.mul_inv_cancel hr' ENNReal.ofReal_ne_top, one_mul]
    · simp
  have h2 : Ioo a b ∩ Ioi 0 = Ioo a b :=
    inter_eq_left.2 fun r (hr : r ∈ Ioo a b) ↦ mem_Ioi.2 (ha.trans_lt hr.1)
  rw [← lintegral_indicator hA, ← TauCeti.lintegral_circleLIntegral_eq_lintegral hf 0,
    setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_indicator measurableSet_Ioo, h2]

private lemma lintegral_ofReal_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (2 * π / r) = ENNReal.ofReal (2 * π * Real.log (b / a)) := by
  have hpos : ∀ r ∈ Icc a b, 0 < r := fun r hr ↦ ha.trans_le hr.1
  have hint : IntegrableOn (fun r : ℝ ↦ 2 * π / r) (Ioo a b) :=
    (continuousOn_const.div continuousOn_id fun r hr ↦ (hpos r hr).ne').integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos ha (ha.trans_le hab), div_eq_mul_inv]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact div_nonneg (by positivity) (ha.trans hr.1).le

private lemma setLIntegral_annulus_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, (‖z‖ₑ ^ 2)⁻¹ =
      ENNReal.ofReal (2 * π * Real.log (b / a)) := by
  have h := setLIntegral_annulus (g := fun _ ↦ 1) measurable_const (b := b) ha.le
  simp only [one_div] at h
  rw [h, ← lintegral_ofReal_div ha hab]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := ha.trans hr.1
  simp only [setLIntegral_const, one_mul, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  rw [ENNReal.ofReal_div_of_pos hr0]

/-- The mean of `‖p‖` on the circle of radius `r`, times `2π`. -/
private def meanNorm (p : ℂ → ℂ) (r : ℝ) : ℝ := ∫ θ in -π..π, ‖p (r * cis θ)‖

section Density

variable {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1))
include hp

omit hp in
private lemma ofReal_mul_cis_mem {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * cis θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr.1]
  exact hr.2

private lemma continuous_on_circle {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun θ ↦ p (r * cis θ) :=
  hp.continuousOn.comp_continuous (continuous_const.mul continuous_cis)
    (ofReal_mul_cis_mem hr)

private lemma integral_on_circle {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ θ in -π..π, p (r * cis θ) = (2 * π : ℝ) • p 0 := by
  have h1 : Real.circleAverage p 0 r = p 0 := by
    refine DiffContOnCl.circleAverage ?_
    rw [abs_of_nonneg hr.1]
    exact (hp.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hr.2))).diffContOnCl
  have h2 : Function.Periodic (fun θ ↦ p (r * cis θ)) (2 * π) := fun θ ↦ by
    simp only [cis_add_two_pi]
  have h3 := h2.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h3
  rw [h3, ← h1, Real.circleAverage_def, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [circleMap, cis]

private lemma two_pi_le_meanNorm (h0 : p 0 = 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    2 * π ≤ meanNorm p r := by
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun θ ↦ p (r * cis θ)) (a := -π) (b := π) (by linarith [Real.pi_pos])
  rw [integral_on_circle hp hr, h0, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos] at h
  exact h

private lemma continuousOn_meanNorm {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    ContinuousOn (meanNorm p) (Icc a b) := by
  have hsub : ∀ r ∈ Icc a b, r ∈ Ico (0 : ℝ) 1 := fun r hr ↦ ⟨ha.trans hr.1, hr.2.trans_lt hb⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (r : Icc a b) θ ↦ ‖p ((r : ℝ) * cis θ)‖) ?_ _ _
  refine (hp.continuousOn.comp_continuous ?_ fun x ↦
    ofReal_mul_cis_mem (hsub _ x.1.property) _).norm
  exact (continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
    (continuous_cis.comp continuous_snd)

private lemma lintegral_meanNorm {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫⁻ θ in Ioo (-π) π, ‖p (r * cis θ)‖ₑ = ENNReal.ofReal (meanNorm p r) := by
  have hc := (continuous_on_circle hp hr).norm
  rw [meanNorm, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (ae_of_all _ fun _ ↦ norm_nonneg _)]
  simp only [ofReal_norm]

private lemma le_lintegral_meanNorm (h0 : p 0 = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) : ENNReal.ofReal (2 * π * Real.log (b / a)) ≤
      ∫⁻ r in Ioo a b, ENNReal.ofReal (meanNorm p r / r) := by
  rw [← lintegral_ofReal_div ha hab]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
  have hr0 : 0 < r := ha.trans hr.1
  exact div_le_div_of_nonneg_right
    (two_pi_le_meanNorm hp h0 ⟨hr0.le, hr.2.trans_le hb⟩) hr0.le

end Density

/-- `z² q (G z) G' z² → 1` at the origin: near infinity `w² q w → 1`, and `z G' z / G z → -1`. -/
private lemma tendsto_density {F G q : ℂ → ℂ} {c d : ℂ} (hF : IsExteriorMap F c)
    (hG : IsExteriorMap G d)
    (hqF : ∀ u ∈ ball (0 : ℂ) 1 \ {0}, q (F u) * (u * deriv F u) ^ 2 = 1) :
    Tendsto (fun z ↦ z ^ 2 * q (G z) * deriv G z ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  obtain ⟨-, hGlog, -⟩ := hG.local_data
  obtain ⟨-, hFlog, -⟩ := hF.local_data
  have hGinf : Tendsto G (𝓝[≠] 0) (Bornology.cobounded ℂ) := hG.tendsto_zero
  have hq_inf : Tendsto (fun w ↦ w ^ 2 * q w) (Bornology.cobounded ℂ) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ball (0 : ℂ) 1 \ {0} →
        dist (F u ^ 2 * q (F u)) 1 < η := by
      have h2 := (hFlog.pow 2).inv₀ (by norm_num)
      rw [neg_one_sq, inv_one] at h2
      filter_upwards [Metric.tendsto_nhds.1 h2 η hη] with u hu huD
      have h3 := hqF u huD
      have h4 : u * deriv F u ≠ 0 := mul_ne_zero huD.2 (hF.deriv_ne_zero huD)
      have h5 : F u ^ 2 * q (F u) = ((u * deriv F u / F u) ^ 2)⁻¹ := by
        rw [div_pow, inv_div, eq_div_iff (pow_ne_zero 2 h4), mul_assoc, h3, mul_one]
      rwa [h5]
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
    filter_upwards [hF.eventually_exists_preimage hδ] with w hw
    obtain ⟨u, huD, huδ, rfl⟩ := hw
    exact hsub ⟨by simpa using huδ, huD.2⟩ huD
  have h1 := (hq_inf.comp hGinf).mul (hGlog.pow 2)
  rw [neg_one_sq, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hGinf.eventually (Bornology.eventually_ne_cobounded 0)] with z hz
  simp only [Function.comp_apply]
  field_simp

/-- A value `F u`, `u` small, is taken by `G` at a point `z` with `κ ‖z‖ < ‖u‖`, if
`κ ‖d‖ < ‖c‖`. -/
private lemma eventually_exists_preimage_lt {F G : ℂ → ℂ} {c d : ℂ} (hF : IsExteriorMap F c)
    (hG : IsExteriorMap G d) {κ : ℝ} (hκ : 0 < κ) (hκc : κ * ‖d‖ < ‖c‖) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), ∃ z ∈ ball (0 : ℂ) 1 \ {0}, G z = F u ∧ κ * ‖z‖ < ‖u‖ := by
  classical
  have hc0 : c ≠ 0 := hF.hasSimplePole.1
  let Q : ℂ → ℂ → Prop := fun u z ↦ z ∈ ball (0 : ℂ) 1 \ {0} ∧ G z = F u
  let Z : ℂ → ℂ := fun u ↦ if h : ∃ z, Q u z then h.choose else 0
  have hFinf : Tendsto F (𝓝[≠] 0) (Bornology.cobounded ℂ) := hF.tendsto_zero
  have hZ : ∀ ε > 0, ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      Z u ∈ ball (0 : ℂ) 1 \ {0} ∧ ‖Z u‖ < ε ∧ G (Z u) = F u := by
    intro ε hε
    filter_upwards [hFinf.eventually (hG.eventually_exists_preimage hε)] with u hu
    obtain ⟨z, hzD, hzε, hz⟩ := hu
    have hex : ∃ z, Q u z := ⟨z, hzD, hz⟩
    have hZu : Z u = z := by
      have h1 : Z u = hex.choose := dite_eq_left hex
      rw [h1]
      exact hG.injOn hex.choose_spec.1 hzD (hex.choose_spec.2.trans hz.symm)
    rw [hZu]
    exact ⟨hzD, hzε, hz⟩
  have hZ0 : Tendsto Z (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, ?_⟩
    · filter_upwards [hZ ε hε] with u hu
      rw [dist_zero_right]
      exact hu.2.1
    · filter_upwards [hZ 1 one_pos] with u hu using hu.1.2
  obtain ⟨hGz, -⟩ := hG.local_data
  obtain ⟨hFz, -⟩ := hF.local_data
  have hrat : Tendsto (fun u ↦ Z u / u) (𝓝[≠] 0) (𝓝 (d / c)) := by
    refine ((hGz.comp hZ0).div hFz hc0).congr' ?_
    filter_upwards [hZ 1 one_pos, self_mem_nhdsWithin,
      hFinf.eventually (Bornology.eventually_ne_cobounded 0)] with u hu hu0 hFu
    have hu0 : u ≠ 0 := hu0
    simp only [Pi.div_apply, Function.comp_apply, hu.2.2]
    field_simp
  have hlt : ‖d / c‖ < κ⁻¹ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hc0), inv_mul_eq_div, lt_div_iff₀ hκ, mul_comm]
    exact hκc
  filter_upwards [hrat.norm.eventually_lt_const hlt, hZ 1 one_pos, self_mem_nhdsWithin]
    with u hu hZu hu0
  refine ⟨Z u, hZu.1, hZu.2.2, ?_⟩
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hu0), inv_mul_eq_div, lt_div_iff₀ hκ, mul_comm] at hu
  exact hu

/-- The integral of the means of `‖p‖` is the `|q|`-area of the image of the annulus by `G`. -/
private lemma lintegral_meanNorm_eq_area {G q p : ℂ → ℂ} {d : ℂ} (hG : IsExteriorMap G d)
    (hp : DifferentiableOn ℂ p (ball 0 1))
    (hpG : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, p z = z ^ 2 * q (G z) * deriv G z ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ r in Ioo ε 1, ENNReal.ofReal (meanNorm p r / r) =
      ∫⁻ w in G '' {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < 1}, ‖q w‖ₑ := by
  set Dε := {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < 1} with hDε
  have hDεo : IsOpen Dε := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hDεD : Dε ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 hz.2, norm_pos_iff.1 (hε.trans hz.1)⟩
  set p₁ := (ball (0 : ℂ) 1).indicator p with hp₁
  have hp₁m : Measurable p₁ := by
    classical
    exact hp.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have h1 : ∫⁻ r in Ioo ε 1, ENNReal.ofReal (meanNorm p r / r) =
      ∫⁻ z in Dε, ‖p₁ z‖ₑ / ‖z‖ₑ ^ 2 := by
    rw [hDε, setLIntegral_annulus hp₁m.eNorm hε.le]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hε.trans hr.1
    have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr0.le, hr.2⟩
    have h2 : ∀ θ, p₁ (r * cis θ) = p (r * cis θ) := fun θ ↦
      indicator_of_mem (ofReal_mul_cis_mem hr' θ) _
    simp only [h2]
    rw [lintegral_meanNorm hp hr', ENNReal.ofReal_div_of_pos hr0]
  rw [h1, TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun z hz ↦ hG.differentiableOn.differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hDεD hz))) hDεo.measurableSet
    (hG.injOn.mono hDεD)]
  refine setLIntegral_congr_fun hDεo.measurableSet fun z hz ↦ ?_
  have hz0 : z ≠ 0 := (hDεD hz).2
  have hzn : ‖z‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (eNorm_ne_zero.2 hz0)
  have hzt : ‖z‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top eNorm_ne_top
  have e : ‖p₁ z‖ₑ = (‖deriv G z‖ₑ ^ 2 * ‖q (G z)‖ₑ) * ‖z‖ₑ ^ 2 := by
    rw [hp₁, indicator_of_mem (hDεD hz).1, hpG z (hDεD hz)]
    simp only [eNorm_mul, eNorm_pow]
    ring
  simp only [e]
  exact ENNReal.mul_div_cancel_right hzn hzt

/-- The `|q|`-area of a set `W` is at most the integral of `|u|⁻²` over the preimage of `W` by the
welding `F`, since the omitted set of `F` is null. -/
private lemma lintegral_area_le {n : ℕ} {P : NestedPartition n} {F q : ℂ → ℂ} {c : ℂ}
    (hF : IsExteriorWelding P F c)
    (hqF : ∀ u ∈ ball (0 : ℂ) 1 \ {0}, q (F u) * (u * deriv F u) ^ 2 = 1) {W : Set ℂ}
    (hW : IsOpen W) :
    ∫⁻ w in W, ‖q w‖ₑ ≤ ∫⁻ u in (ball (0 : ℂ) 1 \ {0}) ∩ F ⁻¹' W, (‖u‖ₑ ^ 2)⁻¹ := by
  have hFe := hF.toIsExteriorMap
  set D := ball (0 : ℂ) 1 \ {0}
  have hDo : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  set A := D ∩ F ⁻¹' W
  have hAo : IsOpen A := hFe.differentiableOn.continuousOn.isOpen_inter_preimage hDo hW
  have hcov : W ⊆ F '' A ∪ omitted F := by
    intro w hw
    by_cases hwF : w ∈ omitted F
    · exact Or.inr hwF
    obtain ⟨u, hu, rfl⟩ := not_not.1 hwF
    exact Or.inl ⟨u, ⟨hu, hw⟩, rfl⟩
  have h1 : ∫⁻ w in W, ‖q w‖ₑ ≤ ∫⁻ w in F '' A, ‖q w‖ₑ := by
    refine (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ hF.isGluedMap.volume_omitted, add_zero]
  refine h1.trans_eq ?_
  rw [TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun u (hu : u ∈ A) ↦ (hFe.differentiableOn.differentiableAt (hDo.mem_nhds hu.1)))
    hAo.measurableSet (hF.injOn.mono inter_subset_left)]
  refine setLIntegral_congr_fun hAo.measurableSet fun u hu ↦ ?_
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  have := congrArg (‖·‖ₑ) (hqF u hu.1)
  simp only [eNorm_mul, eNorm_pow, eNorm_one] at this
  rw [← this]
  ring

/-- The density `p z = z² q (G z) G' z²` of the metric `|q| |dw|²` pulled back by `G`, and the
comparison of areas. -/
private lemma IsExteriorWelding.exists_density {n : ℕ} {P : NestedPartition n} {F G : ℂ → ℂ}
    {c d : ℂ} (hF : IsExteriorWelding P F c) (hG : IsExteriorMap G d)
    (hleaf : F '' P.leafPoints ⊆ omitted G) :
    ∃ q p : ℂ → ℂ, DifferentiableOn ℂ p (ball 0 1) ∧ p 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, p z = z ^ 2 * q (G z) * deriv G z ^ 2) ∧
      (∀ u ∈ ball (0 : ℂ) 1 \ {0}, q (F u) * (u * deriv F u) ^ 2 = 1) ∧
      ∀ κ : ℝ, 0 < κ → κ * ‖d‖ < ‖c‖ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫⁻ r in Ioo ε 1, ENNReal.ofReal (meanNorm p r / r) ≤
          ENNReal.ofReal (2 * π * Real.log (1 / (κ * ε))) := by
  have hd0 : d ≠ 0 := hG.hasSimplePole.1
  have hFe := hF.toIsExteriorMap
  obtain ⟨q, hq, hqF⟩ := hF.exists_quadraticDifferential
  set D := ball (0 : ℂ) 1 \ {0}
  have hDo : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hVo : IsOpen (F '' P.leafPoints)ᶜ := (P.leafPoints_finite.image F).isClosed.isOpen_compl
  have hGV : ∀ z ∈ D, G z ∈ (F '' P.leafPoints)ᶜ := fun z hz h ↦ hleaf h ⟨z, hz, rfl⟩
  set p₀ : ℂ → ℂ := fun z ↦ z ^ 2 * q (G z) * deriv G z ^ 2
  have hGan : ∀ z ∈ D, AnalyticAt ℂ G z := fun z hz ↦
    hG.differentiableOn.analyticAt (hDo.mem_nhds hz)
  have hp₀d : ∀ z ∈ D, DifferentiableAt ℂ p₀ z := fun z hz ↦
    (((differentiableAt_fun_id.pow 2).mul
      ((hq.differentiableAt (hVo.mem_nhds (hGV z hz))).comp z (hGan z hz).differentiableAt)).mul
      ((hGan z hz).deriv.differentiableAt.pow 2))
  have hlim : Tendsto p₀ (𝓝[≠] 0) (𝓝 1) := tendsto_density hFe hG hqF
  set p := Function.update p₀ 0 1
  have hpD : ∀ z ∈ D, p z = p₀ z := fun z hz ↦ Function.update_of_ne hz.2 _ _
  have hpev : ∀ z ∈ D, p =ᶠ[𝓝 z] p₀ := fun z hz ↦ by
    filter_upwards [hDo.mem_nhds hz] with y hy using hpD y hy
  have hp0an : AnalyticAt ℂ p 0 := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.2 hlim)
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds (0 : ℂ) one_pos) {0}]
      with z hz
    exact (hp₀d z hz).congr_of_eventuallyEq (hpev z hz)
  have hpdiff : DifferentiableOn ℂ p (ball 0 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hp0an.differentiableAt.differentiableWithinAt
    · exact ((hp₀d z ⟨hz, hz0⟩).congr_of_eventuallyEq
        (hpev z ⟨hz, hz0⟩)).differentiableWithinAt
  refine ⟨q, p, hpdiff, Function.update_self _ _ _, hpD, hqF, fun κ hκ hκc ↦ ?_⟩
  -- the preimages
  obtain ⟨κ₁, hκ1, hκ2⟩ : ∃ κ₁, κ < κ₁ ∧ κ₁ * ‖d‖ < ‖c‖ := by
    have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd0
    have := (lt_div_iff₀ hd').2 hκc
    obtain ⟨κ₁, h1, h2⟩ := exists_between this
    exact ⟨κ₁, h1, (lt_div_iff₀ hd').1 h2⟩
  have hκ10 : 0 < κ₁ := hκ.trans hκ1
  have hkey := eventually_exists_preimage_lt hFe hG hκ10 hκ2
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hkey
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), κ₁ * ε < δ ∧ κ₁ * ε < 1 ∧ ε < 1 := by
    have h1 : Tendsto (fun ε : ℝ ↦ κ₁ * ε) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const_mul κ₁).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [mul_zero] at this
    exact (h1.eventually_lt_const hδ).and ((h1.eventually_lt_const one_pos).and
      (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hsm hε
  obtain ⟨hεδ, hε1, -⟩ := hsm
  have hε : 0 < ε := hε
  set Dε := {z : ℂ | ε < ‖z‖ ∧ ‖z‖ < 1}
  have hDεo : IsOpen Dε := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hDεD : Dε ⊆ D := fun z hz ↦
    ⟨mem_ball_zero_iff.2 hz.2, norm_pos_iff.1 (hε.trans hz.1)⟩
  have hAsub : D ∩ F ⁻¹' (G '' Dε) ⊆ {u : ℂ | κ * ε < ‖u‖ ∧ ‖u‖ < 1} := by
    rintro u ⟨huD, z', hz', he⟩
    refine ⟨?_, mem_ball_zero_iff.1 huD.1⟩
    refine (mul_lt_mul_of_pos_right hκ1 hε).trans_le (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨z, hzD, hzu, hzn⟩ := hsub ⟨by simpa using hlt.trans hεδ, huD.2⟩
    have := hG.injOn hzD (hDεD hz') (hzu.trans he.symm)
    subst this
    exact lt_irrefl _ (hz'.1.trans (lt_of_mul_lt_mul_left (hzn.trans hlt) hκ10.le))
  have hκε : κ * ε < 1 := (mul_lt_mul_of_pos_right hκ1 hε).trans hε1
  rw [lintegral_meanNorm_eq_area hG hpdiff hpD hε]
  refine (lintegral_area_le hF hqF (hG.isOpen_image hDεo hDεD)).trans
    ((lintegral_mono_set hAsub).trans ?_)
  rw [setLIntegral_annulus_one (mul_pos hκ hε) hκε.le]

/-- **Weldings are extremal.** -/
theorem IsExteriorWelding.norm_le {n : ℕ} {P : NestedPartition n} {F G : ℂ → ℂ} {c d : ℂ}
    (hF : IsExteriorWelding P F c) (hG : IsExteriorMap G d)
    (hleaf : F '' P.leafPoints ⊆ omitted G) : ‖c‖ ≤ ‖d‖ := by
  obtain ⟨-, p, hp, hp0, -, -, hub⟩ := hF.exists_density hG hleaf
  by_contra! hlt
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hG.hasSimplePole.1
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between ((one_lt_div hd').2 hlt)
  have hκ0 : 0 < κ := one_pos.trans hκ1
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (κ⁻¹) := Ioo_mem_nhdsGT (inv_pos.2 hκ0)
  obtain ⟨ε, h1, hε, hεκ⟩ := ((hub κ hκ0 ((lt_div_iff₀ hd').1 hκ2)).and hsmall).exists
  have hε1 : ε < 1 := hεκ.trans (inv_lt_one_of_one_lt₀ hκ1)
  have hκε : κ * ε < 1 := by
    have := mul_lt_mul_of_pos_left hεκ hκ0
    rwa [mul_inv_cancel₀ hκ0.ne'] at this
  have h2 := (le_lintegral_meanNorm hp hp0 hε hε1.le le_rfl).trans h1
  have h3 : 0 ≤ Real.log (1 / (κ * ε)) :=
    Real.log_nonneg ((one_le_div (mul_pos hκ0 hε)).2 hκε.le)
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.two_pi_pos.le h3)] at h2
  have h4 := le_of_mul_le_mul_left h2 Real.two_pi_pos
  rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_le_neg_iff,
    Real.log_mul hκ0.ne' hε.ne'] at h4
  linarith [Real.log_pos hκ1]

/-- The area bound on the annulus `a < |z| < b`: the integral of the means is at most that of
the constant `2π`. -/
private lemma integral_meanNorm_div_le {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1))
    (hp0 : p 0 = 1)
    (hub : ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫⁻ r in Ioo ε 1, ENNReal.ofReal (meanNorm p r / r) ≤
        ENNReal.ofReal (2 * π * Real.log (1 / (κ * ε))))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ∫ s in a..b, meanNorm p s / s ≤ 2 * π * Real.log (b / a) := by
  have hb0 : 0 < b := ha0.trans hab
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs ↦ ha0.trans_le hs.1
  have hgc : ContinuousOn (fun s ↦ meanNorm p s / s) (Icc a b) :=
    (continuousOn_meanNorm hp ha0.le hb1).div continuousOn_id fun s hs ↦ (hpos s hs).ne'
  have hgnn : ∀ s ∈ Icc a b, 0 ≤ meanNorm p s / s := fun s hs ↦
    div_nonneg (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      fun _ _ ↦ norm_nonneg _) (hpos s hs).le
  set J := ∫ s in a..b, meanNorm p s / s with hJ
  have hJl : ∫⁻ s in Ioo a b, ENNReal.ofReal (meanNorm p s / s) = ENNReal.ofReal J := by
    rw [hJ, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        (hgc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hgnn s (Ioo_subset_Icc_self hs)
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab.le hgnn
  have hJκ : ∀ κ : ℝ, 0 < κ → κ < 1 → J ≤ 2 * π * Real.log (b / (κ * a)) := by
    intro κ hκ hκ1
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 a := Ioo_mem_nhdsGT ha0
    obtain ⟨ε, h1, hε, hεa⟩ := ((hub κ hκ hκ1).and hsmall).exists
    have l1 := le_lintegral_meanNorm hp hp0 hε hεa.le (hab.le.trans hb1.le)
    have l2 := le_lintegral_meanNorm hp hp0 hb0 hb1.le le_rfl
    have hsplit : (∫⁻ s in Ioo ε a, ENNReal.ofReal (meanNorm p s / s)) +
        (∫⁻ s in Ioo a b, ENNReal.ofReal (meanNorm p s / s)) +
        (∫⁻ s in Ioo b 1, ENNReal.ofReal (meanNorm p s / s)) ≤
          ∫⁻ s in Ioo ε 1, ENNReal.ofReal (meanNorm p s / s) := by
      rw [← lintegral_union measurableSet_Ioo, ← lintegral_union measurableSet_Ioo]
      · refine lintegral_mono_set (union_subset (union_subset ?_ ?_) ?_)
        · exact Ioo_subset_Ioo le_rfl (hab.le.trans hb1.le)
        · exact Ioo_subset_Ioo hεa.le hb1.le
        · exact Ioo_subset_Ioo (hεa.le.trans hab.le) le_rfl
      · refine disjoint_left.2 fun s hs hs' ↦ ?_
        rcases hs with hs | hs
        · exact lt_irrefl s (hs.2.trans (hab.trans hs'.1))
        · exact lt_irrefl s (hs.2.trans hs'.1)
      · exact disjoint_left.2 fun s hs hs' ↦ lt_irrefl s (hs.2.trans hs'.1)
    have h2 := (add_le_add (add_le_add l1 hJl.ge) l2).trans (hsplit.trans h1)
    have n1 : 0 ≤ 2 * π * Real.log (a / ε) :=
      mul_nonneg Real.two_pi_pos.le (Real.log_nonneg ((one_le_div hε).2 hεa.le))
    have n2 : 0 ≤ 2 * π * Real.log (1 / b) :=
      mul_nonneg Real.two_pi_pos.le (Real.log_nonneg ((one_le_div hb0).2 hb1.le))
    have n3 : 0 ≤ 2 * π * Real.log (1 / (κ * ε)) := by
      refine mul_nonneg Real.two_pi_pos.le (Real.log_nonneg ((one_le_div (mul_pos hκ hε)).2 ?_))
      exact (mul_le_of_le_one_left hε.le hκ1.le).trans (hεa.le.trans (hab.le.trans hb1.le))
    rw [← ENNReal.ofReal_add n1 hJ0, ← ENNReal.ofReal_add (add_nonneg n1 hJ0) n2,
      ENNReal.ofReal_le_ofReal_iff n3] at h2
    rw [Real.log_div ha0.ne' hε.ne', one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_mul hκ.ne' hε.ne'] at h2
    rw [Real.log_div hb0.ne' (mul_pos hκ ha0).ne', Real.log_mul hκ.ne' ha0.ne']
    linarith
  -- let `κ → 1`
  have ht : Tendsto (fun κ : ℝ ↦ 2 * π * Real.log (b / (κ * a))) (𝓝[<] 1)
      (𝓝 (2 * π * Real.log (b / a))) := by
    have : ContinuousAt (fun κ : ℝ ↦ 2 * π * Real.log (b / (κ * a))) 1 := by
      refine continuousAt_const.mul (ContinuousAt.log ?_ ?_)
      · exact continuousAt_const.div (continuousAt_id.mul continuousAt_const)
          (by simpa using ha0.ne')
      · rw [one_mul]
        exact (div_pos hb0 ha0).ne'
    have h1 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [one_mul] at h1
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with κ hκ using hJκ κ hκ.1 hκ.2

/-- In the case of equality the means of `‖p‖` are `2π`. -/
private lemma meanNorm_eq_two_pi {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1))
    (hp0 : p 0 = 1)
    (hub : ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫⁻ r in Ioo ε 1, ENNReal.ofReal (meanNorm p r / r) ≤
        ENNReal.ofReal (2 * π * Real.log (1 / (κ * ε))))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : meanNorm p r = 2 * π := by
  obtain ⟨a, ha0, har⟩ := exists_between hr.1
  obtain ⟨b, hrb, hb1⟩ := exists_between hr.2
  have hab : a < b := har.trans hrb
  have hb0 : 0 < b := ha0.trans hab
  set f : ℝ → ℝ := fun r ↦ (meanNorm p r - 2 * π) / r with hf
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs ↦ ha0.trans_le hs.1
  have hcm : ContinuousOn (meanNorm p) (Icc a b) := continuousOn_meanNorm hp ha0.le hb1
  have hfc : ContinuousOn f (Icc a b) :=
    (hcm.sub continuousOn_const).div continuousOn_id fun s hs ↦ (hpos s hs).ne'
  have hfnn : ∀ s ∈ Icc a b, 0 ≤ f s := fun s hs ↦
    div_nonneg (sub_nonneg.2 (two_pi_le_meanNorm hp hp0 ⟨(hpos s hs).le, hs.2.trans_lt hb1⟩))
      (hpos s hs).le
  have hgi : IntervalIntegrable (fun s ↦ meanNorm p s / s) volume a b :=
    (hcm.div continuousOn_id fun s hs ↦ (hpos s hs).ne').intervalIntegrable_of_Icc hab.le
  have hJle := integral_meanNorm_div_le hp hp0 hub ha0 hab hb1
  have hfint : ∫ s in a..b, f s =
      (∫ s in a..b, meanNorm p s / s) - 2 * π * Real.log (b / a) := by
    have hi : IntervalIntegrable (fun s : ℝ ↦ 2 * π * s⁻¹) volume a b :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun s hs ↦
        (hpos s hs).ne')).intervalIntegrable_of_Icc hab.le
    have e : f = fun s ↦ meanNorm p s / s - 2 * π * s⁻¹ := by
      funext s
      rw [hf]
      ring
    rw [e, intervalIntegral.integral_sub hgi hi, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha0 hb0]
  have hfr : f r = 0 := by
    refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hfnn r ⟨har.le, hrb.le⟩)
    have := intervalIntegral.integral_pos (a := a) (b := b) hab hfc
      (fun s hs ↦ hfnn s (Ioc_subset_Icc_self hs)) ⟨r, ⟨har.le, hrb.le⟩, hlt⟩
    rw [hfint] at this
    linarith
  rw [hf] at hfr
  simp only [div_eq_zero_iff, sub_eq_zero] at hfr
  exact hfr.resolve_right hr.1.ne'

/-- A holomorphic `p` with `p 0 = 1` and mean of `‖p‖` equal to `1` on circles is real. -/
private lemma im_eq_zero_of_meanNorm {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1))
    (hp0 : p 0 = 1) (hmean : ∀ r ∈ Ioo (0 : ℝ) 1, meanNorm p r = 2 * π) :
    ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → (p z).im = 0 := by
  intro z hz hz0
  set r := ‖z‖
  have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hrI
  have hc := continuous_on_circle hp hr'
  have hre : ∫ θ in -π..π, (p (r * cis θ)).re = 2 * π := by
    have := reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (-π) π)
    simp only [reCLM_apply] at this
    rw [this, integral_on_circle hp hr', hp0]
    simp
  set g : ℝ → ℝ := fun θ ↦ ‖p (r * cis θ)‖ - (p (r * cis θ)).re with hg
  have hgc : Continuous g := hc.norm.sub (continuous_re.comp hc)
  have hgnn : ∀ θ, 0 ≤ g θ := fun θ ↦ sub_nonneg.2 (re_le_norm _)
  have hgint : ∫ θ in -π..π, g θ = 0 := by
    change ∫ θ in -π..π, (‖p (r * cis θ)‖ - (p (r * cis θ)).re) = 0
    have i1 : IntervalIntegrable (fun θ ↦ (p (r * cis θ)).re) volume (-π) π :=
      (continuous_re.comp hc).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hc.norm.intervalIntegrable (μ := volume) _ _) i1]
    change meanNorm p r - _ = 0
    rw [hmean r hrI, hre, sub_self]
  have hπ := Real.pi_pos
  have hg0 : ∀ θ ∈ Icc (-π) π, g θ = 0 := by
    intro θ hθ
    refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hgnn θ)
    have := intervalIntegral.integral_pos (a := -π) (b := π) (by linarith) hgc.continuousOn
      (fun s _ ↦ hgnn s) ⟨θ, hθ, hlt⟩
    rw [hgint] at this
    exact lt_irrefl _ this
  have h1 := hg0 (arg z) ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
  have h2 : (r : ℂ) * cis (arg z) = z := norm_mul_exp_arg_mul_I z
  simp only [hg, h2] at h1
  have h3 : (p z).re = ‖p z‖ := by linarith
  exact (nonneg_iff.1 (re_eq_norm.1 h3)).2.symm

/-- In the case of equality the density is constant. -/
private lemma eq_one_of_area_le {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball 0 1)) (hp0 : p 0 = 1)
    (hub : ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫⁻ r in Ioo ε 1, ENNReal.ofReal (meanNorm p r / r) ≤
        ENNReal.ofReal (2 * π * Real.log (1 / (κ * ε)))) :
    EqOn p 1 (ball 0 1) := by
  have hreal := im_eq_zero_of_meanNorm hp hp0 fun _ hr ↦ meanNorm_eq_two_pi hp hp0 hub hr
  -- hence constant
  have han : AnalyticOnNhd ℂ p (ball 0 1) := hp.analyticOnNhd isOpen_ball
  rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | hopen
  · intro z hz
    rw [hw z hz, ← hw 0 (mem_ball_self one_pos), hp0, Pi.one_apply]
  exfalso
  set U := ball (0 : ℂ) 1 \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have himg := hopen U sdiff_subset hUo
  have hmem : (1 / 2 : ℂ) ∈ U := by
    refine ⟨mem_ball_zero_iff.2 (by norm_num), by norm_num⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 himg _ (mem_image_of_mem p hmem)
  have hin : p (1 / 2) + (δ / 2 : ℝ) * I ∈ ball (p (1 / 2)) δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨z, hz, he⟩ := hsub hin
  have h1 := congrArg Complex.im he
  rw [hreal z hz.1 hz.2, add_im, hreal _ hmem.1 hmem.2] at h1
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero, zero_add] at h1
  linarith

private lemma isPreconnected_punctured : IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  have h : exp '' {w : ℂ | w.re < 0} = ball (0 : ℂ) 1 \ {0} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by simpa [norm_exp] using hw, exp_ne_zero w⟩
    · intro hz
      refine ⟨log z, ?_, exp_log hz.2⟩
      rw [mem_ofPred_eq, log_re]
      exact Real.log_neg (norm_pos_iff.2 hz.2) (mem_ball_zero_iff.1 hz.1)
  rw [← h]
  exact (convex_halfSpace_re_lt 0).isPreconnected.image _ continuous_exp.continuousOn

/-- A holomorphic function with `z H' = H` near `0` is linear near `0`. -/
private lemma eventually_eq_mul_deriv {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (hH0 : H 0 = 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, z * deriv H z = H z) : ∀ᶠ z in 𝓝 0, H z = deriv H 0 * z := by
  set K := dslope H 0 with hK
  have hKan : AnalyticAt ℂ K 0 := by
    obtain ⟨s, hs⟩ := hH
    exact ⟨_, hs.dslope_fslope⟩
  have hHK : ∀ z, H z = z * K z := fun z ↦ by
    have := sub_smul_dslope H 0 z
    rw [sub_zero, hH0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hK' : ∀ᶠ z in 𝓝[≠] 0, deriv K z = 0 := by
    filter_upwards [h, nhdsWithin_le_nhds hKan.eventually_analyticAt, self_mem_nhdsWithin]
      with z hz hzan hz0
    have hz0 : z ≠ 0 := hz0
    have hd : HasDerivAt H (1 * K z + z * deriv K z) z := by
      have : H = fun y ↦ y * K y := funext hHK
      rw [this]
      exact (hasDerivAt_id z).mul hzan.differentiableAt.hasDerivAt
    rw [hd.deriv, hHK z] at hz
    have h2 : z ^ 2 * deriv K z = 0 := by linear_combination hz
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hz0)
  have hK'0 : ∀ᶠ z in 𝓝 0, deriv K z = 0 :=
    (hKan.deriv.frequently_zero_iff_eventually_zero).1 hK'.frequently
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1
    (hK'0.and hKan.eventually_analyticAt)
  have hconst : ∀ z ∈ ball (0 : ℂ) δ, K z = K 0 := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun y hy ↦ (hsub y hy).2.differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hsub y hy).1) hz (mem_ball_self hδ)
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
  rw [hHK z, hconst z hz, hK, dslope_same, mul_comm]

/-- The transition map `H = F⁻¹ ∘ G` between two exterior maps near the origin. -/
private lemma exists_transition {F G : ℂ → ℂ} {c d : ℂ} (hFe : IsExteriorMap F c)
    (hG : IsExteriorMap G d) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 = c / d ∧ (∀ᶠ z in 𝓝[≠] 0, H z ≠ 0) ∧
      Tendsto H (𝓝[≠] 0) (𝓝[≠] 0) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (H z) = G z := by
  have hc0 : c ≠ 0 := hFe.hasSimplePole.1
  have hd0 : d ≠ 0 := hG.hasSimplePole.1
  obtain ⟨-, -, ψF, hψF, hψF0, hψFd, hψFe⟩ := hFe.local_data
  obtain ⟨-, -, ψG, hψG, hψG0, hψGd, hψGe⟩ := hG.local_data
  obtain ⟨φ, hφ0, hφc, hφ⟩ := exists_local_inverse hψF (hψFd ▸ inv_ne_zero hc0)
  rw [hψF0] at hφ0 hφc hφ
  set H := fun z ↦ φ (ψG z) with hHdef
  have hψGc : Tendsto ψG (𝓝 0) (𝓝 0) := by
    have := hψG.continuousAt.tendsto
    rwa [hψG0] at this
  have hHan : AnalyticAt ℂ H 0 := by
    have hφan : AnalyticAt ℂ φ 0 := by
      have : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ φ w := hφ.mono fun w hw ↦ hw.2
      exact analyticAt_iff_eventually_differentiableAt.2 this
    exact AnalyticAt.comp (g := φ) (f := ψG) (by rwa [hψG0]) hψG
  have hH0 : H 0 = 0 := by rw [hHdef]; simp only [hψG0, hφ0]
  have hHd : deriv H 0 = c / d := by
    have h1 : HasDerivAt φ c 0 := by
      have h2 : HasDerivAt ψF c⁻¹ (φ 0) := by
        rw [hφ0, ← hψFd]
        exact hψF.differentiableAt.hasDerivAt
      have := HasDerivAt.of_local_left_inverse hφc h2 (inv_ne_zero hc0)
        (hφ.mono fun w hw ↦ hw.1)
      rwa [inv_inv] at this
    have h3 : HasDerivAt ψG d⁻¹ 0 := hψGd ▸ hψG.differentiableAt.hasDerivAt
    have h4 : HasDerivAt φ c (ψG 0) := by rwa [hψG0]
    rw [div_eq_mul_inv]
    exact (h4.comp 0 h3).deriv
  have hHne : ∀ᶠ z in 𝓝[≠] 0, H z ≠ 0 := by
    have h1 : deriv H 0 ≠ 0 := hHd ▸ div_ne_zero hc0 hd0
    have := hHan.differentiableAt.hasDerivAt.eventually_ne (c := 0) h1
    exact this
  have hHt : Tendsto H (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hHne⟩
    have := hHan.continuousAt.tendsto
    rw [hH0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hGF : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (H z) = G z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ψF (H z) = ψG z := hψGc.eventually (hφ.mono fun w hw ↦ hw.1)
    filter_upwards [nhdsWithin_le_nhds h1, hHt.eventually hψFe, hψGe] with z h1 h2 h3
    exact inv_injective (by rw [← h2, h1, h3])
  exact ⟨H, hHan, hH0, hHd, hHne, hHt, hGF⟩

/-- If the densities of `F` and `G` are both `1`, then `z H' / H = ±1` for the transition map. -/
private lemma eventually_log_deriv_transition {F G H q : ℂ → ℂ} {c : ℂ} (hFe : IsExteriorMap F c)
    (hqF : ∀ u ∈ ball (0 : ℂ) 1 \ {0}, q (F u) * (u * deriv F u) ^ 2 = 1)
    (hqG : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z ^ 2 * q (G z) * deriv G z ^ 2 = 1)
    (hHan : AnalyticAt ℂ H 0) (hHt : Tendsto H (𝓝[≠] 0) (𝓝[≠] 0))
    (hGF : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (H z) = G z) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * deriv H z / H z = 1 ∨ z * deriv H z / H z = -1 := by
  set D := ball (0 : ℂ) 1 \ {0}
  have hDo : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hDn : D ∈ 𝓝[≠] (0 : ℂ) := sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ one_pos) _
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ᶠ y in 𝓝 z, F (H y) = G y := by
    have := eventually_eventually_nhdsWithin.2 hGF
    filter_upwards [this, self_mem_nhdsWithin] with z hz hz0
    rwa [isOpen_compl_singleton.nhdsWithin_eq hz0] at hz
  filter_upwards [h1, hHt.eventually hDn, hDn,
    nhdsWithin_le_nhds hHan.eventually_analyticAt] with z h1 hHz hz hzan
  have hF' := (hFe.differentiableOn.differentiableAt (hDo.mem_nhds hHz)).hasDerivAt
  have hcomp : HasDerivAt (fun y ↦ F (H y)) (deriv F (H z) * deriv H z) z :=
    HasDerivAt.comp z hF' hzan.differentiableAt.hasDerivAt
  have hG' : deriv G z = deriv F (H z) * deriv H z :=
    (Filter.EventuallyEq.deriv_eq (h1.mono fun y hy ↦ hy.symm)).trans hcomp.deriv
  have e1 := hqG z hz
  have e2 := hqF (H z) hHz
  rw [h1.self_of_nhds] at e2
  have hF0 : deriv F (H z) ≠ 0 := hFe.deriv_ne_zero hHz
  have hq0 : q (G z) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e2
    exact zero_ne_one e2
  have e3 : (z * deriv H z) ^ 2 = H z ^ 2 := by
    have : (q (G z) * deriv F (H z) ^ 2) * ((z * deriv H z) ^ 2 - H z ^ 2) = 0 := by
      rw [hG'] at e1
      linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
      (mul_ne_zero hq0 (pow_ne_zero 2 hF0)))
  refine sq_eq_one_iff.1 ?_
  rw [div_pow, e3, div_self (pow_ne_zero 2 hHz.2)]

/-- **Uniqueness of the extremal map.** -/
theorem IsExteriorWelding.exists_rotation_of_norm_eq {n : ℕ} {P : NestedPartition n} {F G : ℂ → ℂ}
    {c d : ℂ} (hF : IsExteriorWelding P F c) (hG : IsExteriorMap G d)
    (hleaf : F '' P.leafPoints ⊆ omitted G) (heq : ‖d‖ = ‖c‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = F (u * z) := by
  obtain ⟨q, p, hp, hp0, hpG, hqF, hub⟩ := hF.exists_density hG hleaf
  have hc0 : c ≠ 0 := hF.hasSimplePole.1
  have hd0 : d ≠ 0 := hG.hasSimplePole.1
  have hFe := hF.toIsExteriorMap
  have hp1 : EqOn p 1 (ball 0 1) := by
    refine eq_one_of_area_le hp hp0 fun κ hκ hκ1 ↦ hub κ hκ ?_
    rw [heq]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 hc0) hκ1
  set D := ball (0 : ℂ) 1 \ {0}
  have hDo : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hDn : D ∈ 𝓝[≠] (0 : ℂ) := sdiff_mem_nhdsWithin_compl (ball_mem_nhds _ one_pos) _
  obtain ⟨H, hHan, hH0, hHd, hHne, hHt, hGF⟩ := exists_transition hFe hG
  have hderiv := eventually_log_deriv_transition hFe hqF
    (fun z hz ↦ by rw [← hpG z hz, hp1 hz.1, Pi.one_apply]) hHan hHt hGF
  have hlim : Tendsto (fun z ↦ z * deriv H z / H z) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (slope H 0) (𝓝[≠] 0) (𝓝 (deriv H 0)) :=
      hasDerivAt_iff_tendsto_slope.1 hHan.differentiableAt.hasDerivAt
    have h2 : Tendsto (deriv H) (𝓝[≠] 0) (𝓝 (deriv H 0)) :=
      hHan.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h2.div h1 (hHd ▸ div_ne_zero hc0 hd0)
    rw [div_self (hHd ▸ div_ne_zero hc0 hd0)] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [Pi.div_apply, slope_def_field, hH0, sub_zero, sub_zero, div_div_eq_mul_div, mul_comm]
  have hlin : ∀ᶠ z in 𝓝 (0 : ℂ), H z = c / d * z := by
    rw [← hHd]
    refine eventually_eq_mul_deriv hHan hH0 ?_
    filter_upwards [hderiv, hlim.eventually (ball_mem_nhds 1 one_pos), hHne] with z h1 h2 h3
    rcases h1 with h1 | h1
    · rwa [div_eq_one_iff_eq h3] at h1
    · rw [h1, dist_eq_norm] at h2
      norm_num at h2
  have hu : ‖c / d‖ = 1 := by rw [norm_div, ← heq, div_self (norm_ne_zero_iff.2 hd0)]
  refine ⟨c / d, hu, fun z hz ↦ ?_⟩
  have hmap : ∀ y ∈ D, c / d * y ∈ D := fun y hy ↦
    ⟨by
      rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
      exact mem_ball_zero_iff.1 hy.1, mul_ne_zero (div_ne_zero hc0 hd0) hy.2⟩
  have han1 : AnalyticOnNhd ℂ G D := hG.differentiableOn.analyticOnNhd hDo
  have han2 : AnalyticOnNhd ℂ (fun y ↦ F (c / d * y)) D :=
    (hFe.differentiableOn.comp (differentiableOn_id.const_mul _) hmap).analyticOnNhd hDo
  have hev : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ D ∧ G y = F (c / d * y) := by
    filter_upwards [hDn, hGF, nhdsWithin_le_nhds hlin] with y h1 h2 h3
    exact ⟨h1, by rw [← h3, h2]⟩
  obtain ⟨z₀, hz₀D, hz₀⟩ : ∃ z₀ ∈ D, G =ᶠ[𝓝 z₀] fun y ↦ F (c / d * y) := by
    have h1 := eventually_eventually_nhdsWithin.2 hev
    obtain ⟨z₀, h2, h3⟩ := (h1.and (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
    rw [isOpen_compl_singleton.nhdsWithin_eq h3] at h2
    exact ⟨z₀, h2.self_of_nhds.1, h2.mono fun y hy ↦ hy.2⟩
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_punctured hz₀D hz₀ hz

end PolyaTchebotarev
