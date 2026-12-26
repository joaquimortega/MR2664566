/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.MaximumPrinciple
public import TauCeti.Analysis.Complex.Conformal.LengthArea
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral
public import TauCeti.MeasureTheory.Integral.DominatedIncrement

/-!
# Radial limits of the solutions of the linear problem

`IsFoldSolution.ae_tendsto_radial`: for almost every `θ` the solution `polarMap z₀ a` tends to
its boundary function `w θ` along the radius that ends at `cis θ`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {σ : ℝ → ℝ}

variable {U : Set ℂ} {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/- The next three results are copied from `TauCeti/Analysis/Complex/Conformal/RadialLimit.lean`
(The Tau Ceti contributors, Apache 2.0), which is not compiled here. -/

/-- **The radial chord bound.** If the segment of the ray at angle `θ` between the radii `a ≤ b`
lies in an open set on which `f` is holomorphic, the images of its endpoints are at distance at
most the integral of `‖deriv f‖` along it. -/
lemma radial_chord (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (c : ℂ) (θ : ℝ) {a b : ℝ} (hab : a ≤ b) (hmemU : ∀ r ∈ Icc a b, circleMap c r θ ∈ U) :
    edist (f (circleMap c a θ)) (f (circleMap c b θ)) ≤
      ∫⁻ r in Ioc a b, ‖deriv f (circleMap c r θ)‖ₑ := by
  have hray (r : ℝ) := TauCeti.hasDerivAt_circleMap_radius c r θ
  -- the ray has constant velocity `exp (θ * I)`, of norm `1`, so it is `C¹`
  have hrayC : ContDiff ℝ 1 (fun r : ℝ => circleMap c r θ) := by
    refine contDiff_one_iff_deriv.2 ⟨fun r => (hray r).differentiableAt, ?_⟩
    rw [funext fun r => (hray r).deriv]
    exact continuous_const
  simpa [(hray _).deriv] using TauCeti.edist_comp_le_lintegral_Ioc hUo hf hrayC.contDiffOn hab hmemU

/-- **The radial length–area inequality.** For `0 < a`, the lengths of the images of the radial
segments from radius `a` to radius `R`, integrated over one period of angles, are at most `a⁻¹`
times the plane integral of `‖deriv f‖ₑ` over the disc `ball c R`. -/
private lemma radial_lengthArea (c : ℂ) {a : ℝ} (ha : 0 < a)
    (R t : ℝ) :
    ∫⁻ θ in Ioc t (t + 2 * π), ∫⁻ r in Ioo a R, ‖deriv f (circleMap c r θ)‖ₑ ≤
      ENNReal.ofReal a⁻¹ * ∫⁻ z in ball c R, ‖deriv f z‖ₑ := by
  have hg : Measurable ((ball c R).indicator fun z => ‖deriv f z‖ₑ) :=
    (measurable_deriv f).eNorm.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    ← TauCeti.lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral hg c t,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ r in Ioo a R, ‖deriv f (circleMap c r θ)‖ₑ
      ≤ ∫⁻ r in Ioo a R, ENNReal.ofReal a⁻¹ * (ENNReal.ofReal r *
          (ball c R).indicator (fun z => ‖deriv f z‖ₑ) (circleMap c r θ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        have hmem : circleMap c r θ ∈ ball c R :=
          sphere_subset_ball hr.2 (circleMap_mem_sphere c (ha.trans hr.1).le θ)
        -- on `Ioo a R` the factor `a⁻¹ * r` is at least `1`
        have h1 : (1 : ℝ) ≤ a⁻¹ * r := (one_le_div ha).2 hr.1.le |>.trans_eq (div_eq_inv_mul r a)
        rw [indicator_of_mem hmem, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
        exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 h1)
    _ ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal a⁻¹ * (ENNReal.ofReal r *
          (ball c R).indicator (fun z => ‖deriv f z‖ₑ) (circleMap c r θ)) :=
        lintegral_mono_set fun r hr => ha.trans hr.1

/-- **Radial limits exist almost everywhere** for a holomorphic map of a disc whose derivative is
integrable on it: for almost every angle `θ`, `f (circleMap c r θ)` converges as `r` increases to
`R`. -/
private lemma ae_radialLimit
    (hf : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R)
    (hfin : ∫⁻ z in ball c R, ‖deriv f z‖ₑ ≠ ⊤) :
    ∀ᵐ θ, ∃ L, Tendsto (fun r => f (circleMap c r θ)) (𝓝[<] R) (𝓝 L) := by
  set a := R / 2
  have ha : 0 < a := half_pos hR
  have haR : a < R := half_lt_self hR
  -- Almost every radius has an image of finite length.
  have hlen : ∀ t : ℝ, ∀ᵐ θ ∂volume.restrict (Ioc t (t + 2 * π)),
      ∫⁻ r in Ioo a R, ‖deriv f (circleMap c r θ)‖ₑ ≠ ⊤ := fun t => by
    have hmeas : Measurable fun θ => ∫⁻ r in Ioo a R, ‖deriv f (circleMap c r θ)‖ₑ :=
      ((measurable_deriv f).eNorm.comp (by simp only [circleMap]; fun_prop :
        Continuous fun p : ℝ × ℝ => circleMap c p.2 p.1).measurable).lintegral_prod_right'
    refine ae_lt_top hmeas (ne_top_of_le_ne_top ?_
      (radial_lengthArea c ha R t)) |>.mono fun _ h => h.ne
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hall : ∀ᵐ θ, ∫⁻ r in Ioo a R, ‖deriv f (circleMap c r θ)‖ₑ ≠ ⊤ := by
    have h := (ae_restrict_iUnion_iff (fun n : ℤ => Ioc (0 + n • (2 * π)) (0 + (n + 1) • (2 * π)))
      _).2 fun n => by simpa only [zero_add, add_smul, one_smul] using hlen (n • (2 * π))
    rwa [iUnion_Ioc_add_zsmul Real.two_pi_pos 0, Measure.restrict_univ] at h
  -- Along such a radius `f` is uniformly continuous, hence has a limit at the end.
  filter_upwards [hall] with θ hθ
  have hmem : ∀ r ∈ Ioo a R, circleMap c r θ ∈ ball c R := fun r hr =>
    sphere_subset_ball hr.2 (circleMap_mem_sphere c (ha.trans hr.1).le θ)
  have huc : UniformContinuousOn (fun r => f (circleMap c r θ)) (Ioo a R) :=
    ordConnected_Ioo.uniformContinuousOn_of_edist_le_setLIntegral
      (fun x hx y hy hxy => radial_chord isOpen_ball hf c θ hxy
        fun r hr => hmem r ⟨hx.1.trans_le hr.1, hr.2.trans_lt hy.2⟩) hθ
  have hcau : Cauchy (map (fun r => f (circleMap c r θ)) (𝓝[<] R)) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le huc (le_principal_iff.2 (Ioo_mem_nhdsLT haR))
  exact cauchy_map_iff_exists_tendsto.1 hcau

/-- The radial limits of the regular part are the values of the boundary function. -/
private lemma ae_tendsto_radial_tsum {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)),
      Tendsto (fun r : ℝ ↦ polarMap z₀ a (r * cis θ)) (𝓝[<] 1) (𝓝 (w θ)) := by
  obtain ⟨ρ, -, hρ, hρ1⟩ := exists_seq_strictMono_tendsto' hs.norm_lt
  set d : ℕ → ℝ → ℂ := fun n θ ↦ polarMap z₀ a (ρ n * cis θ) - w θ
  have hmeas (n : ℕ) : AEMeasurable (fun θ ↦ ‖d n θ‖ₑ ^ 2) (volume.restrict (Ioc 0 (2 * π))) := by
    have hc := hs.continuous_circle (hρ n).1 (hρ n).2
    exact (hc.aestronglyMeasurable.sub
      hs.coeff.memLp.aestronglyMeasurable).eNorm.pow_const 2
  have hfatou : ∫⁻ θ in Ioc 0 (2 * π), liminf (fun n ↦ ‖d n θ‖ₑ ^ 2) atTop = 0 :=
    le_antisymm ((lintegral_liminf_le' hmeas).trans_eq
      (hs.tendsto_lintegral_circle_sub hρ hρ1).liminf_eq) zero_le
  rw [lintegral_eq_zero_iff' (.liminf hmeas)] at hfatou
  have hex : ∀ᵐ θ : ℝ, ∃ l, Tendsto (fun r ↦ ∑' m : ℕ, a m * (circleMap 0 r θ) ^ m)
      (𝓝[<] 1) (𝓝 l) :=
    ae_radialLimit hs.differentiableOn_tsum one_pos (by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hs.lintegral_ne_top,
        measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1) |>.ne⟩) ?_
      rw [← setLIntegral_one, ← lintegral_add_right _ measurable_const]
      refine lintegral_mono fun z ↦ ?_
      rcases le_total ‖deriv (fun z ↦ ∑' m : ℕ, a m * z ^ m) z‖ₑ 1 with h1 | h1
      · exact h1.trans le_add_self
      · exact (le_self_pow₀ h1 two_ne_zero).trans le_self_add)
  filter_upwards [hfatou, ae_restrict_of_ae hex] with θ h0 ⟨l, hl⟩
  simp only [circleMap_zero] at hl
  change Tendsto _ _ (𝓝 l) at hl
  have h0' : cis θ - z₀ ≠ 0 := sub_ne_zero.2 fun h ↦ hs.norm_lt.ne (h ▸ norm_cis θ)
  have hF : Tendsto (fun r : ℝ ↦ polarMap z₀ a (r * cis θ)) (𝓝[<] 1)
      (𝓝 ((cis θ - z₀)⁻¹ + l)) := by
    have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * cis θ) (𝓝[<] 1) (𝓝 (cis θ)) := by
      have := ((continuous_ofReal.tendsto (1 : ℝ)).mul_const (cis θ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    exact ((h1.sub_const z₀).inv₀ h0').add hl
  have hρ' : Tendsto ρ atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ1, .of_forall fun n ↦ (hρ n).2⟩
  have h1 : Tendsto (fun n ↦ ‖d n θ‖ₑ ^ 2) atTop (𝓝 (‖(cis θ - z₀)⁻¹ + l - w θ‖ₑ ^ 2)) :=
    (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (((hF.comp hρ').sub_const _).eNorm)
  rw [h1.liminf_eq] at h0
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero, sub_eq_zero] at h0
  rwa [h0] at hF

/-- For almost every `θ` the solution tends to `w θ` along the radius that ends at `cis θ`. -/
theorem IsFoldSolution.ae_tendsto_radial {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) :
    ∀ᵐ θ, Tendsto (fun r : ℝ ↦ polarMap z₀ a (r * cis θ)) (𝓝[<] 1) (𝓝 (w θ)) := by
  refine ae_of_ae_turn (fun θ ↦ ?_) (ae_tendsto_radial_tsum hs)
  simp only [cis_add_two_pi, hs.coeff.periodic θ]

end PolyaTchebotarev
