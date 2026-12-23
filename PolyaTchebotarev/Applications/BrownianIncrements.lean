/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Increments of planar Brownian motion

Elementary facts about `IsPlanarBrownianMotion`: measurability, continuity of the paths,
independence of the increments, and the local estimate
`exists_abs_integral_increment_sub_le` for a function whose increments near the starting point have
the mean value of `λ ‖z‖²`. They are used for Lemma 5.3 of the paper; see
`blueprint/M25_ExitTime.md`.

Adapted from `UnavoidableBalls/BrownianIncrements.lean` of the formalization of the paper
MR2297888 (license Apache-2.0, same author): transferred from `ℝᵈ` to `ℂ`, and the harmonic case
(`λ = 0`) generalized to `λ ≥ 0`.

## Implementation notes

The local estimate uses the layer-cake formula: the integrals of `z ↦ f (y + z) - f y - λ ‖z‖²`
over the balls vanish, and this is integrated over the super-level sets of the Gaussian density. The
rest of the expectation, outside the ball of radius `η / 2`, is bounded by the fourth moment.
-/

@[expose] public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PolyaTchebotarev

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℂ}

/-- The measure of a planar Brownian motion is a probability measure. -/
theorem IsPlanarBrownianMotion.isProbabilityMeasure (hB : IsPlanarBrownianMotion B P) :
    IsProbabilityMeasure P := by
  have h : P.map (fun ω ↦ (B 0 ω).re) = gaussianReal 0 0 := (hB.re.hasLaw_eval 0).map_eq
  refine ⟨?_⟩
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) h
  simp only [measure_univ] at h1
  rwa [Measure.map_apply_of_aemeasurable (hB.re.aemeasurable 0) MeasurableSet.univ,
    preimage_univ] at h1

/-- The position of a planar Brownian motion at a fixed time is almost everywhere measurable. -/
theorem IsPlanarBrownianMotion.aemeasurable (hB : IsPlanarBrownianMotion B P) (t : ℝ≥0) :
    AEMeasurable (B t) P :=
  measurableEquivRealProd.symm.measurable.comp_aemeasurable
    ((hB.re.aemeasurable t).prodMk (hB.im.aemeasurable t))

/-- Almost all paths are continuous and start at the origin. -/
theorem IsPlanarBrownianMotion.ae_continuous (hB : IsPlanarBrownianMotion B P) :
    ∀ᵐ ω ∂P, Continuous (B · ω) ∧ B 0 ω = 0 := by
  filter_upwards [hB.re.cont, hB.im.cont, hB.re.eval_zero_ae_eq_zero,
    hB.im.eval_zero_ae_eq_zero] with ω h1 h2 h3 h4
  refine ⟨?_, Complex.ext h3 h4⟩
  exact equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The two coordinates of a planar Brownian motion at finitely many times, as a family indexed by
`Fin 2`, are independent. -/
private lemma iIndepFun_coord (hB : IsPlanarBrownianMotion B P) (S : Finset ℝ≥0) :
    iIndepFun (fun (i : Fin 2) ω (t : S) ↦ ![(B t ω).re, (B t ω).im] i) P := by
  have := hB.isProbabilityMeasure
  have m1 : AEMeasurable (fun ω (t : S) ↦ (B t ω).re) P :=
    AEMeasurable.of_eval fun t ↦ hB.re.aemeasurable t
  have m2 : AEMeasurable (fun ω (t : S) ↦ (B t ω).im) P :=
    AEMeasurable.of_eval fun t ↦ hB.im.aemeasurable t
  have m (i : Fin 2) : AEMeasurable (fun ω (t : S) ↦ ![(B t ω).re, (B t ω).im] i) P := by
    fin_cases i
    exacts [m1, m2]
  have hind : IndepFun (fun ω (t : S) ↦ (B t ω).re) (fun ω (t : S) ↦ (B t ω).im) P :=
    hB.indepFun.comp (φ := fun (p : ℝ≥0 → ℝ) (t : S) ↦ p t)
      (ψ := fun (p : ℝ≥0 → ℝ) (t : S) ↦ p t) (by fun_prop) (by fun_prop)
  rw [iIndepFun_iff_map_fun_eq_pi_map m]
  have h := (indepFun_iff_map_prod_eq_prod_map_map m1 m2).1 hind
  have h1 := (measurePreserving_finTwoArrow_vec
    (P.map fun ω (t : S) ↦ (B t ω).re) (P.map fun ω (t : S) ↦ (B t ω).im)).symm.map_eq
  have h2 : (fun i : Fin 2 ↦ P.map fun ω (t : S) ↦ ![(B t ω).re, (B t ω).im] i)
      = ![P.map fun ω (t : S) ↦ (B t ω).re, P.map fun ω (t : S) ↦ (B t ω).im] := by
    ext1 i
    fin_cases i <;> rfl
  rw [h2, ← h1, ← h, AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.measurable _).aemeasurable (m1.prodMk m2)]
  refine congrArg (fun g ↦ P.map g) (funext fun ω ↦ ?_)
  ext1 i
  fin_cases i <;> rfl

/-- The increment `B (s + δ) - B s` is independent of the values of `B` at finitely many times
`t ≤ s`. -/
theorem IsPlanarBrownianMotion.indepFun_increment (hB : IsPlanarBrownianMotion B P) (s δ : ℝ≥0)
    (T : Finset ℝ≥0) (hT : ∀ t ∈ T, t ≤ s) :
    IndepFun (fun ω ↦ B (s + δ) ω - B s ω) (fun ω (t : T) ↦ B t ω) P := by
  have := hB.isProbabilityMeasure
  set S : Finset ℝ≥0 := insert (s + δ) (insert s T) 
  have hsδ : s + δ ∈ S := Finset.mem_insert_self _ _
  have hs : s ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hTS : T ⊆ S := fun t ht ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
  set Z : Fin 2 → ℝ≥0 → Ω → ℝ := fun i t ω ↦ ![(B t ω).re, (B t ω).im] i
  have hZ (i : Fin 2) : IsBrownianReal (Z i) P := by
    fin_cases i
    exacts [hB.re, hB.im]
  set X : Fin 2 → Ω → ℝ := fun i ω ↦ Z i (s + δ) ω - Z i s ω
  set Y : Fin 2 → Ω → (T → ℝ) := fun i ω t ↦ Z i t ω
  have mX i : AEMeasurable (X i) P := ((hZ i).aemeasurable _).sub ((hZ i).aemeasurable _)
  have mY i : AEMeasurable (Y i) P := AEMeasurable.of_eval fun t ↦ (hZ i).aemeasurable _
  have hXY i : IndepFun (X i) (Y i) P :=
    ((hZ i).indepFun_shift s).comp (φ := fun p : ℝ≥0 → ℝ ↦ p δ)
      (ψ := fun (q : Iic s → ℝ) (t : T) ↦ q ⟨t, hT t t.property⟩) (by fun_prop) (by fun_prop)
  have hpair : ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    (iIndepFun_coord hB S).comp
      (fun _ p ↦ (p ⟨s + δ, hsδ⟩ - p ⟨s, hs⟩, fun t : T ↦ p ⟨t, hTS t.property⟩))
      (fun _ ↦ by fun_prop)
  have hXi : ProbabilityTheory.iIndepFun X P :=
    hpair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  have hYi : ProbabilityTheory.iIndepFun Y P :=
    hpair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have key : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.of_eval mX)
      (AEMeasurable.of_eval mY), (iIndepFun_iff_map_fun_eq_pi_map mX).1 hXi,
      (iIndepFun_iff_map_fun_eq_pi_map mY).1 hYi]
    have mXY i : AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P := (mX i).prodMk (mY i)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map mXY).1 hpair
    have h2 : (fun i ↦ P.map fun ω ↦ (X i ω, Y i ω))
        = fun i ↦ (P.map (X i)).prod (P.map (Y i)) :=
      funext fun i ↦ (indepFun_iff_map_prod_eq_prod_map_map (mX i) (mY i)).1 (hXY i)
    rw [h2] at h1
    have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ (T → ℝ) (Fin 2)
      (fun i ↦ P.map (X i)) (fun i ↦ P.map (Y i))).map_eq
    rw [← h3, ← h1, AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.measurable _).aemeasurable (AEMeasurable.of_eval mXY)]
    rfl
  have hc {α : Type} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
      (hv : Measurable v) : Measurable fun a ↦ (⟨u a, v a⟩ : ℂ) :=
    measurableEquivRealProd.symm.measurable.comp (hu.prodMk hv)
  have h1 : Measurable fun v : Fin 2 → ℝ ↦ (⟨v 0, v 1⟩ : ℂ) :=
    hc (measurable_pi_apply 0) (measurable_pi_apply 1)
  have h2 : Measurable fun (w : Fin 2 → T → ℝ) (t : T) ↦ (⟨w 0 t, w 1 t⟩ : ℂ) :=
    Measurable.of_eval fun t ↦ hc ((measurable_pi_apply t).comp (measurable_pi_apply 0))
      ((measurable_pi_apply t).comp (measurable_pi_apply 1))
  exact key.comp h1 h2

/-- If the integrals of `h` over all balls centred at the origin with radius at most `r` vanish,
then so does the integral of `h` against a centred Gaussian weight over `B(0, r)` (layer cake). -/
private lemma setIntegral_ball_gaussian_mul_eq_zero {h : ℂ → ℝ} (hh : Continuous h)
    {r c v : ℝ} (hr : 0 < r) (hc : 0 < c) (hv : 0 < v)
    (h0 : ∀ ρ, 0 < ρ → ρ ≤ r → ∫ z in ball 0 ρ, h z = 0) :
    ∫ z in ball (0 : ℂ) r, c * Real.exp (-‖z‖ ^ 2 / (2 * v)) * h z = 0 := by
  set γ : ℂ → ℝ := fun z ↦ c * Real.exp (-‖z‖ ^ 2 / (2 * v)) with hγ
  have hγc : Continuous γ := by fun_prop
  set F : ℝ → ℂ → ℝ := fun t z ↦ {p : ℝ × ℂ | p.1 < γ p.2}.indicator
    (fun p ↦ h p.2) (t, z)
  have hFint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo 0 c)).prod (volume.restrict (ball (0 : ℂ) r))) := by
    have : Function.uncurry F
        = {p : ℝ × ℂ | p.1 < γ p.2}.indicator (fun p ↦ h p.2) := rfl
    rw [this]
    refine Integrable.indicator ?_ (measurableSet_lt measurable_fst
      (hγc.measurable.comp measurable_snd))
    rw [Measure.prod_restrict]
    exact ((hh.comp continuous_snd).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r))).mono_set
        (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  have hleft (z : ℂ) : ∫ t in Ioo 0 c, F t z = γ z * h z := by
    have h1 : (fun t ↦ F t z) = (Iio (γ z)).indicator fun _ ↦ h z := rfl
    have h2 : γ z ≤ c := by
      refine mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.2 ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    have h3 : 0 ≤ γ z := by positivity
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right h2,
      setIntegral_const, Real.volume_real_Ioo_of_le h3, sub_zero, smul_eq_mul]
  have hright : ∀ t ∈ Ioo 0 c, ∫ z in ball (0 : ℂ) r, F t z = 0 := by
    intro t ht
    set a : ℝ := -(2 * v * Real.log (t / c)) with ha
    have hapos : 0 < a := by
      have : Real.log (t / c) < 0 :=
        Real.log_neg (div_pos ht.1 hc) ((div_lt_one hc).2 ht.2)
      rw [ha, neg_pos]
      exact mul_neg_of_pos_of_neg (by positivity) this
    have h1 : (fun z ↦ F t z) = (ball (0 : ℂ) (Real.sqrt a)).indicator h := by
      ext z
      have : t < γ z ↔ z ∈ ball (0 : ℂ) (Real.sqrt a) := by
        rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg z), hγ]
        simp only
        rw [mul_comm c, ← div_lt_iff₀ hc, ← Real.log_lt_iff_lt_exp (div_pos ht.1 hc),
          lt_div_iff₀ (by positivity), ha]
        constructor <;> intro h <;> linarith
      by_cases hz : t < γ z
      · rw [indicator_of_mem (this.1 hz)]
        exact indicator_of_mem (s := {p : ℝ × ℂ | p.1 < γ p.2}) (a := (t, z)) hz _
      · rw [indicator_of_notMem (mt this.2 hz)]
        exact indicator_of_notMem (s := {p : ℝ × ℂ | p.1 < γ p.2}) (a := (t, z)) hz _
    have h2 : ball (0 : ℂ) r ∩ ball 0 (Real.sqrt a) = ball 0 (min r (Real.sqrt a)) := by
      ext z
      simp
    rw [h1, setIntegral_indicator measurableSet_ball, h2]
    exact h0 _ (lt_min hr (Real.sqrt_pos.2 hapos)) (min_le_left _ _)
  calc ∫ z in ball (0 : ℂ) r, γ z * h z
      = ∫ z in ball (0 : ℂ) r, ∫ t in Ioo 0 c, F t z := by simp only [hleft]
    _ = ∫ t in Ioo 0 c, ∫ z in ball (0 : ℂ) r, F t z :=
        (integral_integral_swap hFint).symm
    _ = 0 := setIntegral_eq_zero_of_forall_eq_zero hright

/-- The two coordinates of a Brownian increment are centred Gaussian. -/
private lemma hasLaw_increment (hB : IsPlanarBrownianMotion B P) (s δ : ℝ≥0) :
    HasLaw (fun ω ↦ (B (s + δ) ω - B s ω).re) (gaussianReal 0 δ) P ∧
      HasLaw (fun ω ↦ (B (s + δ) ω - B s ω).im) (gaussianReal 0 δ) P :=
  ⟨(hB.re.shift s).hasLaw_eval δ, (hB.im.shift s).hasLaw_eval δ⟩

/-- The expectation of a function of a Brownian increment is its integral against the Gaussian
density. -/
private lemma integral_increment_eq (hB : IsPlanarBrownianMotion B P) (s : ℝ≥0) {δ : ℝ≥0}
    (hδ : δ ≠ 0) {g : ℂ → ℝ} (hg : Measurable g) :
    ∫ ω, g (B (s + δ) ω - B s ω) ∂P = ∫ z : ℂ,
      (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ 2 * Real.exp (-‖z‖ ^ 2 / (2 * δ)) * g z := by
  have := hB.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := hasLaw_increment hB s δ
  have hind : IndepFun (fun ω ↦ (B (s + δ) ω - B s ω).re)
      (fun ω ↦ (B (s + δ) ω - B s ω).im) P :=
    hB.indepFun.comp (φ := fun p : ℝ≥0 → ℝ ↦ p (s + δ) - p s)
      (ψ := fun p : ℝ≥0 → ℝ ↦ p (s + δ) - p s) (by fun_prop) (by fun_prop)
  have hmap : P.map (fun ω ↦ ((B (s + δ) ω - B s ω).re, (B (s + δ) ω - B s ω).im))
      = (volume : Measure (ℝ × ℝ)).withDensity
        fun w ↦ gaussianPDF 0 δ w.1 * gaussianPDF 0 δ w.2 := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).1 hind,
      h1.map_eq, h2.map_eq, gaussianReal_of_var_ne_zero 0 hδ,
      prod_withDensity (measurable_gaussianPDF 0 δ) (measurable_gaussianPDF 0 δ)]
    rfl
  have hprod (w : ℝ × ℝ) : (gaussianPDF 0 δ w.1 * gaussianPDF 0 δ w.2).toReal
      = (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ 2
        * Real.exp (-‖measurableEquivRealProd.symm w‖ ^ 2 / (2 * δ)) := by
    have hn : ‖measurableEquivRealProd.symm w‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rfl
    have he : -(w.1 ^ 2 + w.2 ^ 2) / (2 * (δ : ℝ))
        = -w.1 ^ 2 / (2 * δ) + -w.2 ^ 2 / (2 * δ) := by ring
    simp only [ENNReal.toReal_mul, gaussianPDF, ENNReal.toReal_ofReal,
      gaussianPDFReal_nonneg]
    rw [hn, he, Real.exp_add]
    simp only [gaussianPDFReal, sub_zero]
    ring
  have mg : Measurable fun w : ℝ × ℝ ↦ g (measurableEquivRealProd.symm w) :=
    hg.comp measurableEquivRealProd.symm.measurable
  calc ∫ ω, g (B (s + δ) ω - B s ω) ∂P
      = ∫ w, g (measurableEquivRealProd.symm w)
          ∂P.map (fun ω ↦ ((B (s + δ) ω - B s ω).re, (B (s + δ) ω - B s ω).im)) :=
        (integral_map (h1.aemeasurable.prodMk h2.aemeasurable) mg.aestronglyMeasurable).symm
    _ = ∫ w : ℝ × ℝ, (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ 2
          * Real.exp (-‖measurableEquivRealProd.symm w‖ ^ 2 / (2 * δ))
          * g (measurableEquivRealProd.symm w) := by
        have mpdf : Measurable fun w : ℝ × ℝ ↦ gaussianPDF 0 δ w.1 * gaussianPDF 0 δ w.2 :=
          ((measurable_gaussianPDF 0 δ).comp measurable_fst).mul
            ((measurable_gaussianPDF 0 δ).comp measurable_snd)
        have hlt : ∀ w : ℝ × ℝ, gaussianPDF 0 δ w.1 * gaussianPDF 0 δ w.2 < ⊤ := fun w ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        rw [hmap, integral_withDensity_eq_integral_toReal_smul mpdf (ae_of_all _ hlt)]
        simp only [hprod, smul_eq_mul]
    _ = _ := (volume_preserving_equiv_real_prod.symm _).integral_comp
          measurableEquivRealProd.symm.measurableEmbedding
          fun z : ℂ ↦ (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ 2
            * Real.exp (-‖z‖ ^ 2 / (2 * δ)) * g z

/-- The second moment of a Brownian increment is `2 δ`. -/
theorem IsPlanarBrownianMotion.integral_norm_increment_sq (hB : IsPlanarBrownianMotion B P)
    (s δ : ℝ≥0) :
    Integrable (fun ω ↦ ‖B (s + δ) ω - B s ω‖ ^ 2) P ∧
      ∫ ω, ‖B (s + δ) ω - B s ω‖ ^ 2 ∂P = 2 * δ := by
  have := hB.isProbabilityMeasure
  have key {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 δ) P) :
      Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = δ := by
    have h1 : MemLp X 2 P := by
      have := memLp_id_gaussianReal (μ := 0) (v := δ) 2
      rw [← hX.map_eq] at this
      exact this.comp_of_map hX.aemeasurable
    refine ⟨h1.integrable_sq, ?_⟩
    have h2 : ∫ ω, X ω ∂P = 0 := by rw [hX.integral_eq, integral_id_gaussianReal]
    rw [← variance_of_integral_eq_zero hX.aemeasurable h2, hX.variance_eq,
      variance_id_gaussianReal]
  obtain ⟨h1, h2⟩ := hasLaw_increment hB s δ
  have e (ω : Ω) : ‖B (s + δ) ω - B s ω‖ ^ 2
      = (B (s + δ) ω - B s ω).re ^ 2 + (B (s + δ) ω - B s ω).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [e]
  refine ⟨(key h1).1.add (key h2).1, ?_⟩
  rw [integral_add (key h1).1 (key h2).1, (key h1).2, (key h2).2, two_mul]

/-- The fourth moment of a Brownian increment. -/
private lemma integral_norm_increment_pow_four_le (hB : IsPlanarBrownianMotion B P) (s δ : ℝ≥0) :
    Integrable (fun ω ↦ ‖B (s + δ) ω - B s ω‖ ^ 4) P ∧
      ∫ ω, ‖B (s + δ) ω - B s ω‖ ^ 4 ∂P
        ≤ 4 * (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
  have hmom : ∫ x, x ^ 4 ∂gaussianReal 0 δ = (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
    have h1 : (gaussianReal 0 1).map (Real.sqrt δ * ·) = gaussianReal 0 δ := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      exact Real.sq_sqrt δ.coe_nonneg
    have h2 : Real.sqrt δ ^ 4 = (δ : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt δ.coe_nonneg]
    rw [← h1, integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow, h2]
    rw [integral_const_mul, mul_comm]
  have key {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 δ) P) :
      Integrable (fun ω ↦ X ω ^ 4) P ∧
        ∫ ω, X ω ^ 4 ∂P = (∫ x, x ^ 4 ∂gaussianReal 0 1) * δ ^ 2 := by
    constructor
    · have h1 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 δ) := by
        have := (memLp_id_gaussianReal (μ := 0) (v := δ) 4).integrable_norm_pow (p := 4) (by simp)
        refine this.congr (ae_of_all _ fun x ↦ ?_)
        simp [Even.pow_abs (show Even 4 by decide)]
      rw [← hX.map_eq] at h1
      exact h1.comp_aemeasurable hX.aemeasurable
    · rw [← hmom]
      exact hX.integral_comp (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
  obtain ⟨h1, h2⟩ := hasLaw_increment hB s δ
  have hle (z : ℂ) : ‖z‖ ^ 4 ≤ 2 * (z.re ^ 4 + z.im ^ 4) := by
    have : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.sq_norm, Complex.normSq_apply, sq z.re,
        sq z.im]
    rw [this]
    linear_combination sq_nonneg (z.re ^ 2 - z.im ^ 2)
  have hsum : Integrable (fun ω ↦ 2 * ((B (s + δ) ω - B s ω).re ^ 4
      + (B (s + δ) ω - B s ω).im ^ 4)) P :=
    ((key h1).1.add (key h2).1).const_mul _
  have mZ : AEMeasurable (fun ω ↦ B (s + δ) ω - B s ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hI : Integrable (fun ω ↦ ‖B (s + δ) ω - B s ω‖ ^ 4) P := by
    refine hsum.mono' (mZ.norm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle _
  refine ⟨hI, (integral_mono hI hsum fun ω ↦ hle _).trans_eq ?_⟩
  rw [integral_const_mul, integral_add (key h1).1 (key h2).1, (key h1).2, (key h2).2]
  ring

/-- If the integrals of `h` over all balls centred at the origin with radius at most `r` vanish,
then the part of `E h(B (s + δ) - B s)` coming from `B(0, r)` vanishes. -/
private lemma integral_indicator_ball_increment_eq_zero (hB : IsPlanarBrownianMotion B P)
    (s : ℝ≥0) {δ : ℝ≥0} (hδ : δ ≠ 0) {h : ℂ → ℝ} (hh : Continuous h) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ ρ, 0 < ρ → ρ ≤ r → ∫ z in ball 0 ρ, h z = 0) :
    ∫ ω, (ball 0 r).indicator h (B (s + δ) ω - B s ω) ∂P = 0 := by
  rw [integral_increment_eq hB s hδ (hh.measurable.indicator measurableSet_ball)]
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have h1 := setIntegral_ball_gaussian_mul_eq_zero hh hr
    (c := (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ 2) (v := δ)
    (pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) 2) hδ0
    h0
  rw [← integral_indicator measurableSet_ball] at h1
  refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans h1
  exact (indicator_mul_right (ball (0 : ℂ) r)
    (fun z ↦ (Real.sqrt (2 * Real.pi * δ))⁻¹ ^ 2 * Real.exp (-‖z‖ ^ 2 / (2 * δ))) h).symm

/-- **The local estimate.** Let `f` be continuous with `|f| ≤ M`, and `λ ≥ 0`, such that
`z ↦ f (y + z) - f y - λ ‖z‖²` has integral zero over the discs centred at `0` of radius less than
`η`. Then `E f(y + B (s + δ) - B s) = f y + 2 λ δ + O(δ²)`. -/
theorem exists_abs_integral_increment_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℂ},
      IsPlanarBrownianMotion B P → ∀ {f : ℂ → ℝ} {M η lam : ℝ} {y : ℂ}, Continuous f →
      (∀ x, |f x| ≤ M) → 0 < η → 0 ≤ lam →
      (∀ ρ, 0 < ρ → ρ < η → ∫ z in ball 0 ρ, (f (y + z) - f y - lam * ‖z‖ ^ 2) = 0) →
      ∀ s δ : ℝ≥0, |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y - lam * (2 * δ)|
        ≤ C * (M / η ^ 4 + lam / η ^ 2) * δ ^ 2 := by
  set m : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1 with hm
  have : 0 ≤ m := integral_nonneg fun x ↦ by positivity
  refine ⟨128 * m, by positivity, ?_⟩
  intro Ω _ P B hB f M η lam y hf hfM hη hlam hmean s δ
  have := hB.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM y)
  set h : ℂ → ℝ := fun z ↦ f (y + z) - f y - lam * ‖z‖ ^ 2 with hhdef
  have hh : Continuous h := by fun_prop
  have hZ : AEMeasurable (fun ω ↦ B (s + δ) ω - B s ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hbound (z : ℂ) : ‖h z‖ ≤ 2 * M + lam * ‖z‖ ^ 2 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hfM _) (hfM _))
    · rw [Real.norm_of_nonneg (by positivity)]
  obtain ⟨h2i, h2⟩ := hB.integral_norm_increment_sq s δ
  have hfi : Integrable (fun ω ↦ f (y + (B (s + δ) ω - B s ω))) P :=
    Integrable.of_bound ((hf.comp (continuous_const_add y)).comp_aestronglyMeasurable
      hZ.aestronglyMeasurable) M (ae_of_all _ fun ω ↦ hfM _)
  have hdom : Integrable (fun ω ↦ 2 * M + lam * ‖B (s + δ) ω - B s ω‖ ^ 2) P :=
    (integrable_const _).add (h2i.const_mul _)
  have hint : Integrable (fun ω ↦ h (B (s + δ) ω - B s ω)) P :=
    hdom.mono' (hh.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ hbound _)
  have hsub : ∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y - lam * (2 * δ)
      = ∫ ω, h (B (s + δ) ω - B s ω) ∂P := by
    rw [integral_sub (f := fun ω ↦ f (y + (B (s + δ) ω - B s ω)) - f y)
        (hfi.sub (integrable_const _)) (h2i.const_mul _),
      integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, h2]
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [hsub]
    simp [hhdef]
  set r : ℝ := η / 2 with hr
  have hr0 : 0 < r := half_pos hη
  have hin : ∫ ω, (ball 0 r).indicator h (B (s + δ) ω - B s ω) ∂P = 0 :=
    integral_indicator_ball_increment_eq_zero hB s hδ hh hr0
      fun ρ hρ hρr ↦ hmean ρ hρ (hρr.trans_lt (half_lt_self hη))
  have hout : ∫ ω, h (B (s + δ) ω - B s ω) ∂P
      = ∫ ω, (ball 0 r)ᶜ.indicator h (B (s + δ) ω - B s ω) ∂P := by
    have h1 : Integrable (fun ω ↦ (ball 0 r).indicator h (B (s + δ) ω - B s ω)) P :=
      hdom.mono' ((hh.measurable.indicator measurableSet_ball).comp_aemeasurable
        hZ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ _).trans (hbound _))
    rw [indicator_compl]
    simp only [Pi.sub_apply]
    rw [integral_sub hint h1, hin, sub_zero]
  obtain ⟨h4i, h4⟩ := integral_norm_increment_pow_four_le hB s δ
  have htail (z : ℂ) : ‖(ball 0 r)ᶜ.indicator h z‖
      ≤ (2 * M / r ^ 4 + lam / r ^ 2) * ‖z‖ ^ 4 := by
    by_cases hz : z ∈ (ball (0 : ℂ) r)ᶜ
    · rw [indicator_of_mem hz]
      have hz' : r ≤ ‖z‖ := by simpa using hz
      refine (hbound z).trans ?_
      rw [add_mul]
      refine add_le_add ?_ ?_
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc,
          show ‖z‖ ^ 4 = ‖z‖ ^ 2 * ‖z‖ ^ 2 by ring]
        gcongr
    · rw [indicator_of_notMem hz, norm_zero]
      positivity
  rw [hsub, hout, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h4i.const_mul _)
    (ae_of_all _ fun ω ↦ htail _)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have e : (2 * M / r ^ 4 + lam / r ^ 2) * (4 * m * δ ^ 2)
      = 4 * m * δ ^ 2 * (32 * (M / η ^ 4) + 4 * (lam / η ^ 2)) := by
    rw [hr]
    field_simp
    ring
  have h0 : 0 ≤ 4 * m * δ ^ 2 := by positivity
  have h5 : 0 ≤ lam / η ^ 2 := by positivity
  rw [← hm, e]
  refine (mul_le_mul_of_nonneg_left (show 32 * (M / η ^ 4) + 4 * (lam / η ^ 2)
    ≤ 32 * (M / η ^ 4 + lam / η ^ 2) by linarith) h0).trans_eq ?_
  ring

end PolyaTchebotarev
