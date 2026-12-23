/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.LocalModel
public import TauCeti.Algebra.Polynomial.BigOperators

/-!
# The equation of Problem 2

The differential equation (4.1) of J. Ortega-Cerdà and B. Pridhnani, *The Pólya–Tchebotaröv
problem*, for an admissible map `f` of Problem 2, and the fact that it determines `f` once `f' 0`
is fixed.

`IsGoluzinMap.inv_equation` obtains (4.1) from Goluzin's equation for `1 / f` by the change of
variable `w ↦ 1 / w`. For the uniqueness (`eqOn_of_differentialEquation_aux`) the equation is
written as `z f' / f = S (f)`, where `S` is the square root with `S 0 = 1` of the rational function
on the right hand side. If `ψ' w = (S w ⁻¹ - 1) / w` and `Φ w = w * exp (ψ w)`, then
`Φ (f z) = f' 0 * z`: the function `Φ (f z) / z = dslope f 0 z * exp (ψ (f z))` is analytic at `0`
and has derivative zero. Since `Φ` is injective near `0`, this determines `f`.

See `blueprint/M20_Equation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `∏ (w⁻¹ - b⁻¹) = (∏ (w - b)) / (w ^ card B * ∏ (-b))` for nonzero `w` and `b`. -/
private lemma prod_inv_sub_inv {w : ℂ} (hw : w ≠ 0) {B : Multiset ℂ} (hB : (0 : ℂ) ∉ B) :
    (B.map fun b ↦ w⁻¹ - b⁻¹).prod =
      (B.map fun b ↦ w - b).prod / (w ^ B.card * (B.map fun b ↦ -b).prod) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    rw [Multiset.mem_cons, not_or] at hB
    have ha : a ≠ 0 := Ne.symm hB.1
    have hprod : (B.map fun b ↦ -b).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      simpa using hB.2
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih hB.2, pow_succ]
    field_simp
    ring

/-- The change of variable in the differential equation. -/
theorem IsGoluzinMap.inv_equation {E : Finset ℂ} {P : ℂ[X]} {f : ℂ → ℂ} {c : ℂ}
    (hf : IsAdmissibleMap E f)
    (h : IsGoluzinMap (insert 0 (E.image Inv.inv)) P (fun z ↦ (f z)⁻¹) c) :
    ∃ B : Multiset ℂ, B.card + P.rootMultiplicity 0 = E.card - 1 ∧ (0 : ℂ) ∉ B ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
        (z * deriv f z / f z) ^ 2 * (B.map fun b ↦ f z - b).prod =
          (B.map fun b ↦ -b).prod / (∏ a ∈ E, -a) * ∏ a ∈ E, (f z - a) := by
  have h0E : (0 : ℂ) ∉ E := fun h0 ↦
    hf.mapsTo (mem_ball_self one_pos) (by rw [hf.map_zero]; exact h0)
  have h0E' : (0 : ℂ) ∉ E.image Inv.inv := by simpa using h0E
  have hcard : (insert (0 : ℂ) (E.image Inv.inv)).card = E.card + 1 := by
    rw [Finset.card_insert_of_notMem h0E', Finset.card_image_of_injective _ inv_injective]
  set R : Multiset ℂ := P.roots.filter fun b ↦ ¬ b = 0 with hR
  set j := P.rootMultiplicity 0
  have hroots : P.roots = Multiset.replicate j 0 + R := by
    conv_lhs => rw [← Multiset.filter_add_not (fun b ↦ b = 0) P.roots]
    rw [Multiset.filter_eq', Polynomial.count_roots]
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hR0 : (0 : ℂ) ∉ R := by simp [hR]
  set B : Multiset ℂ := R.map Inv.inv with hBdef
  have hB0 : (0 : ℂ) ∉ B := by simpa [hBdef] using hR0
  have hRB : R = B.map Inv.inv := by simp [hBdef, Multiset.map_map]
  have hdeg : B.card + j = E.card - 1 := by
    have h1 := congrArg Multiset.card hroots
    rw [← hsplit.natDegree_eq_card_roots, h.natDegree, hcard, Multiset.card_add,
      Multiset.card_replicate] at h1
    rw [hBdef, Multiset.card_map]
    omega
  refine ⟨B, hdeg, hB0, fun z hz hz0 ↦ ?_⟩
  set w := f z with hwdef
  have hw : w ≠ 0 := fun h0 ↦
    hz0 (hf.injOn hz (mem_ball_self one_pos) (by rw [← hwdef, h0, hf.map_zero]))
  have hfd : HasDerivAt f (deriv f z) z :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hFd : deriv (fun z ↦ (f z)⁻¹) z = -deriv f z / w ^ 2 := (hfd.fun_inv hw).deriv
  have hA : ∏ a ∈ insert (0 : ℂ) (E.image Inv.inv), (w⁻¹ - a) =
      (∏ a ∈ E, (w - a)) / (w ^ (E.card + 1) * ∏ a ∈ E, -a) := by
    rw [Finset.prod_insert h0E', Finset.prod_image inv_injective.injOn, sub_zero]
    have := prod_inv_sub_inv hw (B := E.val) h0E
    rw [Finset.prod_eq_multiset_prod, this, Finset.card_val, pow_succ]
    simp only [Finset.prod_eq_multiset_prod]
    field_simp
  have hP : P.eval w⁻¹ =
      (B.map fun b ↦ w - b).prod / (w ^ (B.card + j) * (B.map fun b ↦ -b).prod) := by
    rw [hsplit.eval_eq_prod_roots_of_monic h.monic, hroots, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, sub_zero, hRB, Multiset.map_map]
    simp only [Function.comp_def]
    rw [prod_inv_sub_inv hw hB0, pow_add, inv_pow]
    field_simp
  have hode := h.ode z ⟨hz, hz0⟩
  rw [← hwdef, hA, hP, hFd, hdeg] at hode
  have hBne : (B.map fun b ↦ -b).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    simpa using hB0
  have hEne : ∏ a ∈ E, -a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a ha ↦ neg_ne_zero.2 fun h0 ↦ h0E (h0 ▸ ha)
  have hn : E.card + 1 = (E.card - 1) + 2 := by
    have := h.two_le
    omega
  rw [hn, pow_add] at hode
  have hwn : w ^ (E.card - 1) ≠ 0 := pow_ne_zero _ hw
  field_simp at hode ⊢
  linear_combination -hode

/-- A function with a derivative at every point near `z₀` is analytic at `z₀`. -/
private lemma analyticAt_of_eventually_hasDerivAt {f f' : ℂ → ℂ} {z₀ : ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, HasDerivAt f (f' z) z) : AnalyticAt ℂ f z₀ := by
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 h
  exact DifferentiableOn.analyticAt (s := V)
    (fun w hw ↦ (hV w hw).differentiableAt.differentiableWithinAt) (hVo.mem_nhds h0V)

/-- Near the origin, `z f' / f = S f` for a solution of `(z f')² = f² R f` with `f' 0 ≠ 0`, where
`S` is the square root of `R` with `S 0 = 1`; here `f' z / dslope f 0 z = z f' z / f z`. -/
private lemma eventually_deriv_div_dslope_eq {R S f : ℂ → ℂ}
    (hS : ∀ᶠ w in 𝓝 (0 : ℂ), S w ^ 2 = R w) (hSc : ContinuousAt S 0) (hS0 : S 0 = 1)
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0)
    (hfe : ∀ᶠ z in 𝓝 (0 : ℂ), (z * deriv f z) ^ 2 = f z ^ 2 * R (f z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z / dslope f 0 z = S (f z) := by
  set u : ℂ → ℂ := dslope f 0
  have hfu : ∀ z, f z = z * u z := by
    intro z
    have h1 : (z - 0) • dslope f 0 z = f z - f 0 := sub_smul_dslope f 0 z
    rw [hf0, sub_zero, sub_zero, smul_eq_mul] at h1
    exact h1.symm
  have hu0 : u 0 = deriv f 0 := dslope_same f 0
  have hua : AnalyticAt ℂ u 0 := by
    obtain ⟨p, hp⟩ := hf
    exact ⟨_, hp.dslope_fslope⟩
  have hu0' : u 0 ≠ 0 := hu0 ▸ hd0
  have hfc : Tendsto f (𝓝 0) (𝓝 0) := by
    have := hf.continuousAt.tendsto
    rwa [hf0] at this
  set g : ℂ → ℂ := fun z ↦ deriv f z / u z with hg
  have hgc : ContinuousAt g 0 := hf.deriv.continuousAt.div hua.continuousAt hu0'
  have hg0 : g 0 = 1 := by
    simp only [hg, hu0]
    exact div_self hd0
  have hune : ∀ᶠ z in 𝓝 (0 : ℂ), u z ≠ 0 := hua.continuousAt.eventually_ne hu0'
  have hgS : ∀ᶠ z in 𝓝 (0 : ℂ), g z = S (f z) := by
    have hsq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ^ 2 = S (f z) ^ 2 := by
      filter_upwards [(hfe.and (hune.and (hfc.eventually hS))).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z ⟨h1, h2, h3⟩ (hz : z ≠ 0)
      rw [h3]
      rw [hfu z] at h1 ⊢
      simp only [hg]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 h2)]
      apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      linear_combination h1
    have hSf : ContinuousAt (fun z ↦ S (f z)) 0 :=
      ContinuousAt.comp (f := f) (by rwa [hf0]) hf.continuousAt
    have hsum : ∀ᶠ z in 𝓝 (0 : ℂ), g z + S (f z) ≠ 0 := by
      refine (hgc.add hSf).eventually_ne ?_
      simp only [Pi.add_apply, hg0, hf0, hS0]
      norm_num
    have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = S (f z) := by
      filter_upwards [hsq, hsum.filter_mono nhdsWithin_le_nhds] with z h1 h2
      have h3 : (g z - S (f z)) * (g z + S (f z)) = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h2)
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with z hz
    rcases eq_or_ne z 0 with rfl | h0
    · rw [hg0, hf0, hS0]
    · exact hz h0
  exact hgS

/-- Near the origin, a solution `f` of the differential equation satisfies `Φ (f z) = f' 0 * z`,
where `Φ w = w * exp (ψ w)` and `ψ' w = (S w ⁻¹ - 1) / w`, `S` being the square root of the right
hand side. -/
private lemma eventually_linearised {R S ψ : ℂ → ℂ} {f : ℂ → ℂ}
    (hS : ∀ᶠ w in 𝓝 (0 : ℂ), S w ^ 2 = R w) (hSc : ContinuousAt S 0) (hS0 : S 0 = 1)
    (hψ : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt ψ (dslope (fun w ↦ (S w)⁻¹) 0 w) w) (hψ0 : ψ 0 = 0)
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) (hd0 : deriv f 0 ≠ 0)
    (hfe : ∀ᶠ z in 𝓝 (0 : ℂ), (z * deriv f z) ^ 2 = f z ^ 2 * R (f z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z * cexp (ψ (f z)) = deriv f 0 * z := by
  set u : ℂ → ℂ := dslope f 0
  have hfu : ∀ z, f z = z * u z := by
    intro z
    have h1 : (z - 0) • dslope f 0 z = f z - f 0 := sub_smul_dslope f 0 z
    rw [hf0, sub_zero, sub_zero, smul_eq_mul] at h1
    exact h1.symm
  have hu0 : u 0 = deriv f 0 := dslope_same f 0
  have hua : AnalyticAt ℂ u 0 := by
    obtain ⟨p, hp⟩ := hf
    exact ⟨_, hp.dslope_fslope⟩
  have hu0' : u 0 ≠ 0 := hu0 ▸ hd0
  have hfc : Tendsto f (𝓝 0) (𝓝 0) := by
    have := hf.continuousAt.tendsto
    rwa [hf0] at this
  have hune : ∀ᶠ z in 𝓝 (0 : ℂ), u z ≠ 0 := hua.continuousAt.eventually_ne hu0'
  have hgS : ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z / u z = S (f z) :=
    eventually_deriv_div_dslope_eq hS hSc hS0 hf hf0 hd0 hfe
  -- the function `Φ (f z) / z` is constant
  set k : ℂ → ℂ := fun z ↦ u z * cexp (ψ (f z)) with hk
  have hSne : ∀ᶠ w in 𝓝 (0 : ℂ), S w ≠ 0 := hSc.eventually_ne (by simp [hS0])
  have hk' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → HasDerivAt k 0 z := by
    filter_upwards [hune, hfc.eventually hψ, hfc.eventually hSne, hgS,
      hua.eventually_analyticAt, hf.eventually_analyticAt] with z h1 h2 h3 h4 h5 h6 hz
    have hfz : f z ≠ 0 := by
      rw [hfu z]
      exact mul_ne_zero hz h1
    have hud : HasDerivAt u (deriv u z) z := h5.differentiableAt.hasDerivAt
    have hfd : HasDerivAt f (u z + z * deriv u z) z := by
      have := (hasDerivAt_id z).mul hud
      simp only [id_eq, one_mul] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall hfu)
    have h7 : u z + z * deriv u z = S (f z) * u z := by
      rw [← hfd.deriv, ← h4, div_mul_cancel₀ _ h1]
    have h8 := hud.mul ((h2.comp z hfd).cexp)
    refine h8.congr_deriv ?_
    have h9 : dslope (fun w ↦ (S w)⁻¹) 0 (f z) = ((S (f z))⁻¹ - 1) / f z := by
      rw [dslope_of_ne _ hfz, slope_def_field, hS0, inv_one, sub_zero]
    have h10 : deriv u z = (S (f z) - 1) * u z / z := by
      rw [eq_div_iff hz]
      linear_combination h7
    simp only [Function.comp_apply]
    rw [h9, h7, h10, hfu z]
    rw [hfu z] at h3
    field_simp
    ring
  have hka : AnalyticAt ℂ k 0 :=
    hua.mul ((analyticAt_of_eventually_hasDerivAt hψ).comp_of_eq hf hf0).cexp
  have hkd : ∀ᶠ z in 𝓝 (0 : ℂ), deriv k z = 0 := by
    have h1 : deriv k =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hk'] with z hz h0
      exact (hz h0).deriv
    exact ((hka.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).1 h1)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hkd.and hka.eventually_analyticAt)
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  have hconst : k z = k 0 := by
    refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun x hx ↦ (hball x hx).2.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hball x hx).1) hz (mem_ball_self hr)
  have hk0 : k 0 = deriv f 0 := by simp only [hk, hf0, hψ0, Complex.exp_zero, mul_one, hu0]
  rw [← hk0, ← hconst, hfu z]
  simp only [hk, hfu z]
  ring

/-- A function `R` analytic at `0` with `R 0 = 1` has a square root `S` with `S 0 = 1` near `0`,
and there is a primitive `ψ` of `(S w ⁻¹ - 1) / w` with `ψ 0 = 0`. -/
private lemma exists_sqrt_and_primitive {R : ℂ → ℂ} (hRa : AnalyticAt ℂ R 0) (hR0 : R 0 = 1) :
    ∃ S ψ : ℂ → ℂ, (∀ᶠ w in 𝓝 (0 : ℂ), S w ^ 2 = R w) ∧ ContinuousAt S 0 ∧ S 0 = 1 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt ψ (dslope (fun w ↦ (S w)⁻¹) 0 w) w) ∧ ψ 0 = 0 := by
  obtain ⟨v, hv, hv0, hvR⟩ := exists_analytic_sqrt hRa (by rw [hR0]; exact one_ne_zero)
  set S : ℂ → ℂ := fun w ↦ v w / v 0 with hS
  have hSa : AnalyticAt ℂ S 0 := hv.div analyticAt_const hv0
  have hS0 : S 0 = 1 := div_self hv0
  have hS2 : ∀ᶠ w in 𝓝 (0 : ℂ), S w ^ 2 = R w := by
    filter_upwards [hvR] with w hw
    rw [hS, div_pow, hw, hvR.self_of_nhds, hR0, div_one]
  set q : ℂ → ℂ := dslope (fun w ↦ (S w)⁻¹) 0
  have hqa : AnalyticAt ℂ q 0 := by
    obtain ⟨p, hp⟩ := hSa.inv (by rw [hS0]; exact one_ne_zero)
    exact ⟨_, hp.dslope_fslope⟩
  obtain ⟨r, hr, hqr⟩ := Metric.eventually_nhds_iff_ball.1 hqa.eventually_analyticAt
  obtain ⟨ψ₀, hψ₀⟩ := (show DifferentiableOn ℂ q (ball 0 r) from
    fun w hw ↦ (hqr w hw).differentiableAt.differentiableWithinAt).isExactOn_ball
  refine ⟨S, fun w ↦ ψ₀ w - ψ₀ 0, hS2, hSa.continuousAt, hS0, ?_, sub_self _⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw
  exact (hψ₀ w hw).sub_const _

/-- Once the derivative at the origin is fixed, the differential equation has only one analytic
solution. -/
theorem eqOn_of_differentialEquation_aux {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hd : deriv f 0 = deriv g 0) (hd0 : deriv f 0 ≠ 0)
    (hfe : ∀ z ∈ ball (0 : ℂ) 1, (z * deriv f z) ^ 2 * (B.map fun b ↦ f z - b).prod *
      (A.map fun a ↦ -a).prod = (B.map fun b ↦ -b).prod * f z ^ 2 * (A.map fun a ↦ f z - a).prod)
    (hge : ∀ z ∈ ball (0 : ℂ) 1, (z * deriv g z) ^ 2 * (B.map fun b ↦ g z - b).prod *
      (A.map fun a ↦ -a).prod = (B.map fun b ↦ -b).prod * g z ^ 2 * (A.map fun a ↦ g z - a).prod) :
    EqOn f g (ball 0 1) := by
  set a : ℂ := (A.map fun a ↦ -a).prod with ha
  set b : ℂ := (B.map fun b ↦ -b).prod with hb
  have ha0 : a ≠ 0 := Multiset.prod_ne_zero (by simpa using hA)
  have hb0 : b ≠ 0 := Multiset.prod_ne_zero (by simpa using hB)
  have hpa : ∀ s : Multiset ℂ, Differentiable ℂ fun w ↦ (s.map fun a ↦ w - a).prod :=
    fun s ↦ funext (Polynomial.eval_multiset_prod_X_sub_C s) ▸ Polynomial.differentiable _
  set R : ℂ → ℂ := fun w ↦
    b * (A.map fun a ↦ w - a).prod / (a * (B.map fun b ↦ w - b).prod) with hR
  have hB00 : (B.map fun b' ↦ (0 : ℂ) - b').prod = b := by simp only [zero_sub, hb]
  have hR0 : R 0 = 1 := by
    have hA00 : (A.map fun a' ↦ (0 : ℂ) - a').prod = a := by simp only [zero_sub, ha]
    simp only [hR, hA00, hB00]
    rw [mul_comm]
    exact div_self (mul_ne_zero ha0 hb0)
  have hBne : ∀ᶠ w in 𝓝 (0 : ℂ), (B.map fun b ↦ w - b).prod ≠ 0 :=
    (hpa B).continuous.continuousAt.eventually_ne (hB00.symm ▸ hb0)
  have hRa : AnalyticAt ℂ R 0 := by
    refine (((hpa A).analyticAt 0).const_smul (c := b)).div
      (((hpa B).analyticAt 0).const_smul (c := a)) ?_
    simp only [hB00]
    exact mul_ne_zero ha0 hb0
  obtain ⟨S, ψ, hS2, hSc, hS0, hψ, hψ0⟩ := exists_sqrt_and_primitive hRa hR0
  set Φ : ℂ → ℂ := fun w ↦ w * cexp (ψ w)
  have hψa : AnalyticAt ℂ ψ 0 := analyticAt_of_eventually_hasDerivAt hψ
  have hΦa : AnalyticAt ℂ Φ 0 := analyticAt_id.mul hψa.cexp
  have hΦd : HasStrictDerivAt Φ 1 0 := by
    have h1 : HasDerivAt Φ 1 0 := by
      refine ((hasDerivAt_id (0 : ℂ)).mul hψa.differentiableAt.hasDerivAt.cexp).congr_deriv ?_
      simp [hψ0]
    have h2 := hΦa.hasStrictDerivAt
    rwa [h1.deriv] at h2
  -- both solutions are linearised by `Φ`
  have key : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) → F 0 = 0 → deriv F 0 ≠ 0 →
      (∀ z ∈ ball (0 : ℂ) 1, (z * deriv F z) ^ 2 * (B.map fun b ↦ F z - b).prod * a =
        b * F z ^ 2 * (A.map fun a ↦ F z - a).prod) →
      ∀ᶠ z in 𝓝 (0 : ℂ), Φ (F z) = deriv F 0 * z := by
    intro F hF hF0 hFd hFe
    have hFa : AnalyticAt ℂ F 0 := hF.analyticAt (ball_mem_nhds 0 one_pos)
    have hFc : Tendsto F (𝓝 0) (𝓝 0) := by
      have := hFa.continuousAt.tendsto
      rwa [hF0] at this
    refine eventually_linearised hS2 hSc hS0 hψ hψ0 hFa hF0 hFd ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, hFc.eventually hBne] with z hz hzB
    simp only [hR]
    rw [mul_div_assoc', eq_div_iff (mul_ne_zero ha0 hzB)]
    linear_combination hFe z hz
  have hfa : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd isOpen_ball
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hfg : f =ᶠ[𝓝 0] g := by
    have hΦinv := (hΦd.hasStrictFDerivAt_equiv one_ne_zero).eventually_left_inverse
    have hfc : Tendsto f (𝓝 0) (𝓝 0) := by
      have := (hfa 0 (mem_ball_self one_pos)).continuousAt.tendsto
      rwa [hf0] at this
    have hgc : Tendsto g (𝓝 0) (𝓝 0) := by
      have := (hga 0 (mem_ball_self one_pos)).continuousAt.tendsto
      rwa [hg0] at this
    filter_upwards [key f hf hf0 hd0 hfe, key g hg hg0 (hd ▸ hd0) hge, hfc.eventually hΦinv,
      hgc.eventually hΦinv] with z h1 h2 h3 h4
    rw [← h3, ← h4, h1, h2, hd]
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self one_pos) hfg

end PolyaTchebotarev
