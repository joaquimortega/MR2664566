/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Extraction
public import TauCeti.Algebra.Polynomial.BigOperators

/-!
# The critical trajectories

For a solution `F` of Goluzin's differential equation with `P = ∏_{b ∈ B} (X - b)`, continuous up
to the circle, the omitted set is the union of the closures of the critical trajectories of the
quadratic differential `-∏ (w - b) / ∏ (w - a) dw²` (Theorem 1.2 of J. Ortega-Cerdà and
B. Pridhnani, *The Pólya–Tchebotaröv problem*): `IsGoluzinMap.omitted_eq_iUnion`.

A critical trajectory stays in the omitted set (`IsGoluzinMap.trajectory_subset`): in terms of the
local coordinate `S` it satisfies `(S ∘ γ)'² = -4 r (S ∘ γ)` with `r > 0`, so `S (γ t)` is a
nonpositive real number, and such points are omitted. Only this implication of the local
description of the omitted set is needed; it is proved by compactness (`eventually_mem_omitted`),
without the finiteness of the preimages. Conversely the images under `F` of the arcs of the
partition are critical trajectories, and they cover the omitted set.

See `blueprint/M19_Trajectories.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A complex number whose square is a nonpositive real number is purely imaginary. -/
private lemma re_eq_zero_of_sq {z : ℂ} (hre : (z ^ 2).re ≤ 0) (him : (z ^ 2).im = 0) :
    z.re = 0 := by
  rw [sq, mul_re] at hre
  rw [sq, mul_im] at him
  by_contra h
  have h1 : z.im = 0 := by
    have : z.re * z.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h
  rw [h1, mul_zero, sub_zero] at hre
  exact h (mul_self_eq_zero.1 (le_antisymm hre (mul_self_nonneg _)))

private lemma isRoot_prod_X_sub_C (B : Multiset ℂ) (w : ℂ) :
    (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod.IsRoot w ↔ w ∈ B := by
  rw [Polynomial.IsRoot, Polynomial.eval_multiset_prod_X_sub_C, Multiset.prod_eq_zero_iff,
    Multiset.mem_map]
  simp [sub_eq_zero]

/-- A critical trajectory avoids the zeros and the poles of `Q`, and there
`P γ'² = -r ∏ (γ - a)` with `r > 0`. -/
private lemma IsCriticalTrajectory.exists_pos_eq {E : Finset ℂ} {B : Multiset ℂ} {γ : ℝ → ℂ}
    (hγ : IsCriticalTrajectory E B γ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∏ a ∈ E, (γ t - a) ≠ 0 ∧ (B.map fun b ↦ γ t - b).prod ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (B.map fun b ↦ γ t - b).prod * deriv γ t ^ 2 = -r * ∏ a ∈ E, (γ t - a) := by
  obtain ⟨r, hr, he⟩ := hγ.pos t ht
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  unfold goluzinQ at he
  have hA : ∏ a ∈ E, (γ t - a) ≠ 0 := by
    intro h0
    rw [h0, div_zero, zero_mul] at he
    exact hr0 he.symm
  have hP : (B.map fun b ↦ γ t - b).prod ≠ 0 := by
    intro h0
    rw [h0, neg_zero, zero_div, zero_mul] at he
    exact hr0 he.symm
  refine ⟨hA, hP, r, hr, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hA] at he
  linear_combination -he

namespace IsGoluzinMap

variable {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}

/-- Near a point of the omitted set, the points where the local coordinate is a nonpositive real
number are omitted. -/
private lemma eventually_mem_omitted (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w₀ : ℂ} (hw₀ : w₀ ∈ omitted F) {S : ℂ → ℂ}
    (hS : AnalyticAt ℂ S w₀) (hS0 : S w₀ = 0)
    (hSo : analyticOrderAt S w₀ = localOrder E P w₀)
    (hSd : ∀ᶠ w in 𝓝 w₀, deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w) :
    ∀ᶠ w in 𝓝 w₀, (S w).re ≤ 0 → (S w).im = 0 → w ∈ omitted F := by
  by_contra hcon
  obtain ⟨x, hx, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  simp only [Classical.not_imp] at hbad
  have hpre : ∀ n, x n ∈ F '' (ball (0 : ℂ) 1 \ {0}) := fun n ↦ not_not.1 (hbad n).2.2
  choose z hz hFz using hpre
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    fun n ↦ ball_subset_closedBall (hz n).1
  have hxφ : Tendsto (fun n ↦ F (z (φ n))) atTop (𝓝 w₀) := by
    simp only [hFz]
    exact hx.comp hφ.tendsto_atTop
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    obtain ⟨hc, g, hg, hFg⟩ := h.hasSimplePole
    have h1 : Tendsto (fun n ↦ z (φ n) * F (z (φ n))) atTop (𝓝 (0 * w₀)) := hlim.mul hxφ
    have h2 : Tendsto (fun n ↦ c + z (φ n) * g (z (φ n))) atTop (𝓝 (c + 0 * g 0)) :=
      tendsto_const_nhds.add (hlim.mul
        ((hg.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.comp hlim))
    have h3 : (fun n ↦ z (φ n) * F (z (φ n))) = fun n ↦ c + z (φ n) * g (z (φ n)) := by
      funext n
      have h0 : z (φ n) ≠ 0 := (hz (φ n)).2
      rw [hFg _ (hz (φ n))]
      field_simp
    rw [h3] at h1
    have h4 := tendsto_nhds_unique h1 h2
    rw [zero_mul, zero_mul, add_zero] at h4
    exact hc h4.symm
  have hζmem : ζ ∈ closedBall (0 : ℂ) 1 \ {0} := ⟨hζ, hζ0⟩
  have hwithin : Tendsto (fun n ↦ z (φ n)) atTop (𝓝[closedBall 0 1 \ {0}] ζ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦
      ⟨ball_subset_closedBall (hz (φ n)).1, (hz (φ n)).2⟩⟩
  have hFζ : F ζ = w₀ := tendsto_nhds_unique ((hcont ζ hζmem).tendsto.comp hwithin) hxφ
  have hζ1 : ‖ζ‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt ↦ ?_)
    exact hw₀ ⟨ζ, ⟨mem_ball_zero_iff.2 hlt, hζ0⟩, hFζ⟩
  subst hFζ
  have hlog := h.eventually_eq_log_sq hcont hζ1 hS hS0 hSo hSd
  have hwithin' : Tendsto (fun n ↦ z (φ n)) atTop (𝓝[closedBall 0 1] ζ) :=
    hwithin.mono_right (nhdsWithin_mono _ sdiff_subset)
  obtain ⟨n, hn⟩ := (hwithin'.eventually hlog).exists
  rw [hFz] at hn
  have h1 := (hbad (φ n)).1
  have h2 := (hbad (φ n)).2.1
  rw [hn] at h1 h2
  have h3 := re_eq_zero_of_sq h1 h2
  have h0 : z (φ n) ≠ 0 := (hz (φ n)).2
  rw [log_re, norm_div, hζ1, div_one] at h3
  have h4 := mem_ball_zero_iff.1 (hz (φ n)).1
  exact (Real.log_neg (norm_pos_iff.2 h0) h4).ne h3

end IsGoluzinMap

/-- A continuous function without zeros on an interval has a continuous square root. -/
private lemma exists_continuousOn_sq_eq {y : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hyc : ContinuousOn y (Ioo a b)) (hy0 : ∀ t ∈ Ioo a b, y t ≠ 0) :
    ∃ x : ℝ → ℂ, ContinuousOn x (Ioo a b) ∧ (∀ t ∈ Ioo a b, x t ^ 2 = y t) ∧
      ∀ t ∈ Ioo a b, x t ≠ 0 := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  have : LocallyPathConnectedSpace (Ioo a b) := isOpen_Ioo.locallyPathConnectedSpace
  let f : C(Ioo a b, {z : ℂ // z ≠ 0}) :=
    ⟨fun t ↦ ⟨y t, hy0 t t.property⟩,
      (continuousOn_iff_continuous_domRestrict.1 hyc).subtype_mk _⟩
  obtain ⟨a₀⟩ : Nonempty (Ioo a b) := (nonempty_Ioo.2 hab).to_subtype
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (f a₀).val two_pos
  have he0 : e ≠ 0 := by
    rintro rfl
    exact (f a₀).property (by rw [← he, zero_pow two_ne_zero])
  obtain ⟨X, ⟨-, hX⟩, -⟩ := (isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
    ).existsUnique_continuousMap_lifts f a₀ ⟨e, he0⟩ (Subtype.ext he)
  set x : ℝ → ℂ := fun t ↦ if ht : t ∈ Ioo a b then (X ⟨t, ht⟩).val else 0
  have hxX : ∀ t : Ioo a b, x t = (X t).val := fun t ↦ dite_eq_left t.property
  refine ⟨x, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp X.continuous).congr fun t ↦ (hxX t).symm
  · rw [hxX ⟨t, ht⟩]
    exact congrArg Subtype.val (congrFun hX ⟨t, ht⟩)
  · rw [hxX ⟨t, ht⟩]
    exact (X ⟨t, ht⟩).property

/-- A continuous function on an interval `(0, δ)`, tending to `0` at `0`, which solves
`y'² = -4 r y` with `r > 0` and does not vanish, is negative. -/
private lemma nonpos_of_deriv_sq {y y' : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ t ∈ Ioo 0 δ, HasDerivAt y (y' t) t) (hy0 : ∀ t ∈ Ioo 0 δ, y t ≠ 0)
    (hlim : Tendsto y (𝓝[>] 0) (𝓝 0))
    (hode : ∀ t ∈ Ioo 0 δ, ∃ r : ℝ, 0 < r ∧ y' t ^ 2 = -4 * r * y t) :
    ∀ t ∈ Ioo 0 δ, (y t).re ≤ 0 ∧ (y t).im = 0 := by
  -- a continuous square root `x` of `-y`
  have hyc : ContinuousOn y (Ioo 0 δ) := fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt
  obtain ⟨x, hxc, hx2, hx0⟩ := exists_continuousOn_sq_eq hδ (y := fun t ↦ -y t) hyc.neg
    fun t ht ↦ neg_ne_zero.2 (hy0 t ht)
  have hxd : ∀ t ∈ Ioo 0 δ, HasDerivAt x (-y' t / (2 * x t)) t := by
    intro t ht
    have hxt : ContinuousAt x t := hxc.continuousAt (isOpen_Ioo.mem_nhds ht)
    have h1 : Tendsto (fun s ↦ x s + x t) (𝓝[≠] t) (𝓝 (2 * x t)) := by
      rw [two_mul]
      exact (hxt.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    have h2 : (2 : ℂ) * x t ≠ 0 := mul_ne_zero two_ne_zero (hx0 t ht)
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hasDerivAt_iff_tendsto_slope.1 (hy t ht).neg).div h1 h2).congr' ?_
    filter_upwards [h1.eventually_ne h2,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with s hs hsI
    simp only [Pi.div_apply, slope_def_module, Pi.neg_apply]
    rw [div_eq_iff hs, smul_mul_assoc, ← hx2 s hsI, ← hx2 t ht]
    congr 1
    ring
  have hxim : ∀ t ∈ Ioo 0 δ, HasDerivAt (fun s ↦ (x s).im) 0 t := by
    intro t ht
    obtain ⟨r, hr, h1⟩ := hode t ht
    have h2 : (-y' t / (2 * x t)) ^ 2 = r := by
      rw [div_pow, neg_sq, h1, mul_pow, hx2 t ht,
        div_eq_iff (mul_ne_zero (pow_ne_zero 2 two_ne_zero) (neg_ne_zero.2 (hy0 t ht)))]
      ring
    have h3 : (-y' t / (2 * x t)).im = 0 := by
      have h4 := re_eq_zero_of_sq (z := I * (-y' t / (2 * x t)))
        (by rw [mul_pow, I_sq, h2]; simpa using hr.le) (by rw [mul_pow, I_sq, h2]; simp)
      simpa using h4
    have h5 := imCLM.hasFDerivAt.comp_hasDerivAt t (hxd t ht)
    simp only [imCLM_apply, h3] at h5
    exact h5
  have hxlim : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := hlim.norm.sqrt
    rw [norm_zero, Real.sqrt_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [← norm_neg, ← hx2 t ht, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  intro t ht
  have him : (x t).im = 0 := by
    have h1 : Tendsto (fun s ↦ (x s).im) (𝓝[>] 0) (𝓝 0) := by
      exact (continuous_im.tendsto' 0 0 rfl).comp hxlim
    have h2 : (fun s ↦ (x s).im) =ᶠ[𝓝[>] 0] fun _ ↦ (x t).im := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 δ).isPreconnected
        (fun u hu ↦ (hxim u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hxim u hu).deriv) hs ht
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' h2.symm) h1
  have h3 : y t = -(x t ^ 2) := by rw [hx2 t ht, neg_neg]
  rw [h3, sq]
  simp only [neg_re, neg_im, mul_re, mul_im, him, mul_zero, zero_mul, add_zero, sub_zero,
    neg_zero, and_true]
  exact neg_nonpos.2 (mul_self_nonneg _)

/-- A critical trajectory is omitted at some time near its initial point. -/
private lemma exists_mem_omitted_of_trajectory {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {γ : ℝ → ℂ} (hγ : IsCriticalTrajectory E B γ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∈ omitted F := by
  set P := (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod
  have hP0 : P ≠ 0 := h.monic.ne_zero
  have heval : ∀ w, P.eval w = (B.map fun b ↦ w - b).prod :=
    fun w ↦ Polynomial.eval_multiset_prod_X_sub_C B w
  obtain ⟨p, hp, hlim⟩ := hγ.tendsto
  have hpO : p ∈ omitted F := by
    rcases hp with hp | hp
    · exact h.subset hp
    rintro ⟨z, hz, rfl⟩
    have h1 := h.ode z hz
    rw [(isRoot_prod_X_sub_C B (F z)).2 hp, zero_mul, Finset.prod_eq_zero_iff] at h1
    obtain ⟨a, ha, h2⟩ := h1
    exact h.subset ((sub_eq_zero.1 h2).symm ▸ ha) ⟨z, hz, rfl⟩
  obtain ⟨S, hS, hS0, hSo, hSd⟩ := exists_localCoordinate E hP0 p
  have hSne : ∀ᶠ w in 𝓝 p, w ≠ p → S w ≠ 0 := by
    rcases hS.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · rw [← analyticOrderAt_eq_top, hSo] at h1
      exact absurd h1 (ENat.natCast_ne_top _)
    · exact eventually_nhdsWithin_iff.1 h1
  have hU : ∀ᶠ w in 𝓝 p, AnalyticAt ℂ S w ∧
      deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w ∧ (w ≠ p → S w ≠ 0) ∧
      ((S w).re ≤ 0 → (S w).im = 0 → w ∈ omitted F) :=
    hS.eventually_analyticAt.and (hSd.and (hSne.and
      (h.eventually_mem_omitted hcont hpO hS hS0 hSo hSd)))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ AnalyticAt ℂ S (γ t) ∧
      deriv S (γ t) ^ 2 * ∏ a ∈ E, (γ t - a) = 4 * P.eval (γ t) * S (γ t) ∧
      (γ t ≠ p → S (γ t) ≠ 0) ∧
      ((S (γ t)).re ≤ 0 → (S (γ t)).im = 0 → γ t ∈ omitted F) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, hlim.eventually hU] with t ht h1
    exact ⟨ht, h1⟩
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  rw [mem_Ioi] at hδ
  have hne : ∀ t ∈ Ioo 0 δ, γ t ≠ p := by
    intro t ht h0
    obtain ⟨hA, hPt, -⟩ := hγ.exists_pos_eq (hsub ht).1
    rcases hp with hp | hp
    · exact hA (Finset.prod_eq_zero hp (sub_eq_zero.2 h0))
    · exact hPt (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨p, hp, sub_eq_zero.2 h0⟩))
  have hy := nonpos_of_deriv_sq (y := fun t ↦ S (γ t))
    (y' := fun t ↦ deriv S (γ t) * deriv γ t) hδ
    (fun t ht ↦ (hsub ht).2.1.differentiableAt.hasDerivAt.comp t
      (hγ.differentiableAt t (hsub ht).1).hasDerivAt)
    (fun t ht ↦ (hsub ht).2.2.2.1 (hne t ht))
    (hS0 ▸ hS.continuousAt.tendsto.comp hlim) (fun t ht ↦ by
      obtain ⟨hA, -, r, hr, he⟩ := hγ.exists_pos_eq (hsub ht).1
      refine ⟨r, hr, mul_right_cancel₀ hA ?_⟩
      have h1 := (hsub ht).2.2.1
      rw [heval] at h1
      linear_combination deriv γ t ^ 2 * h1 + 4 * S (γ t) * he)
  have ht : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  exact ⟨δ / 2, (hsub ht).1, (hsub ht).2.2.2.2 (hy _ ht).1 (hy _ ht).2⟩

/-- At a point `w₀` of order two the local coordinate is the square of a holomorphic function `s`,
with `s w₀ = 0` and `s'² ∏ (w - a) = P`. -/
private lemma exists_sqrt_localCoordinate {E : Finset ℂ} {P : ℂ[X]} {S : ℂ → ℂ} {w₀ : ℂ}
    (hS : AnalyticAt ℂ S w₀) (hSo : analyticOrderAt S w₀ = (2 : ℕ))
    (hSd : ∀ᶠ w in 𝓝 w₀, deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s w₀ ∧ s w₀ = 0 ∧ (∀ᶠ w in 𝓝 w₀, s w ^ 2 = S w) ∧
      ∀ᶠ w in 𝓝 w₀, deriv s w ^ 2 * ∏ a ∈ E, (w - a) = P.eval w := by
  obtain ⟨g, hg, hg0, hSg⟩ := hS.analyticOrderAt_eq_natCast.1 hSo
  obtain ⟨q, hqa, hq0, hqg⟩ := exists_analytic_sqrt hg hg0
  set s : ℂ → ℂ := fun w ↦ (w - w₀) * q w with hs
  have hsa : AnalyticAt ℂ s w₀ := (analyticAt_id.sub analyticAt_const).mul hqa
  have hsS : ∀ᶠ w in 𝓝 w₀, s w ^ 2 = S w := by
    filter_upwards [hSg, hqg] with w h1 h2
    rw [h1, smul_eq_mul, ← h2]
    simp only [hs, mul_pow]
  refine ⟨s, hsa, by simp [hs], hsS, ?_⟩
  have h1 : ∀ᶠ w in 𝓝[≠] w₀, deriv s w ^ 2 * ∏ a ∈ E, (w - a) = P.eval w := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hsS.eventually_nhds, hSd, hsa.eventually_analyticAt,
      hqa.continuousAt.eventually_ne hq0] with w h1 h2 h3 h4 h5
    have h6 : deriv S w = 2 * s w * deriv s w := by
      have h7 : (fun w ↦ s w ^ 2) =ᶠ[𝓝 w] S := h1
      rw [← h7.deriv_eq]
      simpa using (h3.differentiableAt.hasDerivAt.fun_pow 2).deriv
    have h8 : s w ≠ 0 := mul_ne_zero (sub_ne_zero.2 h5) h4
    rw [h6, ← h1.self_of_nhds] at h2
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 h8)) ?_
    linear_combination h2
  have h2 : ContinuousAt (fun w ↦ deriv s w ^ 2 * ∏ a ∈ E, (w - a)) w₀ :=
    (hsa.deriv.continuousAt.pow 2).mul
      (continuous_finsetProd _ fun a _ ↦ continuous_id.sub continuous_const).continuousAt
  exact (h2.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE P.continuous.continuousAt).1 h1

/-- The set of times where a critical trajectory is omitted is open. -/
private lemma eventually_trajectory_mem_omitted {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {γ : ℝ → ℂ} (hγ : IsCriticalTrajectory E B γ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hmem : γ t₀ ∈ omitted F) :
    ∀ᶠ t in 𝓝 t₀, γ t ∈ omitted F := by
  set P := (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod
  have hP0 : P ≠ 0 := h.monic.ne_zero
  have heval : ∀ w, P.eval w = (B.map fun b ↦ w - b).prod :=
    fun w ↦ Polynomial.eval_multiset_prod_X_sub_C B w
  set w₀ := γ t₀ with hw₀
  obtain ⟨hA, hPt, -⟩ := hγ.exists_pos_eq ht₀
  rw [← hw₀] at hA hPt
  obtain ⟨S, hS, hS0, hSo, hSd⟩ := exists_localCoordinate E hP0 w₀
  have hm : localOrder E P w₀ = 2 := by
    have h1 : w₀ ∉ E := fun h0 ↦ hA (Finset.prod_eq_zero h0 (sub_self _))
    have h2 : P.rootMultiplicity w₀ = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero fun h0 ↦ hPt ?_
      rwa [← heval]
    simp [localOrder, h1, h2]
  obtain ⟨s, hsa, hs0, hsS, hsode⟩ := exists_sqrt_localCoordinate hS (hm ▸ hSo) hSd
  have hγt : Tendsto γ (𝓝 t₀) (𝓝 w₀) := (hγ.differentiableAt t₀ ht₀).continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (0 : ℝ) 1 ∧ AnalyticAt ℂ s (γ t) ∧
      deriv s (γ t) ^ 2 * ∏ a ∈ E, (γ t - a) = P.eval (γ t) ∧ s (γ t) ^ 2 = S (γ t) ∧
      ((S (γ t)).re ≤ 0 → (S (γ t)).im = 0 → γ t ∈ omitted F) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hγt.eventually (hsa.eventually_analyticAt.and
      (hsode.and (hsS.and (h.eventually_mem_omitted hcont hmem hS hS0 hSo hSd))))]
      with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hre : ∀ t ∈ ball t₀ ε, HasDerivAt (fun t ↦ (s (γ t)).re) 0 t := by
    intro t ht
    obtain ⟨h1, h2, h3, -, -⟩ := hball t ht
    have h4 : HasDerivAt (fun t ↦ s (γ t)) (deriv s (γ t) * deriv γ t) t :=
      h2.differentiableAt.hasDerivAt.comp t (hγ.differentiableAt t h1).hasDerivAt
    obtain ⟨hA', -, r, hr, h5⟩ := hγ.exists_pos_eq h1
    have h6 : (deriv s (γ t) * deriv γ t) ^ 2 = -r := by
      refine mul_right_cancel₀ hA' ?_
      rw [heval] at h3
      linear_combination deriv γ t ^ 2 * h3 + h5
    have h7 : (deriv s (γ t) * deriv γ t).re = 0 :=
      re_eq_zero_of_sq (by rw [h6]; simpa using hr.le) (by rw [h6]; simp)
    have h8 := reCLM.hasFDerivAt.comp_hasDerivAt t h4
    simp only [reCLM_apply, h7] at h8
    exact h8
  filter_upwards [ball_mem_nhds t₀ hε] with t ht
  have h1 : (s (γ t)).re = (s (γ t₀)).re :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ ε).isPreconnected
      (fun u hu ↦ (hre u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hre u hu).deriv) ht (mem_ball_self hε)
  have h2 : (s (γ t)).re = 0 := by
    rw [h1, ← hw₀, hs0, zero_re]
  obtain ⟨-, -, -, h3, h4⟩ := hball t ht
  refine h4 ?_ ?_
  · rw [← h3, sq, mul_re, h2, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_self_nonneg _)
  · rw [← h3, sq, mul_im, h2, zero_mul, mul_zero, add_zero]

/-- A critical trajectory stays in the omitted set. -/
theorem IsGoluzinMap.trajectory_subset {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {γ : ℝ → ℂ} (hγ : IsCriticalTrajectory E B γ) :
    γ '' Ioo 0 1 ⊆ omitted F := by
  have hO : IsClosed (omitted F) := h.toIsExteriorMap.isContinuum_omitted.isCompact.isClosed
  have hγc : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt γ t := fun t ht ↦
    (hγ.differentiableAt t ht).continuousAt
  have hopen := fun t₀ (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hmem : γ t₀ ∈ omitted F) ↦
    eventually_trajectory_mem_omitted h hcont hγ ht₀ hmem
  obtain ⟨t₁, ht₁, hmem₁⟩ := exists_mem_omitted_of_trajectory h hcont hγ
  -- connectedness
  rintro _ ⟨t, ht, rfl⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t | ∀ᶠ u in 𝓝 t, γ u ∈ omitted F} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨t₁, ht₁, hopen t₁ ht₁ hmem₁⟩ fun u ⟨hu, huI⟩ ↦ hopen u huI ?_
    refine hO.closure_subset ((hγc u huI).continuousWithinAt.mem_closure hu fun v hv ↦ ?_)
    exact hv.self_of_nhds
  exact (hsub ht).self_of_nhds

/-- A holomorphic continuation of `F` across an arc satisfies Goluzin's equation on the arc. -/
private lemma goluzin_ode_on_arc {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c) {α β : ℝ}
    {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G (crossingDomain α β))
    (hGF : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain α β, G z = F z) {θ : ℝ}
    (hθ : θ ∈ Ioo α β) :
    ∏ a ∈ E, (G (cis θ) - a) =
      (B.map fun b ↦ G (cis θ) - b).prod * (cis θ * deriv G (cis θ)) ^ 2 := by
  have hDo := isOpen_crossingDomain α β
  have hD : cis θ ∈ crossingDomain α β := cis_mem_crossingDomain hθ
  have hGc : ContinuousAt G (cis θ) := (hGd.differentiableAt (hDo.mem_nhds hD)).continuousAt
  have hGc' : ContinuousAt (deriv G) (cis θ) :=
    (hGd.analyticAt (hDo.mem_nhds hD)).deriv.continuousAt
  have h1 : ContinuousAt (fun z ↦ ∏ a ∈ E, (G z - a)) (cis θ) :=
    tendsto_finsetProd _ fun a _ ↦ hGc.sub continuousAt_const
  have h2 : ContinuousAt (fun z ↦ (B.map fun b ↦ G z - b).prod * (z * deriv G z) ^ 2)
      (cis θ) :=
    (tendsto_multiset_prod _ fun b _ ↦ hGc.sub continuousAt_const).mul
      ((continuousAt_id.mul hGc').pow 2)
  have hcl : cis θ ∈ closure (ball (0 : ℂ) 1 ∩ crossingDomain α β) := by
    rw [inter_comm]
    refine hDo.inter_closure ⟨hD, ?_⟩
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  have : (𝓝[ball (0 : ℂ) 1 ∩ crossingDomain α β] (cis θ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[ball (0 : ℂ) 1 ∩ crossingDomain α β] (cis θ))
    (h1.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzU : ball (0 : ℂ) 1 ∩ crossingDomain α β ∈ 𝓝 z :=
    (isOpen_ball.inter hDo).mem_nhds hz
  have hGz : G =ᶠ[𝓝 z] F := by
    filter_upwards [hzU] with w hw
    exact hGF w ⟨ball_subset_closedBall hw.1, hw.2⟩
  have h3 := h.ode z ⟨hz.1, hz.2.1⟩
  rw [Polynomial.eval_multiset_prod_X_sub_C] at h3
  rw [hGz.self_of_nhds, hGz.deriv_eq]
  exact h3

/-- The image under `F` of an arc of the partition, parametrised by `[0, 1]`, is a critical
trajectory. -/
private lemma isCriticalTrajectory_arc {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {n : ℕ} {Q : NestedPartition n}
    (hG : IsGluedMap Q F c)
    (hnode : ∀ ζ : ℂ, ‖ζ‖ = 1 → ((∃ k, ζ = Q.node k) ↔
      F ζ ∈ E ∨ (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod.IsRoot (F ζ)))
    (k : Fin (2 * n)) :
    IsCriticalTrajectory E B
      (fun t ↦ F (cis (Q.cut k.castSucc + t * (Q.cut k.succ - Q.cut k.castSucc)))) := by
  set α := Q.cut k.castSucc with hα
  set β := Q.cut k.succ with hβ
  have hαβ : α < β := Q.strictMono_cut Fin.castSucc_lt_succ
  set L := β - α
  have hL0 : 0 < L := sub_pos.2 hαβ
  set γ : ℝ → ℂ := fun t ↦ F (cis (α + t * L)) with hγdef
  have hφc : Continuous fun θ ↦ F (cis θ) :=
    hcont.comp_continuous continuous_cis fun θ ↦
      ⟨mem_closedBall_zero_iff.2 (norm_cis θ).le, cis_ne_zero θ⟩
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, α + t * L ∈ Q.arc k := by
    intro t ht
    refine ⟨lt_add_of_pos_right _ (mul_pos ht.1 hL0), ?_⟩
    have := mul_lt_of_lt_one_left hL0 ht.2
    rw [← hβ]
    linarith
  have hγc : Continuous γ := hφc.comp (by fun_prop)
  obtain ⟨G, hGd, hGF, -⟩ := hG.exists_continuation k
  have hDo := isOpen_crossingDomain α β
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have h1 := (hG.exists_analytic k).1 _ (hmem t ht)
    have h2 : DifferentiableAt ℝ (fun t ↦ α + t * L) t := by fun_prop
    exact DifferentiableAt.comp (g := fun θ ↦ F (cis θ)) (f := fun t ↦ α + t * L) t
      h1.differentiableAt h2
  · have hθ := hmem t ht
    set θ := α + t * L
    refine ⟨L ^ 2, pow_pos hL0 2, ?_⟩
    have hD : cis θ ∈ crossingDomain α β := cis_mem_crossingDomain hθ
    have hGat : ∀ u, cis u ∈ crossingDomain α β → G (cis u) = F (cis u) := fun u hu ↦
      hGF _ ⟨mem_closedBall_zero_iff.2 (norm_cis u).le, hu⟩
    have hcis : HasDerivAt cis (cis θ * I) θ := by
      have := (((hasDerivAt_id (θ : ℂ)).mul_const I).cexp).comp_ofReal
      simp only [id_eq, one_mul] at this
      exact this
    have he : (fun u ↦ F (cis u)) =ᶠ[𝓝 θ] fun u ↦ G (cis u) := by
      filter_upwards [continuous_cis.continuousAt.eventually_mem (hDo.mem_nhds hD)] with u hu
      exact (hGat u hu).symm
    have hφd : HasDerivAt (fun u ↦ F (cis u)) (deriv G (cis θ) * (cis θ * I)) θ :=
      ((hGd.differentiableAt (hDo.mem_nhds hD)).hasDerivAt.comp θ hcis).congr_of_eventuallyEq he
    have hγd : HasDerivAt γ (L • (deriv G (cis θ) * (cis θ * I))) t := by
      have h1 : HasDerivAt (fun t ↦ α + t * L) L t := by
        simpa using ((hasDerivAt_id t).mul_const L).const_add α
      exact hφd.scomp t h1
    have hnotnode : ∀ j, Q.node j ≠ cis θ := fun j ↦ Q.node_ne_cis j hθ
    have hnot : ¬ (F (cis θ) ∈ E ∨ F (cis θ) ∈ B) := fun h0 ↦ by
      rw [← isRoot_prod_X_sub_C] at h0
      obtain ⟨j, hj⟩ := (hnode _ (norm_cis θ)).2 h0
      exact hnotnode j hj.symm
    have hA : ∏ a ∈ E, (F (cis θ) - a) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a ha ↦
        sub_ne_zero.2 fun h0 ↦ hnot (Or.inl (h0 ▸ ha))
    have h2 := goluzin_ode_on_arc h hGd hGF hθ
    rw [hGat θ hD] at h2
    have hγt : γ t = F (cis θ) := rfl
    rw [hγd.deriv, hγt, goluzinQ, div_mul_eq_mul_div, div_eq_iff hA, h2, real_smul, ofReal_pow]
    linear_combination (-(B.map fun b ↦ F (cis θ) - b).prod * (L : ℂ) ^ 2 *
      (cis θ * deriv G (cis θ)) ^ 2) * I_sq
  · refine ⟨F (cis α), ?_, ?_⟩
    · rw [← isRoot_prod_X_sub_C]
      obtain ⟨j, hj⟩ := Q.exists_node_eq_cut k.castSucc
      rw [← hα] at hj
      exact (hnode _ (norm_cis α)).1 ⟨j, hj.symm⟩
    · have h1 : γ 0 = F (cis α) := by simp [hγdef]
      exact h1 ▸ (hγc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The critical trajectories** (Theorem 1.2): the omitted set is the union of the closures of
the critical trajectories. -/
theorem IsGoluzinMap.omitted_eq_iUnion {E : Finset ℂ} {B : Multiset ℂ} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E (B.map fun b ↦ Polynomial.X - Polynomial.C b).prod F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) :
    omitted F = ⋃ γ ∈ {γ | IsCriticalTrajectory E B γ}, closure (γ '' Ioo 0 1) := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun γ hγ ↦
    closure_minimal (h.trajectory_subset hcont hγ) 
      h.toIsExteriorMap.isContinuum_omitted.isCompact.isClosed)
  obtain ⟨n, Q, hQ, hnode, -⟩ := h.exists_partition hcont
  have hφc : Continuous fun θ ↦ F (cis θ) :=
    hcont.comp_continuous continuous_cis fun θ ↦
      ⟨mem_closedBall_zero_iff.2 (norm_cis θ).le, cis_ne_zero θ⟩
  have harc : ∀ k : Fin (2 * n), ∃ γ, IsCriticalTrajectory E B γ ∧
      (fun θ ↦ F (cis θ)) '' Icc (Q.cut k.castSucc) (Q.cut k.succ) ⊆ closure (γ '' Ioo 0 1) := by
    intro k
    set α := Q.cut k.castSucc
    set β := Q.cut k.succ
    have hαβ : α < β := Q.strictMono_cut Fin.castSucc_lt_succ
    set L := β - α
    have hL0 : 0 < L := sub_pos.2 hαβ
    set γ : ℝ → ℂ := fun t ↦ F (cis (α + t * L)) with hγdef
    have hγc : Continuous γ := hφc.comp (by fun_prop)
    have harc := isCriticalTrajectory_arc h hcont hQ.isGluedMap hnode k
    refine ⟨γ, harc, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    have h1 : (θ - α) / L ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      refine ⟨div_nonneg (sub_nonneg.2 hθ.1) hL0.le, (div_le_one hL0).2 ?_⟩
      exact sub_le_sub_right hθ.2 _
    have h2 := image_closure_subset_closure_image hγc (mem_image_of_mem γ h1)
    have h3 : γ ((θ - α) / L) = F (cis θ) := by
      simp only [hγdef]
      rw [div_mul_cancel₀ _ hL0.ne', add_sub_cancel]
    rwa [h3] at h2
  rw [← h.image_sphere hcont]
  rintro _ ⟨ζ, hζ, rfl⟩
  have h1 : ∃ k : Fin (2 * n), ζ ∈ cis '' Icc (Q.cut k.castSucc) (Q.cut k.succ) := by
    rcases Q.exists_eq_node_or_mem_arc (mem_sphere_zero_iff_norm.1 hζ) with
      ⟨k, rfl⟩ | ⟨k, θ, hθ, rfl⟩
    · exact ⟨k, _, left_mem_Icc.2 (Q.strictMono_cut Fin.castSucc_lt_succ).le, rfl⟩
    · exact ⟨k, θ, Ioo_subset_Icc_self hθ, rfl⟩
  obtain ⟨k, θ, hθ, rfl⟩ := h1
  obtain ⟨γ, hγ, hsub⟩ := harc k
  exact mem_biUnion hγ (hsub ⟨θ, hθ, rfl⟩)

end PolyaTchebotarev
