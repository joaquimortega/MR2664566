/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.BoundaryExtension
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Complex.Conformal.Removability.Basic
public import TauCeti.Analysis.Convex.SimplyConnected

/-!
# The local model of the boundary

Let `F` be a solution of Goluzin's differential equation (Theorem 1.2 of J. Ortega-Cerdà and
B. Pridhnani, *The Pólya–Tchebotaröv problem*), continuous up to the circle. Near each point `w₀`
there is a holomorphic function `S` with a zero of order
`localOrder E P w₀ = mult_{w₀} P + 2 - 1_{w₀ ∈ E}` such that `S (F z) = (log (z / ζ₀))²` near each
point `ζ₀` of the circle with `F ζ₀ = w₀`. Consequently:

* `localOrder E P w` is the number of points of the circle with value `w`;
* a point of the circle with value outside `E` and the zeros of `P` has one partner, and the
  identification near the two points reverses the orientation and preserves the length;
* if `F` is even near a point of the circle, then only one point of the circle has this value.

The function `S` is `(w - w₀) ^ m V²`, where `V` solves `(m / 2) V + (w - w₀) V' = v` and `v` is a
square root of the holomorphic factor of `P / ∏ (X - a)`. The solution is written as the integral
`∫₀¹ 2 t^(m-1) v (w₀ + t² (w - w₀)) dt`.

See `blueprint/M13_LocalModel.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The order of the zero of `S` at `w`: two plus the order of `P / ∏ (X - a)`. It is the number of
arcs that end at `w`. -/
def localOrder (E : Finset ℂ) (P : ℂ[X]) (w : ℂ) : ℕ :=
  P.rootMultiplicity w + 2 - if w ∈ E then 1 else 0

/-- A point of the unit circle is `cis` of its argument. -/
lemma cis_arg_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : cis ζ.arg = ζ := by
  have := norm_mul_exp_arg_mul_I ζ
  rwa [hζ, Complex.ofReal_one, one_mul] at this

/-- A function analytic at `w₀` that does not vanish there has an analytic square root. -/
lemma exists_analytic_sqrt {u : ℂ → ℂ} {w₀ : ℂ} (hu : AnalyticAt ℂ u w₀) (h0 : u w₀ ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v w₀ ∧ v w₀ ≠ 0 ∧ ∀ᶠ w in 𝓝 w₀, v w ^ 2 = u w := by
  obtain ⟨v, hv, hvu⟩ := (TauCeti.exists_eventuallyEq_pow_iff_dvd hu two_ne_zero).2
    (by rw [hu.analyticOrderAt_eq_zero.2 h0]; exact dvd_zero _)
  refine ⟨v, hv, fun h ↦ h0 ?_, hvu.mono fun w hw ↦ hw.symm⟩
  rw [hvu.self_of_nhds, h, zero_pow two_ne_zero]

/-! ### The solution of `(m / 2) V + (w - w₀) V' = v` -/

/-- The path `t ↦ w₀ + t² (w - w₀)` stays in the disc around `w₀` that contains `w`. -/
private lemma add_sq_mul_sub_mem_closedBall {w₀ w : ℂ} {ρ t : ℝ} (hw : w ∈ closedBall w₀ ρ)
    (ht : t ∈ Icc (0 : ℝ) 1) : w₀ + (t : ℂ) ^ 2 * (w - w₀) ∈ closedBall w₀ ρ := by
  rw [mem_closedBall, dist_eq_norm] at hw ⊢
  have h1 : ‖(t : ℂ) ^ 2‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_of_nonneg ht.1]
    exact pow_le_one₀ ht.1 ht.2
  rw [add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hw

private lemma continuousOn_weighted_integrand {f : ℂ → ℂ} {w₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (ball w₀ r)) (hw : w ∈ closedBall w₀ (r / 2)) (k : ℕ) :
    ContinuousOn (fun t : ℝ ↦ 2 * (t : ℂ) ^ k * f (w₀ + (t : ℂ) ^ 2 * (w - w₀))) (Icc 0 1) := by
  refine (Continuous.continuousOn (by fun_prop)).mul ?_
  exact hf.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
    closedBall_subset_ball (half_lt_self hr) (add_sq_mul_sub_mem_closedBall hw ht)

/-- Differentiation under the integral sign. -/
private lemma hasDerivAt_weighted_integral {v : ℂ → ℂ} {w₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hvr : AnalyticOnNhd ℂ v (ball w₀ r)) {m : ℕ} (hm : 1 ≤ m) (hw : w ∈ ball w₀ (r / 2)) :
    HasDerivAt
      (fun x ↦ ∫ t in (0 : ℝ)..1, 2 * (t : ℂ) ^ (m - 1) * v (w₀ + (t : ℂ) ^ 2 * (x - w₀)))
      (∫ t in (0 : ℝ)..1, 2 * (t : ℂ) ^ (m + 1) * deriv v (w₀ + (t : ℂ) ^ 2 * (w - w₀))) w := by
  set γ : ℂ → ℝ → ℂ := fun w t ↦ w₀ + (t : ℂ) ^ 2 * (w - w₀) with hγ
  have hsub : closedBall w₀ (r / 2) ⊆ ball w₀ r := closedBall_subset_ball (half_lt_self hr)
  have hvc : ContinuousOn v (ball w₀ r) := hvr.continuousOn
  have hdvc : ContinuousOn (deriv v) (ball w₀ r) := hvr.deriv.continuousOn
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have huIoc : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ (r / 2)).exists_bound_of_continuousOn
    (hdvc.mono hsub)
  have hint : ∀ x ∈ closedBall w₀ (r / 2), IntervalIntegrable
      (fun t : ℝ ↦ 2 * (t : ℂ) ^ (m - 1) * v (γ x t)) volume 0 1 := fun x hx ↦
    (huIcc ▸ continuousOn_weighted_integrand hr hvc hx (m - 1)).intervalIntegrable
  have hwc := ball_subset_closedBall hw
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t ↦ 2 * (t : ℂ) ^ (m - 1) * v (γ x t))
    (F' := fun x t ↦ 2 * (t : ℂ) ^ (m + 1) * deriv v (γ x t)) (bound := fun _ ↦ 2 * M)
    (isOpen_ball.mem_nhds hw) ?_ (hint w hwc) ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    exact (hint x (ball_subset_closedBall hx)).def'.aestronglyMeasurable
  · exact (huIcc ▸ continuousOn_weighted_integrand hr hdvc hwc
      (m + 1)).intervalIntegrable.def'.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx ↦ ?_
    have ht' := huIoc ht
    have h1 := hM _ (add_sq_mul_sub_mem_closedBall (ball_subset_closedBall hx) ht')
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg ht'.1]
    have h2 : t ^ (m + 1) ≤ 1 := pow_le_one₀ ht'.1 ht'.2
    rw [Complex.norm_ofNat]
    exact mul_le_mul (mul_le_of_le_one_right zero_le_two h2) h1 (norm_nonneg _) zero_le_two
  · refine Eventually.of_forall fun t ht x hx ↦ ?_
    have hd : DifferentiableAt ℂ v (γ x t) := (hvr _ (hsub
      (add_sq_mul_sub_mem_closedBall (ball_subset_closedBall hx) (huIoc ht)))).differentiableAt
    have hg : HasDerivAt (fun x ↦ γ x t) ((t : ℂ) ^ 2) x := by
      simpa [hγ] using (((hasDerivAt_id x).sub_const w₀).const_mul ((t : ℂ) ^ 2)).const_add w₀
    refine ((hd.hasDerivAt.comp x hg).const_mul (2 * (t : ℂ) ^ (m - 1))).congr_deriv ?_
    have : (t : ℂ) ^ (m + 1) = (t : ℂ) ^ (m - 1) * (t : ℂ) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [this]
    ring

/-- The integral solves the differential equation. -/
private lemma weighted_integral_ode {v : ℂ → ℂ} {w₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hvr : AnalyticOnNhd ℂ v (ball w₀ r)) {m : ℕ} (hm : 1 ≤ m) (hw : w ∈ closedBall w₀ (r / 2)) :
    (m : ℂ) / 2 *
        (∫ t in (0 : ℝ)..1, 2 * (t : ℂ) ^ (m - 1) * v (w₀ + (t : ℂ) ^ 2 * (w - w₀))) +
      (w - w₀) *
        (∫ t in (0 : ℝ)..1, 2 * (t : ℂ) ^ (m + 1) * deriv v (w₀ + (t : ℂ) ^ 2 * (w - w₀))) =
      v w := by
  set γ : ℂ → ℝ → ℂ := fun w t ↦ w₀ + (t : ℂ) ^ 2 * (w - w₀) with hγ
  have hsub : closedBall w₀ (r / 2) ⊆ ball w₀ r := closedBall_subset_ball (half_lt_self hr)
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ 2 * (t : ℂ) ^ (m - 1) * v (γ w t)) volume 0 1 :=
    (huIcc ▸ continuousOn_weighted_integrand hr hvr.continuousOn hw (m - 1)).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (t : ℂ) ^ (m + 1) * deriv v (γ w t)) volume 0 1 :=
    (huIcc ▸ continuousOn_weighted_integrand hr hvr.deriv.continuousOn hw
      (m + 1)).intervalIntegrable
  have hftc : (∫ t in (0 : ℝ)..1, ((m : ℂ) / 2 * (2 * (t : ℂ) ^ (m - 1) * v (γ w t)) +
      (w - w₀) * (2 * (t : ℂ) ^ (m + 1) * deriv v (γ w t)))) =
      ((1 : ℝ) : ℂ) ^ m * v (γ w 1) - ((0 : ℝ) : ℂ) ^ m * v (γ w 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t : ℂ) ^ m * v (γ w t)) (fun t ht ↦ ?_)
      ((hi1.const_mul _).add (hi2.const_mul _))
    rw [huIcc] at ht
    have hd : DifferentiableAt ℂ v (γ w t) :=
      (hvr _ (hsub (add_sq_mul_sub_mem_closedBall hw ht))).differentiableAt
    have hg : HasDerivAt (fun z : ℂ ↦ z ^ m * v (w₀ + z ^ 2 * (w - w₀)))
        ((m : ℂ) * (t : ℂ) ^ (m - 1) * v (γ w t) +
          (t : ℂ) ^ m * (deriv v (γ w t) * (2 * (t : ℂ) * (w - w₀)))) (t : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ w₀ + z ^ 2 * (w - w₀)) (2 * (t : ℂ) * (w - w₀))
          (t : ℂ) := by
        simpa using ((hasDerivAt_pow 2 (t : ℂ)).mul_const (w - w₀)).const_add w₀
      exact (hasDerivAt_pow m (t : ℂ)).mul (hd.hasDerivAt.comp (t : ℂ) h1)
    refine hg.comp_ofReal.congr_deriv ?_
    have : (t : ℂ) ^ (m + 1) = (t : ℂ) ^ m * t := pow_succ _ _
    rw [this]
    ring
  rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  refine hftc.trans ?_
  have h1 : γ w 1 = w := by simp [hγ]
  rw [h1, Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_zero, zero_pow (by omega),
    zero_mul, sub_zero]

/-- The solution `V` of `(m / 2) V + (w - w₀) V' = v`, for `m ≥ 1`, as an integral. -/
private lemma exists_weighted_primitive {v : ℂ → ℂ} {w₀ : ℂ} (hv : AnalyticAt ℂ v w₀) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V w₀ ∧ V w₀ = 2 / (m : ℂ) * v w₀ ∧
      ∀ᶠ w in 𝓝 w₀, (m : ℂ) / 2 * V w + (w - w₀) * deriv V w = v w := by
  obtain ⟨r, hr, hvr⟩ := hv.exists_ball_analyticOnNhd
  have hr2 : 0 < r / 2 := half_pos hr
  set V : ℂ → ℂ := fun w ↦
    ∫ t in (0 : ℝ)..1, 2 * (t : ℂ) ^ (m - 1) * v (w₀ + (t : ℂ) ^ 2 * (w - w₀)) with hV
  have hderV := fun w (hw : w ∈ ball w₀ (r / 2)) ↦ hasDerivAt_weighted_integral hr hvr hm hw
  refine ⟨V, ?_, ?_, ?_⟩
  · have : DifferentiableOn ℂ V (ball w₀ (r / 2)) := fun w hw ↦
      (hderV w hw).differentiableAt.differentiableWithinAt
    exact this.analyticAt (ball_mem_nhds _ hr2)
  · simp only [hV, sub_self, mul_zero, add_zero]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ (m - 1)) = 1 / m := by
      simp_rw [← Complex.ofReal_pow]
      rw [intervalIntegral.integral_ofReal, integral_pow]
      have h1 : m - 1 + 1 = m := by omega
      have h2 : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast h1
      rw [h1, h2, one_pow, zero_pow (by omega), sub_zero]
      push_cast
      rfl
    rw [this]
    ring
  · filter_upwards [ball_mem_nhds w₀ hr2] with w hw
    rw [(hderV w hw).deriv]
    exact weighted_integral_ode hr hvr hm (ball_subset_closedBall hw)

/-! ### The local coordinate -/

/-- The square root `v` of the holomorphic factor of `P / ∏ (X - a)`. -/
private lemma exists_sqrt_eval_div_prod (E : Finset ℂ) {P : ℂ[X]} (hP : P ≠ 0) (w₀ : ℂ) :
    1 ≤ localOrder E P w₀ ∧ ∃ v : ℂ → ℂ, AnalyticAt ℂ v w₀ ∧ v w₀ ≠ 0 ∧
      ∀ᶠ w in 𝓝 w₀, v w ^ 2 * (∏ a ∈ E, (w - a)) * (w - w₀) ^ (localOrder E P w₀ - 1) =
        P.eval w * (w - w₀) := by
  set k := P.rootMultiplicity w₀ with hk
  set e : ℕ := if w₀ ∈ E then 1 else 0 with he
  set m := localOrder E P w₀
  have he1 : e ≤ 1 := by
    rw [he]
    split <;> omega
  have hme : m + e = k + 2 := by
    have : m = k + 2 - e := rfl
    omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨P₁, hP₁, hdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP w₀
  rw [← hk] at hP₁
  have hP₁0 : P₁.eval w₀ ≠ 0 := fun h ↦ hdvd (Polynomial.dvd_iff_isRoot.2 h)
  have hPeval : ∀ w, P.eval w = (w - w₀) ^ k * P₁.eval w := fun w ↦ by
    conv_lhs => rw [hP₁]
    simp
  set A₁ : ℂ → ℂ := fun w ↦ ∏ a ∈ E.erase w₀, (w - a) with hA₁
  have hA : ∀ w, ∏ a ∈ E, (w - a) = (w - w₀) ^ e * A₁ w := by
    intro w
    by_cases hw : w₀ ∈ E
    · rw [he, ite_eq_left hw, pow_one]
      exact (Finset.mul_prod_erase E (fun a ↦ w - a) hw).symm
    · rw [he, ite_eq_right hw, pow_zero, one_mul]
      simp only [hA₁, Finset.erase_eq_of_notMem hw]
  have hA₁0 : A₁ w₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha ↦
    sub_ne_zero.2 (Finset.ne_of_mem_erase ha).symm
  have hA₁an : AnalyticAt ℂ A₁ w₀ :=
    Finset.analyticAt_fun_prod _ fun a _ ↦ analyticAt_id.sub analyticAt_const
  have hP₁an : AnalyticAt ℂ (fun w ↦ P₁.eval w) w₀ := by
    exact P₁.differentiable.analyticAt _
  obtain ⟨v, hvan, hv0, hvsq⟩ := exists_analytic_sqrt (u := fun w ↦ P₁.eval w / A₁ w)
    (hP₁an.div hA₁an hA₁0) (div_ne_zero hP₁0 hA₁0)
  refine ⟨hm1, v, hvan, hv0, ?_⟩
  filter_upwards [hvsq, hA₁an.continuousAt.eventually_ne hA₁0] with w h2 h4
  have h6 : v w ^ 2 * A₁ w = P₁.eval w := by rw [h2, div_mul_cancel₀ _ h4]
  have h7 : (w - w₀) ^ e * (w - w₀) ^ (m - 1) = (w - w₀) ^ k * (w - w₀) := by
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  rw [hA, hPeval]
  linear_combination ((w - w₀) ^ e * (w - w₀) ^ (m - 1)) * h6 + P₁.eval w * h7

/-- The function `S`: it is analytic at `w₀`, has a zero of order `localOrder E P w₀` there and
solves `S'² ∏ (w - a) = 4 P S`. -/
theorem exists_localCoordinate (E : Finset ℂ) {P : ℂ[X]} (hP : P ≠ 0) (w₀ : ℂ) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S w₀ ∧ S w₀ = 0 ∧ analyticOrderAt S w₀ = localOrder E P w₀ ∧
      ∀ᶠ w in 𝓝 w₀, deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w := by
  obtain ⟨hm1, v, hvan, hv0, hvsq⟩ := exists_sqrt_eval_div_prod E hP w₀
  set m := localOrder E P w₀
  obtain ⟨V, hVan, hV0, hVd⟩ := exists_weighted_primitive hvan hm1
  have hV00 : V w₀ ≠ 0 := by
    rw [hV0]
    exact mul_ne_zero (div_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))) hv0
  have hSan : AnalyticAt ℂ (fun w ↦ (w - w₀) ^ m * V w ^ 2) w₀ :=
    ((analyticAt_id.sub analyticAt_const).pow m).mul (hVan.pow 2)
  refine ⟨fun w ↦ (w - w₀) ^ m * V w ^ 2, hSan, ?_, ?_, ?_⟩
  · simp [zero_pow (by omega : m ≠ 0)]
  · exact hSan.analyticOrderAt_eq_natCast.2
      ⟨fun w ↦ V w ^ 2, hVan.pow 2, pow_ne_zero 2 hV00, Eventually.of_forall fun w ↦ rfl⟩
  · filter_upwards [hVd, hvsq, hVan.eventually_analyticAt] with w h1 h2 h3
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hd : deriv (fun w ↦ (w - w₀) ^ m * V w ^ 2) w = 2 * (w - w₀) ^ n * V w * v w := by
      have h5 : HasDerivAt (fun w ↦ (w - w₀) ^ m * V w ^ 2)
          ((m : ℂ) * (w - w₀) ^ (m - 1) * 1 * V w ^ 2 +
            (w - w₀) ^ m * ((2 : ℕ) * V w ^ (2 - 1) * deriv V w)) w :=
        (((hasDerivAt_id w).sub_const w₀).pow m).mul (h3.differentiableAt.hasDerivAt.pow 2)
      rw [h5.deriv, ← h1, hn]
      simp only [Nat.add_sub_cancel, Nat.cast_ofNat]
      ring
    rw [hn, Nat.add_sub_cancel] at h2
    rw [hd, hn, pow_succ]
    linear_combination (4 * V w ^ 2 * (w - w₀) ^ n) * h2

/-- Exactly one arc ends at `w` if and only if `w` is a point of `E` which is not a root of `P`. -/
lemma localOrder_eq_one_iff {E : Finset ℂ} {P : ℂ[X]} (hP : P ≠ 0) {w : ℂ} :
    localOrder E P w = 1 ↔ w ∈ E ∧ ¬ P.IsRoot w := by
  rw [localOrder, ← Polynomial.rootMultiplicity_pos hP]
  split <;> rename_i h <;> simp only [h, true_and, false_and, iff_false] <;> omega

/-- Near a zero of finite order, neither `S` nor `S'` vanish outside the point. -/
private lemma eventually_ne_zero_of_ode {E : Finset ℂ} {P : ℂ[X]} (hP : P ≠ 0) {S : ℂ → ℂ}
    {w₀ : ℂ} {m : ℕ} (hS : AnalyticAt ℂ S w₀) (hSo : analyticOrderAt S w₀ = m)
    (hSd : ∀ᶠ w in 𝓝 w₀, deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w) :
    ∀ᶠ w in 𝓝[≠] w₀, S w ≠ 0 ∧ deriv S w ≠ 0 := by
  have h1 : ∀ᶠ w in 𝓝[≠] w₀, S w ≠ 0 := by
    refine hS.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h ↦ ?_
    rw [analyticOrderAt_eq_top.2 h] at hSo
    exact ENat.top_ne_natCast _ hSo
  have h2 : ∀ᶠ w in 𝓝[≠] w₀, ¬ P.IsRoot w := by
    have : ((P.roots.toFinset : Set ℂ) \ {w₀})ᶜ ∈ 𝓝 w₀ :=
      (P.roots.toFinset.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h ↦ h.2 rfl
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hne hroot
    exact hw ⟨by simpa [hP] using hroot, hne⟩
  filter_upwards [h1, h2, nhdsWithin_le_nhds hSd] with w hw hr hd
  refine ⟨hw, fun h0 ↦ ?_⟩
  rw [h0, zero_pow two_ne_zero, zero_mul] at hd
  exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hr) hw hd.symm

/-! ### Points of the disc near a point of the circle -/

/-- A point of the closed unit disc near a point of the circle is in the closure of the part of
the disc near this point. -/
private lemma closedBall_inter_subset_closure (ζ : ℂ) (r : ℝ) :
    closedBall (0 : ℂ) 1 ∩ ball ζ r ⊆ closure (ball (0 : ℂ) 1 ∩ ball ζ r) := by
  intro z hz
  have h1 : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact hz.1
  rw [inter_comm (ball (0 : ℂ) 1)]
  exact isOpen_ball.inter_closure ⟨hz.2, h1⟩

/-- A point near a point `ζ` of the circle, divided by `ζ`, is in the domain of the logarithm. -/
private lemma div_mem_slitPlane {ζ z : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : r ≤ 1)
    (hz : z ∈ ball ζ r) : z / ζ ∈ slitPlane := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  have h1 : ‖z / ζ - 1‖ < 1 := by
    rw [div_sub_one hζ0, norm_div, hζ, div_one, ← dist_eq_norm]
    exact hz.trans_le hr
  simpa using mem_slitPlane_of_norm_lt_one h1

private lemma continuousAt_log_div {ζ z : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : r ≤ 1)
    (hz : z ∈ ball ζ r) : ContinuousAt (fun z ↦ log (z / ζ)) z :=
  (continuousAt_id.div_const ζ).clog (div_mem_slitPlane hζ hr hz)

private lemma ne_zero_of_mem_ball_of_norm_eq_one {ζ z : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : r ≤ 1)
    (hz : z ∈ ball ζ r) : z ≠ 0 := by
  rintro rfl
  rw [mem_ball, dist_eq_norm, zero_sub, norm_neg, hζ] at hz
  linarith

/-- A point of the circle is in the closed punctured disc. -/
private lemma mem_closedBall_sdiff_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ζ ∈ closedBall (0 : ℂ) 1 \ {0} :=
  ⟨mem_closedBall_zero_iff.2 hζ.le, norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)⟩

/-- A small disc around a point of the circle meets the closed unit disc away from the origin and
is sent by `F` near the value at this point. -/
private lemma exists_radius_mapsTo {F : ℂ → ℂ} (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, r ≤ 1 / 2 ∧ closedBall (0 : ℂ) 1 ∩ ball ζ r ⊆ closedBall 0 1 \ {0} ∧
      MapsTo F (closedBall (0 : ℂ) 1 ∩ ball ζ r) (ball (F ζ) ρ) := by
  have hF : ∀ᶠ z in 𝓝[closedBall 0 1 \ {0}] ζ, F z ∈ ball (F ζ) ρ :=
    (hcont ζ (mem_closedBall_sdiff_of_norm_eq_one hζ)).tendsto (ball_mem_nhds _ hρ)
  obtain ⟨r₁, hr₁, hr₁F⟩ := Metric.mem_nhdsWithin_iff.1 hF
  have hr2 : min r₁ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hsub : closedBall (0 : ℂ) 1 ∩ ball ζ (min r₁ (1 / 2)) ⊆ closedBall 0 1 \ {0} :=
    fun z hz ↦
      ⟨hz.1, ne_zero_of_mem_ball_of_norm_eq_one hζ (hr2.trans (by norm_num)) hz.2⟩
  exact ⟨_, lt_min hr₁ (by norm_num), hr2, hsub,
    fun z hz ↦ hr₁F ⟨ball_subset_ball (min_le_left _ _) hz.2, hsub hz⟩⟩

/-- A nonvanishing solution of `(z y')² = 4 y` in a convex domain has a holomorphic square root
`x` with `z x' = ±1`. -/
private lemma exists_sqrt_of_mul_deriv_sq {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUne : U.Nonempty) {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y U) (hy0 : ∀ z ∈ U, y z ≠ 0)
    (hode : ∀ z ∈ U, (z * deriv y z) ^ 2 = 4 * y z) :
    ∃ x : ℂ → ℂ, DifferentiableOn ℂ x U ∧ (∀ z ∈ U, x z ^ 2 = y z) ∧
      ∃ σ : ℂ, σ ^ 2 = 1 ∧ ∀ z ∈ U, z * deriv x z = σ := by
  obtain ⟨x, hxd, hxy⟩ := TauCeti.exists_differentiableOn_pow_eq (hUc.isSimplyConnected hUne) hUo
    hy (fun ⟨z, hz, h0⟩ ↦ hy0 z hz h0) two_ne_zero
  have hsq : ∀ z ∈ U, (z * deriv x z) ^ 2 = 1 := by
    intro z hz
    have hxz := (hxd.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h1 : deriv y z = 2 * x z * deriv x z := by
      have h2 : HasDerivAt y (2 * x z * deriv x z) z := by
        refine ((hxz.pow 2).congr_of_eventuallyEq ?_).congr_deriv (by simp)
        filter_upwards [hUo.mem_nhds hz] with t ht
        exact (hxy ht).symm
      exact h2.deriv
    have h3 := hode z hz
    rw [h1, ← hxy hz] at h3
    have h4 : x z ^ 2 = y z := hxy hz
    refine mul_left_cancel₀ (h4 ▸ hy0 z hz : x z ^ 2 ≠ 0) ?_
    linear_combination h3 / 4
  refine ⟨x, hxd, fun z hz ↦ hxy hz, ?_⟩
  have hsign : EqOn (fun z ↦ z * deriv x z) 1 U ∨ EqOn (fun z ↦ z * deriv x z) (-1) U := by
    refine hUc.isPreconnected.eq_or_eq_neg_of_sq_eq
      (continuousOn_id.mul (hxd.deriv hUo).continuousOn) continuousOn_const (fun z hz ↦ ?_)
      fun _ ↦ one_ne_zero
    simpa using hsq z hz
  rcases hsign with h1 | h1
  · exact ⟨1, one_pow 2, fun z hz ↦ h1 hz⟩
  · exact ⟨-1, neg_one_sq, fun z hz ↦ h1 hz⟩

/-- If `z x' = σ` near a point `ζ` of the circle and `x → 0` at `ζ`, then `x = σ log (z / ζ)`. -/
private lemma eqOn_mul_log_of_mul_deriv_eq {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {ζ σ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr : r ≤ 1) (hr0 : 0 < r) (hUr : U ⊆ ball ζ r)
    (hU0 : ∀ z ∈ U, z ≠ 0) (hζcl : ζ ∈ closure U) {x : ℂ → ℂ} (hx : DifferentiableOn ℂ x U)
    (hσx : ∀ z ∈ U, z * deriv x z = σ) (hx0 : Tendsto x (𝓝[U] ζ) (𝓝 0)) :
    EqOn x (fun z ↦ σ * log (z / ζ)) U := by
  have hζ0 : ζ ≠ 0 := (mem_closedBall_sdiff_of_norm_eq_one hζ).2
  have hlogd : ∀ z ∈ U, HasDerivAt (fun z ↦ log (z / ζ)) z⁻¹ z := by
    intro z hz
    refine (((hasDerivAt_id z).div_const ζ).clog
      (div_mem_slitPlane hζ hr (hUr hz))).congr_deriv ?_
    have hz0 : z ≠ 0 := hU0 z hz
    simp only [id_eq]
    field_simp
  set f : ℂ → ℂ := fun z ↦ x z - σ * log (z / ζ)
  have hfd : ∀ z ∈ U, HasDerivAt f (deriv x z - σ * z⁻¹) z := fun z hz ↦
    (hx.differentiableAt (hUo.mem_nhds hz)).hasDerivAt.sub ((hlogd z hz).const_mul σ)
  obtain ⟨κ, hκ⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hfd z hz).differentiableAt.differentiableWithinAt) fun z hz ↦ by
      have hz0 : z ≠ 0 := hU0 z hz
      rw [(hfd z hz).deriv, ← hσx z hz]
      simp [hz0, mul_comm z]
  have : NeBot (𝓝[U] ζ) := mem_closure_iff_nhdsWithin_neBot.1 hζcl
  have hlog : Tendsto (fun z ↦ log (z / ζ)) (𝓝[U] ζ) (𝓝 0) := by
    have h1 := (continuousAt_log_div hζ hr (mem_ball_self hr0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := U))
    rwa [div_self hζ0, log_one] at h1
  have hκ0 : κ = 0 := by
    have h1 : Tendsto f (𝓝[U] ζ) (𝓝 (0 - σ * 0)) := hx0.sub (hlog.const_mul σ)
    rw [mul_zero, sub_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hκ z hz).symm
  intro z hz
  have := hκ z hz
  rw [hκ0] at this
  exact sub_eq_zero.1 this

namespace IsGoluzinMap

variable {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}

/-- Values of `F` on the circle are omitted. -/
private lemma mem_omitted_of_norm_eq_one (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    F ζ ∈ omitted F := by
  rw [← h.image_sphere hcont]
  exact mem_image_of_mem F (mem_sphere_zero_iff_norm.2 hζ)

/-- Near a point `ζ₀` of the circle the local coordinate at `F ζ₀` is the square of the
logarithm: `S (F z) = (log (z / ζ₀))²`. -/
theorem eventually_eq_log_sq (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1) {S : ℂ → ℂ}
    (hS : AnalyticAt ℂ S (F ζ₀)) (hS0 : S (F ζ₀) = 0)
    (hSo : analyticOrderAt S (F ζ₀) = localOrder E P (F ζ₀))
    (hSd : ∀ᶠ w in 𝓝 (F ζ₀), deriv S w ^ 2 * ∏ a ∈ E, (w - a) = 4 * P.eval w * S w) :
    ∀ᶠ z in 𝓝[closedBall 0 1] ζ₀, S (F z) = log (z / ζ₀) ^ 2 := by
  set w₀ := F ζ₀
  have hw₀O : w₀ ∈ omitted F := h.mem_omitted_of_norm_eq_one hcont hζ
  have hζmem := mem_closedBall_sdiff_of_norm_eq_one hζ
  have hne := eventually_ne_zero_of_ode h.monic.ne_zero hS hSo hSd
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨ρ, hρ, hρS⟩ := Metric.eventually_nhds_iff_ball.1
    (hS.eventually_analyticAt.and (hSd.and hne))
  -- a disc around `ζ₀` that is sent into the disc around `w₀`
  obtain ⟨r, hr0, hr2, hsub, hrF⟩ := exists_radius_mapsTo hcont hζ hρ
  have hr1 : r ≤ 1 := hr2.trans (by norm_num)
  set U := ball (0 : ℂ) 1 ∩ ball ζ₀ r
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  have hUsub : U ⊆ closedBall 0 1 ∩ ball ζ₀ r := inter_subset_inter_left _ ball_subset_closedBall
  have hUD : U ⊆ ball 0 1 \ {0} := fun z hz ↦ ⟨hz.1, (hsub (hUsub hz)).2⟩
  have hζcl : ζ₀ ∈ closure U :=
    closedBall_inter_subset_closure ζ₀ r ⟨hζmem.1, mem_ball_self hr0⟩
  have hUne : U.Nonempty := closure_nonempty_iff.1 ⟨ζ₀, hζcl⟩
  have hUρ : ∀ z ∈ U, F z ∈ ball w₀ ρ := fun z hz ↦ hrF (hUsub hz)
  have hFU : DifferentiableOn ℂ F U := h.toIsExteriorMap.differentiableOn.mono hUD
  set y : ℂ → ℂ := fun z ↦ S (F z)
  have hyd : ∀ z ∈ U, HasDerivAt y (deriv S (F z) * deriv F z) z := fun z hz ↦
    (hρS _ (hUρ z hz)).1.differentiableAt.hasDerivAt.comp z
      (hFU.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
  have hy0 : ∀ z ∈ U, y z ≠ 0 := by
    intro z hz
    have hFz : F z ≠ w₀ := fun hc ↦ hw₀O (hc ▸ mem_image_of_mem F (hUD hz))
    exact ((hρS _ (hUρ z hz)).2.2 hFz).1
  have hode : ∀ z ∈ U, (z * deriv y z) ^ 2 = 4 * y z := by
    intro z hz
    rw [(hyd z hz).deriv]
    have hA : ∏ a ∈ E, (F z - a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha ↦
      sub_ne_zero.2 fun hc ↦ h.subset ha (hc ▸ mem_image_of_mem F (hUD hz))
    have h1 := h.ode z (hUD hz)
    have hP : P.eval (F z) ≠ 0 := fun h0 ↦ hA (by rw [h1, h0, zero_mul])
    have h2 := (hρS _ (hUρ z hz)).2.1
    rw [h1] at h2
    refine mul_left_cancel₀ hP ?_
    change _ = P.eval (F z) * (4 * S (F z))
    linear_combination h2
  obtain ⟨x, hxd, hxy, σ, hσ, hσx⟩ := exists_sqrt_of_mul_deriv_sq hUo hUc hUne
    (fun z hz ↦ (hyd z hz).differentiableAt.differentiableWithinAt) hy0 hode
  have hFlim : Tendsto F (𝓝[U] ζ₀) (𝓝 w₀) :=
    (hcont ζ₀ hζmem).mono_left (nhdsWithin_mono _ fun z hz ↦
      ⟨ball_subset_closedBall (hUD hz).1, (hUD hz).2⟩)
  have hx0 : Tendsto x (𝓝[U] ζ₀) (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ x z ^ 2) (𝓝[U] ζ₀) (𝓝 0) := by
      have h2 := hS.continuousAt.tendsto.comp hFlim
      rw [hS0] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hxy z hz).symm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := h1.norm.sqrt
    simpa using h3
  have hlog := eqOn_mul_log_of_mul_deriv_eq hUo hUc.isPreconnected hζ hr1 hr0 inter_subset_right
    (fun z hz ↦ (hUD hz).2) hζcl hxd hσx hx0
  have hU_eq : EqOn (fun z ↦ S (F z)) (fun z ↦ log (z / ζ₀) ^ 2) U := by
    intro z hz
    change y z = _
    rw [← hxy z hz, hlog hz, mul_pow, hσ, one_mul]
  -- extend to the closed disc by continuity
  have hclosed : EqOn (fun z ↦ S (F z)) (fun z ↦ log (z / ζ₀) ^ 2)
      (closedBall 0 1 ∩ ball ζ₀ r) := by
    refine hU_eq.of_subset_closure ?_ ?_ hUsub (closedBall_inter_subset_closure ζ₀ r)
    · intro z hz
      exact (hρS _ (hrF hz)).1.continuousAt.comp_continuousWithinAt ((hcont z (hsub hz)).mono hsub)
    · intro z hz
      exact ((continuousAt_log_div hζ hr1 hz.2).pow 2).continuousWithinAt
  filter_upwards [inter_mem_nhdsWithin (closedBall (0 : ℂ) 1) (ball_mem_nhds ζ₀ hr0)] with z hz
  exact hclosed hz

/-- The logarithmic form of `F` on a disc around a point of the circle. -/
private lemma exists_radius_eq_log_sq (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ₀ w : ℂ} (hζ : ‖ζ₀‖ = 1) (hw : F ζ₀ = w)
    {S : ℂ → ℂ} (hS : AnalyticAt ℂ S w) (hS0 : S w = 0)
    (hSo : analyticOrderAt S w = localOrder E P w)
    (hSd : ∀ᶠ x in 𝓝 w, deriv S x ^ 2 * ∏ a ∈ E, (x - a) = 4 * P.eval x * S x) :
    ∃ r > 0, ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ ball ζ₀ r → S (F z) = log (z / ζ₀) ^ 2 := by
  subst hw
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhdsWithin_iff.1
    (h.eventually_eq_log_sq hcont hζ hS hS0 hSo hSd)
  exact ⟨r, hr, fun z hz1 hz2 ↦ hrS ⟨hz2, hz1⟩⟩

/-- Each value is taken finitely many times on the circle. -/
theorem finite_preimage (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (w : ℂ) :
    {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}.Finite := by
  set Z := {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}
  have hsph : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} := fun z hz ↦
    mem_closedBall_sdiff_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hz)
  have hZc : IsCompact Z := by
    have : IsClosed Z :=
      (hcont.mono hsph).preimage_isClosed_of_isClosed isClosed_sphere isClosed_singleton
    exact (isCompact_sphere 0 1).of_isClosed_subset this fun z hz ↦ hz.1
  obtain ⟨S, hS, hS0, hSo, hSd⟩ := exists_localCoordinate E h.monic.ne_zero w
  have hloc : ∀ ζ ∈ Z, ∃ r > 0, ∀ ξ ∈ Z, ξ ∈ ball ζ r → ξ = ζ := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ.1
    obtain ⟨r, hr, hrS⟩ := h.exists_radius_eq_log_sq hcont hζ1 hζ.2 hS hS0 hSo hSd
    refine ⟨min r 1, lt_min hr one_pos, fun ξ hξ hξr ↦ ?_⟩
    have h1 := hrS ξ (sphere_subset_closedBall hξ.1) (ball_subset_ball (min_le_left _ _) hξr)
    rw [hξ.2, hS0] at h1
    have h2 : log (ξ / ζ) = 0 := by simpa using h1.symm
    have hζ0 : ζ ≠ 0 := (hsph hζ.1).2
    have hξ0 : ξ ≠ 0 := (hsph hξ.1).2
    have h3 := exp_log (div_ne_zero hξ0 hζ0)
    rw [h2, Complex.exp_zero] at h3
    exact (div_eq_one_iff_eq hζ0).1 h3.symm
  choose! r hr hrZ using hloc
  obtain ⟨t, ht, hcov⟩ := hZc.elim_nhds_subcover (fun ζ ↦ ball ζ (r ζ))
    fun ζ hζ ↦ ball_mem_nhds ζ (hr ζ hζ)
  refine t.finite_toSet.subset fun ξ hξ ↦ ?_
  obtain ⟨ζ, hζt, hξζ⟩ := mem_iUnion₂.1 (hcov hξ)
  exact (hrZ ζ (ht ζ hζt) ξ hξ hξζ) ▸ hζt

/-- Every value is taken by `F` on the closed punctured disc. -/
private lemma mem_image_closedBall_sdiff (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (v : ℂ) :
    v ∈ F '' (closedBall 0 1 \ {0}) := by
  by_cases hvO : v ∈ omitted F
  · rw [← h.image_sphere hcont] at hvO
    exact image_mono (fun z hz ↦
      mem_closedBall_sdiff_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hz)) hvO
  · rw [omitted, notMem_compl_iff] at hvO
    exact image_mono (sdiff_subset_sdiff_left ball_subset_closedBall) hvO

/-- Values near an omitted value `w` are only taken near the preimages of `w` on the circle. -/
private lemma eventually_preimage_near (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w : ℂ} (hw : w ∈ omitted F) {ρ : ℝ}
    (hρ0 : 0 < ρ) :
    ∀ᶠ v in 𝓝 w, ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F z = v →
      ∃ ζ ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}, z ∈ ball ζ ρ := by
  set Z := {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}
  -- `F` is large near the origin
  obtain ⟨ε, hε, hεF⟩ : ∃ ε > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ε → F z ∉ ball w 1 := by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ∉ ball w 1 :=
      h.toIsExteriorMap.tendsto_zero.eventually
        (Bornology.isBounded_def.1 (isBounded_ball (x := w) (r := 1)))
    obtain ⟨ε, hε, hεF⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨ε, hε, fun z hz hzε ↦ hεF ⟨mem_ball_zero_iff.2 hzε, hz⟩⟩
  set K := (closedBall (0 : ℂ) 1 \ ball 0 ε) \ ⋃ ζ ∈ Z, ball ζ ρ
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).diff isOpen_ball).diff
      (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hKsub : K ⊆ closedBall 0 1 \ {0} := fun z hz ↦ ⟨hz.1.1, fun h0 ↦ hz.1.2 (by
    rw [mem_singleton_iff] at h0
    rw [h0]
    exact mem_ball_self hε)⟩
  have hwK : w ∉ F '' K := by
    rintro ⟨z, hz, hzw⟩
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz.1.1) with h1 | h1
    · have hzZ : z ∈ Z := ⟨mem_sphere_zero_iff_norm.2 h1, hzw⟩
      exact hz.2 (mem_iUnion₂.2 ⟨z, hzZ, mem_ball_self hρ0⟩)
    · exact hw (hzw ▸ mem_image_of_mem F ⟨mem_ball_zero_iff.2 h1, (hKsub hz).2⟩)
  have hFK : IsClosed (F '' K) := (hKc.image_of_continuousOn (hcont.mono hKsub)).isClosed
  have h1 : ∀ᶠ v in 𝓝 w, v ∉ F '' K := hFK.isOpen_compl.eventually_mem hwK
  filter_upwards [h1, ball_mem_nhds w one_pos] with v hvK hv1 z hz hzv
  have hzε : z ∉ ball (0 : ℂ) ε := fun hc ↦
    hεF z hz.2 (mem_ball_zero_iff.1 hc) (hzv ▸ hv1)
  by_contra hc
  exact hvK ⟨z, ⟨⟨hz.1, hzε⟩, fun hmem ↦ hc (by simpa using mem_iUnion₂.1 hmem)⟩, hzv⟩

/-- The point `ζ e^{-t}`, `t > 0`, is in the punctured disc. -/
private lemma mul_cexp_neg_mem {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 < t) :
    ζ * cexp (-(t : ℂ)) ∈ ball (0 : ℂ) 1 \ {0} := by
  refine ⟨mem_ball_zero_iff.2 ?_,
    mul_ne_zero (mem_closedBall_sdiff_of_norm_eq_one hζ).2 (exp_ne_zero _)⟩
  rw [norm_mul, hζ, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)

/-- For small `x > 0` the points `ζ e^{-√x}` are near `ζ` and are sent near `F ζ`. -/
private lemma eventually_radial_mem {F : ℂ → ℂ} (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ζ * cexp (-(√x : ℂ)) ∈ ball ζ ρ ∧
      F (ζ * cexp (-(√x : ℂ))) ∈ ball (F ζ) r := by
  have hpt : Tendsto (fun x : ℝ ↦ ζ * cexp (-(√x : ℂ))) (𝓝[>] 0) (𝓝 ζ) := by
    have h1 : Continuous fun x : ℝ ↦ ζ * cexp (-(√x : ℂ)) := by fun_prop
    exact (h1.tendsto' 0 ζ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ ζ * cexp (-(√x : ℂ))) (𝓝[>] 0)
      (𝓝[closedBall 0 1 \ {0}] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hpt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have := mul_cexp_neg_mem hζ (Real.sqrt_pos.2 hx)
    exact ⟨ball_subset_closedBall this.1, this.2⟩
  have h3 := (hcont ζ (mem_closedBall_sdiff_of_norm_eq_one hζ)).tendsto.comp h2
  exact (hpt.eventually_mem (ball_mem_nhds ζ hρ)).and (h3 (ball_mem_nhds _ hr))

/-- If `log² (z / ζ) = x > 0` and `z` is in the closed disc, then `z = ζ e^{-√x}`. -/
private lemma eq_mul_cexp_neg_sqrt {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) {x : ℝ}
    (hx : 0 < x) (h : log (z / ζ) ^ 2 = x) : z = ζ * cexp (-(√x : ℂ)) := by
  have hζ0 : ζ ≠ 0 := (mem_closedBall_sdiff_of_norm_eq_one hζ).2
  have hre : (log (z / ζ)).re ≤ 0 := by
    rw [log_re, norm_div, hζ, div_one]
    exact Real.log_nonpos (norm_nonneg _) hz
  have hsqrt : (√x : ℂ) ^ 2 = x := by rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have h2 : log (z / ζ) = -(√x : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans hsqrt.symm) with h3 | h3
    · rw [h3, Complex.ofReal_re] at hre
      exact absurd hre (not_le.2 (Real.sqrt_pos.2 hx))
    · exact h3
  rw [← h2, exp_log (div_ne_zero hz0 hζ0), mul_div_cancel₀ _ hζ0]

/-- The number of points of the circle with a given value `w` is `localOrder E P w`. -/
theorem ncard_preimage (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w : ℂ} (hw : w ∈ omitted F) :
    {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}.ncard = localOrder E P w := by
  set Z := {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w}
  have hZfin : Z.Finite := h.finite_preimage hcont w
  have hZ1 : ∀ ζ ∈ Z, ‖ζ‖ = 1 := fun ζ hζ ↦ mem_sphere_zero_iff_norm.1 hζ.1
  obtain ⟨S, hS, hS0, hSo, hSd⟩ := exists_localCoordinate E h.monic.ne_zero w
  -- a common radius of discs around the preimages
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ ∈ Z, ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ ball ζ ρ →
      S (F z) = log (z / ζ) ^ 2 := by
    refine (eventually_all_finite hZfin).2 fun ζ hζ ↦ ?_
    obtain ⟨r, hr, hrS⟩ := h.exists_radius_eq_log_sq hcont (hZ1 ζ hζ) hζ.2 hS hS0 hSo hSd
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ρ hρ z hz hzρ
    exact hrS z hz (ball_subset_ball hρ.le hzρ)
  obtain ⟨ρ, hρZ, hρ0⟩ := (hρ.and self_mem_nhdsWithin).exists
  -- a disc around `w`
  have hne := eventually_ne_zero_of_ode h.monic.ne_zero hS hSo hSd
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨r, hr, hrS⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hS.eventually_analyticAt.and (hne.and (h.eventually_preimage_near hcont hw hρ0)))
  obtain ⟨δ, hδ, hcount⟩ := TauCeti.localDegree_card (f := S) (z₀ := w) hr
    (fun x hx ↦ (hrS hx).1)
    (fun x hx hxw ↦ hS0 ▸ ((hrS hx).2.1 hxw).1)
    (fun x hx hxw ↦ ((hrS (ball_subset_closedBall hx)).2.1 hxw).2)
  -- the points over a small positive value
  set p : ℝ → ℂ → ℂ := fun x ζ ↦ ζ * cexp (-(√x : ℂ))
  have hpmem : ∀ x : ℝ, 0 < x → ∀ ζ ∈ Z, p x ζ ∈ ball (0 : ℂ) 1 \ {0} := fun x hx ζ hζ ↦
    mul_cexp_neg_mem (hZ1 ζ hζ) (Real.sqrt_pos.2 hx)
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ ζ ∈ Z, p x ζ ∈ ball ζ ρ ∧ F (p x ζ) ∈ ball w r := by
    refine (eventually_all_finite hZfin).2 fun ζ hζ ↦ ?_
    have h1 := eventually_radial_mem hcont (hZ1 ζ hζ) hρ0 hr
    rwa [hζ.2] at h1
  have hxδ : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < δ := nhdsWithin_le_nhds (eventually_lt_nhds hδ)
  obtain ⟨x, ⟨hxZ, hxδ'⟩, hx0⟩ := ((hev.and hxδ).and self_mem_nhdsWithin).exists
  have hx0' : (x : ℂ) ≠ S w := by
    rw [hS0]
    exact_mod_cast hx0.ne'
  have hcard := (hcount x hx0' (by
    rw [hS0, sub_zero, Complex.norm_of_nonneg hx0.le]
    exact hxδ')).2.1
  have hsqrt : (√x : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx0.le]
  have himage : {z ∈ ball w r | S z = x} = (fun ζ ↦ F (p x ζ)) '' Z := by
    ext v
    constructor
    · rintro ⟨hvr, hvx⟩
      have hv := hrS (ball_subset_closedBall hvr)
      obtain ⟨z, hz, hzv⟩ := h.mem_image_closedBall_sdiff hcont v
      obtain ⟨ζ, hζ, hzζ⟩ := hv.2.2 z hz hzv
      have h1 := hρZ ζ hζ z hz.1 hzζ
      rw [hzv, hvx] at h1
      have h2 : p x ζ = z :=
        (eq_mul_cexp_neg_sqrt (hZ1 ζ hζ) (mem_closedBall_zero_iff.1 hz.1) hz.2 hx0 h1.symm).symm
      exact ⟨ζ, hζ, (congrArg F h2).trans hzv⟩
    · rintro ⟨ζ, hζ, rfl⟩
      refine ⟨(hxZ ζ hζ).2, ?_⟩
      rw [hρZ ζ hζ (p x ζ) (ball_subset_closedBall (hpmem x hx0 ζ hζ).1) (hxZ ζ hζ).1]
      have hζ0 : ζ ≠ 0 := (mem_closedBall_sdiff_of_norm_eq_one (hZ1 ζ hζ)).2
      have h1 : p x ζ / ζ = cexp (-(√x : ℂ)) := mul_div_cancel_left₀ _ hζ0
      rw [h1, log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), neg_sq, hsqrt]
  have hinj : InjOn (fun ζ ↦ F (p x ζ)) Z := by
    intro ζ hζ ξ hξ heq
    have h1 : p x ζ = p x ξ := h.injOn (hpmem x hx0 ζ hζ) (hpmem x hx0 ξ hξ) heq
    exact mul_right_cancel₀ (exp_ne_zero _) h1
  have hord : analyticOrderNatAt (fun v ↦ S v - S w) w = localOrder E P w := by
    simp only [hS0, sub_zero]
    rw [analyticOrderNatAt, hSo, ENat.toNat_natCast]
  rw [himage, hinj.ncard_image, hord] at hcard
  exact hcard

/-- The square of `log (z / ζ)` determines `s ∘ F` up to a sign, constant near `ζ`. -/
private lemma exists_sign {F : ℂ → ℂ} (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {s : ℂ → ℂ} (hs : AnalyticAt ℂ s (F ζ))
    (hsq : ∀ᶠ z in 𝓝[closedBall 0 1] ζ, s (F z) ^ 2 = log (z / ζ) ^ 2) :
    ∃ σ : ℂ, σ ^ 2 = 1 ∧ ∀ᶠ z in 𝓝[closedBall 0 1] ζ, s (F z) = σ * log (z / ζ) := by
  have hζmem := mem_closedBall_sdiff_of_norm_eq_one hζ
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 hs.eventually_analyticAt
  obtain ⟨r₁, hr₁, hr₁2, hsub₁, hrF⟩ := exists_radius_mapsTo hcont hζ hρ
  obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.mem_nhdsWithin_iff.1 hsq
  set r := min r₁ r₂
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (hr₁2.trans (by norm_num))
  have hrr₁ : closedBall (0 : ℂ) 1 ∩ ball ζ r ⊆ closedBall 0 1 ∩ ball ζ r₁ :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  have hsub : closedBall (0 : ℂ) 1 ∩ ball ζ r ⊆ closedBall 0 1 \ {0} := hrr₁.trans hsub₁
  set U := ball (0 : ℂ) 1 ∩ ball ζ r
  have hUsub : U ⊆ closedBall 0 1 ∩ ball ζ r := inter_subset_inter_left _ ball_subset_closedBall
  have hUc : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  have hsF : ContinuousOn (fun z ↦ s (F z)) (closedBall 0 1 ∩ ball ζ r) := fun z hz ↦
    (hρs _ (hrF (hrr₁ hz))).continuousAt.comp_continuousWithinAt ((hcont z (hsub hz)).mono hsub)
  have hlog : ContinuousOn (fun z ↦ log (z / ζ)) (closedBall 0 1 ∩ ball ζ r) := fun z hz ↦
    (continuousAt_log_div hζ hr1 hz.2).continuousWithinAt
  have hlog0 : ∀ z ∈ U, log (z / ζ) ≠ 0 := by
    intro z hz h0
    have h1 := exp_log (slitPlane_ne_zero (div_mem_slitPlane hζ hr1 hz.2))
    rw [h0, Complex.exp_zero] at h1
    have h2 : z = ζ := (div_eq_one_iff_eq hζmem.2).1 h1.symm
    have h3 := mem_ball_zero_iff.1 hz.1
    rw [h2, hζ] at h3
    exact lt_irrefl _ h3
  have hsign := hUc.isPreconnected.eq_or_eq_neg_of_sq_eq (hsF.mono hUsub) (hlog.mono hUsub)
    (fun z hz ↦ hr₂s ⟨ball_subset_ball (min_le_right _ _) hz.2, ball_subset_closedBall hz.1⟩)
    fun {z} hz ↦ hlog0 z hz
  obtain ⟨σ, hσ, hσs⟩ :
      ∃ σ : ℂ, σ ^ 2 = 1 ∧ EqOn (fun z ↦ s (F z)) (fun z ↦ σ * log (z / ζ)) U := by
    rcases hsign with h1 | h1
    · exact ⟨1, one_pow 2, fun z hz ↦ by simpa using h1 hz⟩
    · exact ⟨-1, neg_one_sq, fun z hz ↦ by simpa using h1 hz⟩
  refine ⟨σ, hσ, ?_⟩
  have hclosed := hσs.of_subset_closure hsF (continuousOn_const.mul hlog) hUsub
    (closedBall_inter_subset_closure ζ r)
  filter_upwards [inter_mem_nhdsWithin (closedBall (0 : ℂ) 1) (ball_mem_nhds ζ hr0)] with z hz
  exact hclosed hz

/-- A value of order two has, besides a given preimage, exactly one other on the circle. -/
private lemma exists_other_preimage (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1)
    (hm : localOrder E P (F ζ₀) = 2) :
    ∃ ζ₁, ζ₁ ≠ ζ₀ ∧ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = F ζ₀} = {ζ₀, ζ₁} := by
  have hcard := h.ncard_preimage hcont (h.mem_omitted_of_norm_eq_one hcont hζ)
  rw [hm, ncard_eq_two] at hcard
  obtain ⟨a, b, hab, hZ⟩ := hcard
  have hθZ : ζ₀ ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = F ζ₀} :=
    ⟨mem_sphere_zero_iff_norm.2 hζ, rfl⟩
  rw [hZ] at hθZ
  rcases hθZ with h1 | h1
  · exact ⟨b, h1 ▸ hab.symm, h1 ▸ hZ⟩
  · rw [mem_singleton_iff] at h1
    exact ⟨a, h1 ▸ hab, by rw [hZ, h1, pair_comm]⟩

/-- At a value `w` of order two, a square root `s` of the local coordinate is injective near `w`,
and `s (F z) = ± log (z / ζ)` near each preimage `ζ` of `w` on the circle. -/
private lemma exists_sqrt_coordinate (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w : ℂ} (hm : localOrder E P w = 2) :
    ∃ s : ℂ → ℂ, ∃ N ∈ 𝓝 w, InjOn s N ∧ ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = w →
      ∃ σ : ℂ, σ ^ 2 = 1 ∧ ∀ᶠ z in 𝓝[closedBall 0 1] ζ, s (F z) = σ * log (z / ζ) := by
  obtain ⟨S, hS, -, hSo, hSd⟩ := exists_localCoordinate E h.monic.ne_zero w
  have hSo' := hSo
  rw [hm, hS.analyticOrderAt_eq_natCast] at hSo'
  obtain ⟨g, hg, hg0, hSg⟩ := hSo'
  obtain ⟨v, hv, hv0, hvg⟩ := exists_analytic_sqrt hg hg0
  set s : ℂ → ℂ := fun x ↦ (x - w) * v x with hs
  have hsan : AnalyticAt ℂ s w := (analyticAt_id.sub analyticAt_const).mul hv
  have hsS : ∀ᶠ x in 𝓝 w, s x ^ 2 = S x := by
    filter_upwards [hvg, hSg] with x h1 h2
    rw [h2, hs, smul_eq_mul, ← h1]
    ring
  have hsd : deriv s w ≠ 0 := by
    have h1 : HasDerivAt s (1 * v w + (w - w) * deriv v w) w :=
      ((hasDerivAt_id w).sub_const w).mul hv.differentiableAt.hasDerivAt
    rw [h1.deriv, sub_self, zero_mul, add_zero, one_mul]
    exact hv0
  obtain ⟨N, hN, hsN⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hsan).2 hsd
  refine ⟨s, N, hN, hsN, fun ζ hζ hFζ ↦ ?_⟩
  refine exists_sign hcont hζ (hFζ.symm ▸ hsan) ?_
  have hlim : Tendsto F (𝓝[closedBall 0 1] ζ) (𝓝 w) := by
    have hζmem := mem_closedBall_sdiff_of_norm_eq_one hζ
    rw [← hFζ]
    have h1 : 𝓝[closedBall (0 : ℂ) 1 \ {0}] ζ = 𝓝[closedBall 0 1] ζ := by
      rw [sdiff_eq, nhdsWithin_inter_of_mem']
      exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hζmem.2)
    exact h1 ▸ (hcont ζ hζmem).tendsto
  have h2 : ∀ᶠ z in 𝓝[closedBall 0 1] ζ, S (F z) = log (z / ζ) ^ 2 := by
    obtain ⟨r, hr, hrS⟩ := h.exists_radius_eq_log_sq hcont hζ hFζ hS
      (apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [hSo, hm]; decide)) hSo hSd
    filter_upwards [inter_mem_nhdsWithin (closedBall (0 : ℂ) 1) (ball_mem_nhds ζ hr)] with z hz
    exact hrS z hz.1 hz.2
  filter_upwards [h2, hlim.eventually hsS] with z h3 h4
  rw [h4, h3]

/-- Along a path in the closed disc that tends to a preimage `ζ` of `w`, the values of `F` are
eventually in a given neighbourhood of `w`, and `s ∘ F = σ log (· / ζ)`. -/
private lemma eventually_mem_and_eq_mul_log {F s : ℂ → ℂ}
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w ζ σ : ℂ} (hζ : ‖ζ‖ = 1) (hFζ : F ζ = w)
    {N : Set ℂ} (hN : N ∈ 𝓝 w)
    (hσ : ∀ᶠ z in 𝓝[closedBall 0 1] ζ, s (F z) = σ * log (z / ζ))
    {l : Filter ℝ} {γ : ℝ → ℂ} (hγ : Tendsto γ l (𝓝 ζ))
    (hγm : ∀ᶠ t in l, γ t ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ t in l, F (γ t) ∈ N ∧ s (F (γ t)) = σ * log (γ t / ζ) := by
  have hζmem := mem_closedBall_sdiff_of_norm_eq_one hζ
  have h1 : Tendsto γ l (𝓝[closedBall 0 1] ζ) := tendsto_nhdsWithin_iff.2 ⟨hγ, hγm⟩
  have h2 : Tendsto γ l (𝓝[closedBall 0 1 \ {0}] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hγ, ?_⟩
    filter_upwards [hγm, hγ.eventually_ne hζmem.2] with t h3 h4
    exact ⟨h3, h4⟩
  have h3 := (hcont ζ hζmem).tendsto.comp h2
  rw [hFζ] at h3
  exact (h3.eventually_mem hN).and (h1.eventually hσ)

/-- The signs at two different preimages of the same value are opposite: otherwise two radial
points would have the same image. -/
private lemma sign_eq_neg (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w ζ₀ ζ₁ σ₀ σ₁ : ℂ} (hne : ζ₁ ≠ ζ₀)
    (hζ₀ : ‖ζ₀‖ = 1) (hFζ₀ : F ζ₀ = w) (hζ₁ : ‖ζ₁‖ = 1) (hFζ₁ : F ζ₁ = w)
    {s : ℂ → ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 w) (hsN : InjOn s N)
    (hσ₀ : σ₀ ^ 2 = 1) (h₀ : ∀ᶠ z in 𝓝[closedBall 0 1] ζ₀, s (F z) = σ₀ * log (z / ζ₀))
    (hσ₁ : σ₁ ^ 2 = 1) (h₁ : ∀ᶠ z in 𝓝[closedBall 0 1] ζ₁, s (F z) = σ₁ * log (z / ζ₁)) :
    σ₁ = -σ₀ := by
  have hσ : σ₁ = σ₀ ∨ σ₁ = -σ₀ := sq_eq_sq_iff_eq_or_eq_neg.1 (hσ₁.trans hσ₀.symm)
  refine hσ.resolve_left fun heq ↦ ?_
  have hev : ∀ ζ σ : ℂ, ‖ζ‖ = 1 → F ζ = w →
      (∀ᶠ z in 𝓝[closedBall 0 1] ζ, s (F z) = σ * log (z / ζ)) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, F (ζ * cexp (-(t : ℂ))) ∈ N ∧
        s (F (ζ * cexp (-(t : ℂ)))) = σ * log (ζ * cexp (-(t : ℂ)) / ζ) := by
    intro ζ σ hζ hFζ hσ
    have h1 : Continuous fun t : ℝ ↦ ζ * cexp (-(t : ℂ)) := by fun_prop
    refine eventually_mem_and_eq_mul_log hcont hζ hFζ hN hσ
      ((h1.tendsto' 0 ζ (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ball_subset_closedBall (mul_cexp_neg_mem hζ ht).1
  obtain ⟨t, ⟨h2, h3⟩, ht⟩ := (((hev _ _ hζ₀ hFζ₀ h₀).and (hev _ _ hζ₁ hFζ₁ h₁)).and
    self_mem_nhdsWithin).exists
  have hl : ∀ ζ : ℂ, ‖ζ‖ = 1 → log (ζ * cexp (-(t : ℂ)) / ζ) = -(t : ℂ) := fun ζ hζ ↦ by
    rw [mul_div_cancel_left₀ _ (mem_closedBall_sdiff_of_norm_eq_one hζ).2,
      log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  have h4 : F (ζ₀ * cexp (-(t : ℂ))) = F (ζ₁ * cexp (-(t : ℂ))) := by
    refine hsN h2.1 h3.1 ?_
    rw [h2.2, h3.2, hl _ hζ₀, hl _ hζ₁, heq]
  have h5 := h.injOn (mul_cexp_neg_mem hζ₀ ht) (mul_cexp_neg_mem hζ₁ ht) h4
  exact hne (mul_right_cancel₀ (exp_ne_zero _) h5).symm

/-- A point of the circle where `F` is not in `E` nor a root of `P` has exactly one partner, and the
identification near these two points reverses the orientation and preserves the length. -/
theorem exists_partner (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {θ : ℝ} (hE : F (cis θ) ∉ E)
    (hP : ¬ P.IsRoot (F (cis θ))) :
    ∃ φ : ℝ, cis φ ≠ cis θ ∧ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = F (cis θ)} = {cis θ, cis φ} ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), F (cis (θ + t)) = F (cis (φ - t)) := by
  set w := F (cis θ) with hw
  have hcis : ∀ t : ℝ, ‖cis t‖ = 1 := fun t ↦ norm_exp_ofReal_mul_I t
  have hm : localOrder E P w = 2 := by
    rw [localOrder, ite_eq_right hE, Polynomial.rootMultiplicity_eq_zero hP]
  obtain ⟨ζ₁, hne, hZ'⟩ := h.exists_other_preimage hcont (hcis θ) (hw ▸ hm)
  have hζ₁Z : ζ₁ ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w} := hZ' ▸ Or.inr rfl
  have hζ₁ : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₁Z.1
  have hFζ₁ : F ζ₁ = w := hζ₁Z.2
  have hφ : cis ζ₁.arg = ζ₁ := cis_arg_of_norm_eq_one hζ₁
  refine ⟨ζ₁.arg, hφ.symm ▸ hne, hφ.symm ▸ hZ', ?_⟩
  obtain ⟨s, N, hN, hsN, hsign⟩ := h.exists_sqrt_coordinate hcont hm
  obtain ⟨σ₀, hσ₀, h₀⟩ := hsign (cis θ) (hcis θ) rfl
  obtain ⟨σ₁, hσ₁, h₁⟩ := hsign ζ₁ hζ₁ hFζ₁
  have hsum : σ₁ = -σ₀ :=
    h.sign_eq_neg hcont hne (hcis θ) rfl hζ₁ hFζ₁ hN hsN hσ₀ h₀ hσ₁ h₁
  -- the identification
  have hrot : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ a : ℝ, ζ * cexp ((a : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
    intro ζ hζ a
    rw [mem_closedBall_zero_iff, norm_mul, hζ, norm_exp_ofReal_mul_I, one_mul]
  have hrotlim : ∀ (ζ : ℂ) (ε : ℝ),
      Tendsto (fun t : ℝ ↦ ζ * cexp (((ε * t : ℝ) : ℂ) * I)) (𝓝 0) (𝓝 ζ) := by
    intro ζ ε
    have h1 : Continuous fun t : ℝ ↦ ζ * cexp (((ε * t : ℝ) : ℂ) * I) := by fun_prop
    have h2 := h1.tendsto 0
    simpa using h2
  have e₀ := eventually_mem_and_eq_mul_log hcont (hcis θ) hw.symm hN h₀ (hrotlim (cis θ) 1)
    (Eventually.of_forall fun t ↦ hrot _ (hcis θ) _)
  have e₁ := eventually_mem_and_eq_mul_log hcont hζ₁ hFζ₁ hN h₁ (hrotlim ζ₁ (-1))
    (Eventually.of_forall fun t ↦ hrot _ hζ₁ _)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) one_pos
  filter_upwards [e₀, e₁, hsmall] with t h0 h1 ht
  have hπ := Real.pi_gt_three
  have hl : ∀ (ζ : ℂ), ‖ζ‖ = 1 → ∀ a : ℝ, |a| < 1 →
      log (ζ * cexp ((a : ℂ) * I) / ζ) = a * I := by
    intro ζ hζ a ha
    rw [abs_lt] at ha
    rw [mul_div_cancel_left₀ _ (mem_closedBall_sdiff_of_norm_eq_one hζ).2]
    refine log_exp ?_ ?_ <;> simp <;> linarith [ha.1, ha.2]
  have htabs : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
  have h2 : F (cis θ * cexp (((1 * t : ℝ) : ℂ) * I)) =
      F (ζ₁ * cexp (((-1 * t : ℝ) : ℂ) * I)) := by
    refine hsN h0.1 h1.1 ?_
    rw [h0.2, h1.2, hl _ (hcis θ) _ (by simpa using htabs), hl _ hζ₁ _ (by simpa using htabs),
      hsum]
    push_cast
    ring
  have h3 : cis (θ + t) = cis θ * cexp (((1 * t : ℝ) : ℂ) * I) := by
    rw [cis, cis, ← Complex.exp_add]
    push_cast
    ring_nf
  have h4 : cis (ζ₁.arg - t) = ζ₁ * cexp (((-1 * t : ℝ) : ℂ) * I) := by
    have h5 : cis (ζ₁.arg - t) = cis ζ₁.arg * cexp (((-1 * t : ℝ) : ℂ) * I) := by
      rw [cis, cis, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [h5, hφ]
  rw [h3, h4]
  exact h2

/-! ### The principal square root `x ^ (1 / 2)` -/

private lemma re_cpow_inv_two_nonneg (x : ℂ) : 0 ≤ (x ^ (2⁻¹ : ℂ)).re := by
  rw [cpow_inv_two_re]
  exact Real.sqrt_nonneg _

private lemma tendsto_cpow_inv_two_zero :
    Tendsto (fun x : ℂ ↦ x ^ (2⁻¹ : ℂ)) (𝓝 0) (𝓝 0) := by
  have h := (continuousAt_cpow_const_of_re_pos (z := 0) (w := 2⁻¹) (Or.inl le_rfl)
    (by norm_num)).tendsto
  rwa [zero_cpow (by norm_num : (2⁻¹ : ℂ) ≠ 0)] at h

/-- The boundary value of `x ^ (1 / 2)` at a point of the negative axis, along a set where the
logarithm has a limit. -/
private lemma tendsto_cpow_inv_two_of_log {x₀ : ℂ} (hx₀ : x₀ ≠ 0) {s : Set ℂ} (hs : (0 : ℂ) ∉ s)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hl : Tendsto log (𝓝[s] x₀) (𝓝 ((Real.log ‖x₀‖ : ℂ) + ε * π * I))) :
    Tendsto (fun x : ℂ ↦ x ^ (2⁻¹ : ℂ)) (𝓝[s] x₀) (𝓝 (√‖x₀‖ * (ε * I))) := by
  have hexp : cexp (((Real.log ‖x₀‖ : ℂ) + ε * π * I) * 2⁻¹) = √‖x₀‖ * (ε * I) := by
    have hn : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    have h1 : cexp ((Real.log ‖x₀‖ : ℂ) * 2⁻¹) = √‖x₀‖ := by
      have h2 : (Real.log ‖x₀‖ : ℂ) * 2⁻¹ = ((Real.log ‖x₀‖ / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h2, ← Complex.ofReal_exp, ← Real.log_sqrt hn.le, Real.exp_log (Real.sqrt_pos.2 hn)]
    have h3 : cexp (ε * π * I * 2⁻¹) = ε * I := by
      rcases hε with rfl | rfl
      · have : ((1 : ℝ) : ℂ) * π * I * 2⁻¹ = π / 2 * I := by
          push_cast
          ring
        rw [this, exp_pi_div_two_mul_I, Complex.ofReal_one, one_mul]
      · have : ((-1 : ℝ) : ℂ) * π * I * 2⁻¹ = -π / 2 * I := by
          push_cast
          ring
        rw [this, exp_neg_pi_div_two_mul_I]
        push_cast
        ring
    rw [add_mul, Complex.exp_add, h1, h3]
  rw [← hexp]
  refine ((hl.mul_const _).cexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (cpow_def_of_ne_zero (fun h0 : x = 0 ↦ hs (h0 ▸ hx)) _).symm

private lemma mul_exp_neg_cpow_inv_two_mem {ζ : ℂ} (hζ : ‖ζ‖ = 1) (x : ℂ) :
    ζ * cexp (-x ^ (2⁻¹ : ℂ)) ∈ closedBall (0 : ℂ) 1 \ {0} := by
  refine ⟨mem_closedBall_zero_iff.2 ?_, mul_ne_zero ?_ (exp_ne_zero _)⟩
  · rw [norm_mul, hζ, one_mul, norm_exp, neg_re]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (re_cpow_inv_two_nonneg x))
  · exact norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)

/-- If `F` is even near the point `ζ` of the circle, `x ↦ F (ζ e^{-√x})` is continuous at the
points of the negative axis: the limits from the two sides agree. -/
private lemma continuousAt_comp_exp_neg_cpow_of_neg {F : ℂ → ℂ}
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {x₀ : ℂ}
    (hre' : x₀.re < 0) (him : x₀.im = 0) (heven : F (ζ * cis √‖x₀‖) = F (ζ * cis (-√‖x₀‖))) :
    ContinuousAt (fun x ↦ F (ζ * cexp (-x ^ (2⁻¹ : ℂ)))) x₀ := by
  set q : ℂ → ℂ := fun x ↦ x ^ (2⁻¹ : ℂ)
  set Λ : ℂ → ℂ := fun x ↦ F (ζ * cexp (-q x))
  have hx00 : x₀ ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hre'
  set a := √‖x₀‖ with ha
  have hval : ∀ ε : ℝ, ζ * cexp (-(a * (ε * I))) = ζ * cis (-(ε * a)) := fun ε ↦ by
    rw [cis]
    push_cast
    ring_nf
  have hmemc : ∀ b : ℝ, ζ * cis b ∈ closedBall (0 : ℂ) 1 \ {0} := fun b ↦
    mem_closedBall_sdiff_of_norm_eq_one
      (by rw [norm_mul, hζ, one_mul]; exact norm_exp_ofReal_mul_I b)
  -- the limit from a side of the negative axis
  have hside : ∀ (s : Set ℂ) (ε : ℝ), ε = 1 ∨ ε = -1 → (0 : ℂ) ∉ s →
      Tendsto log (𝓝[s] x₀) (𝓝 ((Real.log ‖x₀‖ : ℂ) + ε * π * I)) →
      Tendsto Λ (𝓝[s] x₀) (𝓝 (F (ζ * cis (-(ε * a))))) := by
    intro s ε hε hs hl
    have hq := tendsto_cpow_inv_two_of_log hx00 hs hε hl
    rw [← ha] at hq
    have h1 : Tendsto (fun x ↦ ζ * cexp (-q x)) (𝓝[s] x₀)
        (𝓝[closedBall 0 1 \ {0}] (ζ * cis (-(ε * a)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x ↦
        mul_exp_neg_cpow_inv_two_mem hζ x⟩
      rw [← hval]
      exact (hq.neg.cexp).const_mul ζ
    exact (hcont _ (hmemc _)).tendsto.comp h1
  have hΛx₀ : Λ x₀ = F (ζ * cis (-a)) := by
    have h1 : q x₀ = a * ((1 : ℝ) * I) := by
      have h2 : Tendsto q (𝓝[{x₀}] x₀) (𝓝 (a * ((1 : ℝ) * I))) := by
        refine tendsto_cpow_inv_two_of_log hx00 (by simpa using Ne.symm hx00) (Or.inl rfl) ?_
        have h3 : log x₀ = (Real.log ‖x₀‖ : ℂ) + ((1 : ℝ) : ℂ) * π * I := by
          rw [Complex.log, arg_eq_pi_iff.2 ⟨hre', him⟩, Complex.ofReal_one, one_mul]
        rw [nhdsWithin_singleton, ← h3]
        exact tendsto_pure_nhds log x₀
      rw [nhdsWithin_singleton] at h2
      exact tendsto_nhds_unique (tendsto_pure_nhds q x₀) h2
    change F (ζ * cexp (-q x₀)) = _
    rw [h1, hval, one_mul]
  have h1 : Tendsto Λ (𝓝[{z | 0 ≤ z.im} ∩ {0}ᶜ] x₀) (𝓝 (Λ x₀)) := by
    rw [hΛx₀, show -a = -(1 * a) by rw [one_mul]]
    refine hside _ 1 (Or.inl rfl) (fun h0 ↦ h0.2 rfl) ?_
    rw [Complex.ofReal_one, one_mul]
    exact (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre' him).mono_left
      (nhdsWithin_mono _ inter_subset_left)
  have h2 : Tendsto Λ (𝓝[{z | z.im < 0}] x₀) (𝓝 (Λ x₀)) := by
    rw [hΛx₀, ← heven, show a = -(-1 * a) by ring]
    refine hside _ (-1) (Or.inr rfl) (fun h0 ↦ by simp at h0) ?_
    have e : (Real.log ‖x₀‖ : ℂ) + ((-1 : ℝ) : ℂ) * π * I = Real.log ‖x₀‖ - π * I := by
      push_cast
      ring
    rw [e]
    exact tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre' him
  have h3 : 𝓝[{z : ℂ | 0 ≤ z.im} ∩ {0}ᶜ] x₀ = 𝓝[{z | 0 ≤ z.im}] x₀ :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx00))
  rw [h3] at h1
  have h4 : 𝓝 x₀ = 𝓝[{z : ℂ | 0 ≤ z.im}] x₀ ⊔ 𝓝[{z | z.im < 0}] x₀ := by
    rw [← nhdsWithin_union, ← nhdsWithin_univ x₀]
    congr 1
    ext z
    simp [le_or_gt]
  change ContinuousAt Λ x₀
  rw [ContinuousAt, h4]
  exact h1.sup h2

/-- If `F` is even near the point `ζ` of the circle, `x ↦ F (ζ e^{-√x})` is continuous also across
the negative axis. -/
private lemma continuousOn_comp_exp_neg_cpow {F : ℂ → ℂ}
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ : ℝ}
    (heven : ∀ a : ℝ, a ^ 2 < δ → F (ζ * cis a) = F (ζ * cis (-a))) :
    ContinuousOn (fun x ↦ F (ζ * cexp (-x ^ (2⁻¹ : ℂ)))) (ball 0 δ) := by
  intro x₀ hx₀
  by_cases hreg : 0 ≤ x₀.re ∨ x₀.im ≠ 0
  · have h1 : ContinuousAt (fun x ↦ ζ * cexp (-x ^ (2⁻¹ : ℂ))) x₀ :=
      continuousAt_const.mul
        (continuousAt_cpow_const_of_re_pos hreg (by norm_num)).neg.cexp
    exact ((hcont _ (mul_exp_neg_cpow_inv_two_mem hζ x₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1.continuousWithinAt, Eventually.of_forall fun x ↦
        mul_exp_neg_cpow_inv_two_mem hζ x⟩))
  rw [not_or, not_le, not_not] at hreg
  refine (continuousAt_comp_exp_neg_cpow_of_neg hcont hζ hreg.1 hreg.2
    (heven _ ?_)).continuousWithinAt
  rw [Real.sq_sqrt (norm_nonneg _)]
  exact mem_ball_zero_iff.1 hx₀

/-- `x ↦ F (ζ e^{-√x})` is holomorphic near `0` if it is continuous there: it is holomorphic off the
negative axis, which is removable. -/
private lemma differentiableOn_comp_exp_neg_cpow (h : IsGoluzinMap E P F c) {ζ₀ : ℂ}
    (hζ : ‖ζ₀‖ = 1) {δ : ℝ}
    (hcontΛ : ContinuousOn (fun x ↦ F (ζ₀ * cexp (-x ^ (2⁻¹ : ℂ)))) (ball 0 δ)) :
    DifferentiableOn ℂ (fun x ↦ F (ζ₀ * cexp (-x ^ (2⁻¹ : ℂ)))) (ball 0 δ) := by
  set q : ℂ → ℂ := fun x ↦ x ^ (2⁻¹ : ℂ)
  have hq2 : ∀ x, q x ^ 2 = x := fun x ↦ cpow_ofNat_inv_pow x 2
  set p : ℂ → ℂ := fun x ↦ ζ₀ * cexp (-q x) with hp
  have hpmem : ∀ x, p x ∈ closedBall (0 : ℂ) 1 \ {0} := mul_exp_neg_cpow_inv_two_mem hζ
  set Λ : ℂ → ℂ := fun x ↦ F (p x)
  -- holomorphy outside the slit
  set T : Set ℂ := {x | x.im = 0 ∧ x.re ≤ 0}
  have hTsub : T ⊆ range (AffineMap.lineMap (k := ℝ) (0 : ℂ) 1) := by
    intro x hx
    refine ⟨x.re, ?_⟩
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add, Complex.real_smul, mul_one]
    exact Complex.ext (by simp) (by simp [hx.1])
  have hdiff : DifferentiableOn ℂ Λ (ball 0 δ \ T) := by
    intro x hx
    have hslit : x ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra hc
      rw [not_or, not_lt, not_not] at hc
      exact hx.2 ⟨hc.2, hc.1⟩
    have hre : 0 < (q x).re := by
      refine lt_of_le_of_ne (re_cpow_inv_two_nonneg x) fun h0 ↦ ?_
      change 0 = (q x).re at h0
      have h1 : x = -(((q x).im ^ 2 : ℝ) : ℂ) := by
        have h2 : q x = (q x).im * I := by
          conv_lhs => rw [← re_add_im (q x), ← h0]
          rw [Complex.ofReal_zero, zero_add]
        conv_lhs => rw [← hq2 x, h2]
        rw [mul_pow, I_sq]
        push_cast
        ring
      have h3 : x.im = 0 := by
        rw [h1, neg_im, Complex.ofReal_im, neg_zero]
      have h4 : x.re ≤ 0 := by
        rw [h1, neg_re, Complex.ofReal_re]
        exact neg_nonpos.2 (sq_nonneg _)
      exact hx.2 ⟨h3, h4⟩
    have hpD : p x ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨mem_ball_zero_iff.2 ?_, (hpmem x).2⟩
      rw [hp, norm_mul, hζ, one_mul, norm_exp, neg_re]
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hre)
    have hFd : DifferentiableAt ℂ F (p x) := h.toIsExteriorMap.differentiableOn.differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hpD)
    have hqd : DifferentiableAt ℂ q x := differentiableAt_id.cpow_const hslit
    exact (hFd.comp x ((hqd.neg.cexp).const_mul ζ₀)).differentiableWithinAt
  exact TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap
      hTsub isOpen_ball hcontΛ hdiff

/-- If `F` is even near a point of the circle, only one arc ends at its value there. -/
theorem localOrder_eq_one_of_even (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {ζ₀ : ℂ} (hζ : ‖ζ₀‖ = 1)
    (heven : ∀ᶠ t in 𝓝 (0 : ℝ), F (ζ₀ * cis t) = F (ζ₀ * cis (-t))) :
    localOrder E P (F ζ₀) = 1 := by
  set w := F ζ₀ with hw
  have hζmem := mem_closedBall_sdiff_of_norm_eq_one hζ
  have hζ0 : ζ₀ ≠ 0 := hζmem.2
  obtain ⟨S, hS, hS0, hSo, hSd⟩ := exists_localCoordinate E h.monic.ne_zero w
  obtain ⟨r, hr, hrS⟩ := h.exists_radius_eq_log_sq hcont hζ hw.symm hS hS0 hSo hSd
  -- the square root with nonnegative real part
  set q : ℂ → ℂ := fun x ↦ x ^ (2⁻¹ : ℂ) with hq
  have hq2 : ∀ x, q x ^ 2 = x := fun x ↦ cpow_ofNat_inv_pow x 2
  set p : ℂ → ℂ := fun x ↦ ζ₀ * cexp (-q x) with hp
  have hpmem : ∀ x, p x ∈ closedBall (0 : ℂ) 1 \ {0} := mul_exp_neg_cpow_inv_two_mem hζ
  set Λ : ℂ → ℂ := fun x ↦ F (p x) with hΛ
  have hq0 : q 0 = 0 := by simp [hq]
  have hΛ0 : Λ 0 = w := by
    have : p 0 = ζ₀ := by simp [hp, hq0]
    exact congrArg F this
  -- choose the disc
  obtain ⟨δ, hδ, hδP⟩ : ∃ δ > 0, (∀ x ∈ ball (0 : ℂ) δ, p x ∈ ball ζ₀ r ∧ ‖q x‖ < 1) ∧
      ∀ a : ℝ, a ^ 2 < δ → F (ζ₀ * cis a) = F (ζ₀ * cis (-a)) := by
    obtain ⟨η, hη, hηF⟩ := Metric.eventually_nhds_iff_ball.1 heven
    have hqlim : Tendsto q (𝓝 0) (𝓝 0) := tendsto_cpow_inv_two_zero
    have hplim : Tendsto p (𝓝 0) (𝓝 ζ₀) := by
      have := (hqlim.neg.cexp).const_mul ζ₀
      simpa [hp] using this
    have h1 : ∀ᶠ x in 𝓝 (0 : ℂ), p x ∈ ball ζ₀ r ∧ ‖q x‖ < 1 := by
      refine (hplim.eventually_mem (ball_mem_nhds ζ₀ hr)).and ?_
      have := hqlim.norm
      rw [norm_zero] at this
      exact this.eventually_mem (Iio_mem_nhds one_pos)
    obtain ⟨δ₁, hδ₁, hδ₁P⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨min δ₁ (η ^ 2), lt_min hδ₁ (by positivity),
      fun x hx ↦ hδ₁P x (ball_subset_ball (min_le_left _ _) hx), fun a ha ↦ hηF a ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact abs_lt_of_sq_lt_sq (ha.trans_le (min_le_right _ _)) hη.le
  have hΛd : DifferentiableOn ℂ Λ (ball 0 δ) :=
    h.differentiableOn_comp_exp_neg_cpow hζ (continuousOn_comp_exp_neg_cpow hcont hζ hδP.2)
  -- `S ∘ Λ` is the identity
  have hSΛ : ∀ x ∈ ball (0 : ℂ) δ, S (Λ x) = x := by
    intro x hx
    have h1 := hδP.1 x hx
    rw [hΛ, hrS (p x) (hpmem x).1 h1.1]
    have h2 : |(q x).im| < 1 := (abs_im_le_norm _).trans_lt h1.2
    rw [abs_lt] at h2
    have hπ := Real.pi_gt_three
    have h3 : p x / ζ₀ = cexp (-q x) := mul_div_cancel_left₀ _ hζ0
    rw [h3, log_exp (by rw [neg_im]; linarith [h2.2]) (by rw [neg_im]; linarith [h2.1]), neg_sq,
      hq2]
  have hΛ' := (hΛd.differentiableAt (ball_mem_nhds 0 hδ)).hasDerivAt
  have hS' : HasDerivAt S (deriv S w) (Λ 0) := hΛ0.symm ▸ hS.differentiableAt.hasDerivAt
  have hcomp := hS'.comp (0 : ℂ) hΛ'
  have hid : HasDerivAt (S ∘ Λ) 1 0 := by
    refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with x hx
    exact hSΛ x hx
  have h1 := hcomp.unique hid
  have hSd0 : deriv S w ≠ 0 := left_ne_zero_of_mul (h1.trans_ne one_ne_zero)
  have h2 := hS.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hSd0
  simp only [hS0, sub_zero] at h2
  rw [hSo] at h2
  exact_mod_cast h2

end IsGoluzinMap

end PolyaTchebotarev
