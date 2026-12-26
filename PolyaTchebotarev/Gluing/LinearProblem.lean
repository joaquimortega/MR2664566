/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.CompositionOperator
public import PolyaTchebotarev.Welding.Energy

/-!
# The linear problem for a bi-Lipschitz involution of the circle

Let `σ` be the lift of a bi-Lipschitz involution of the circle that reverses the orientation. The
composition with `σ` is a bounded involution `C` of the space `H^{1/2}` of the circle that changes
the sign of the form `∑ n û(n) conj(v̂(n))` (`IsFold.exists_compOperator`). So the space
`V = {u | u ∘ σ = u}` is its own orthogonal for this form. This gives:

* `IsFold.exists_hasPolarCoeff`: for each `z₀` in the disc there is a function
  `1 / (z - z₀) + ∑ a_m z^m` with finite Dirichlet integral and with boundary values in `V`;
* `IsFold.coeff_eq_zero`: a holomorphic function with this property is constant;
* `IsFold.tendsto_pairing`: the boundary term in the maximum principle tends to `0`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal InnerProductSpace

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {σ : ℝ → ℝ} {L : ℝ≥0}

/-! ### Fourier series -/

local instance : Fact ((0 : ℝ) < 2 * π) := ⟨Real.two_pi_pos⟩

/-- A periodic function of `L²` whose Fourier coefficients of nonzero index vanish is constant. -/
private lemma ae_eq_const_of_circleCoeff {u : ℝ → ℂ} (hp : Function.Periodic u (2 * π))
    (hu : MemLp u 2 (volume.restrict (Ioc 0 (2 * π))))
    (h0 : ∀ n : ℤ, n ≠ 0 → circleCoeff u n = 0) : ∀ᵐ θ, u θ = circleCoeff u 0 := by
  have hc : MemLp (fun _ : ℝ ↦ circleCoeff u 0) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    memLp_const _
  have h : (fun θ ↦ u θ - circleCoeff u 0) =ᵐ[volume.restrict (Ioc 0 (2 * π))] 0 := by
    refine ae_eq_zero_of_circleCoeff (hu.sub hc) fun n ↦ ?_
    rw [circleCoeff_sub (intervalIntegrable_of_memLp_turn hu)
      (intervalIntegrable_of_memLp_turn hc), circleCoeff_const]
    split_ifs with hn
    · rw [hn, sub_self]
    · rw [sub_zero, h0 n hn]
  refine ae_of_ae_turn (fun θ ↦ by simp only [hp θ]) ?_
  filter_upwards [h] with θ hθ
  exact sub_eq_zero.1 hθ

/-! ### The space of the invariant sequences -/

/-- `J` is symmetric. -/
private lemma inner_halfSign (a b : HalfSeq) : ⟪halfSign a, b⟫_ℂ = ⟪a, halfSign b⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [halfSign_apply, RCLike.inner_apply, map_mul, map_intCast]
  ring

/-- `J² = 1` on the sequences with `a 0 = 0`. -/
private lemma halfSign_halfSign {a : HalfSeq} (ha : a 0 = 0) : halfSign (halfSign a) = a := by
  have e (b : HalfSeq) : halfSign b = signOp b := lp.ext (funext (halfSign_apply b))
  rw [e, e, signOp_signOp ha]

/-- The abstract solution of the linear problem: `ε = J p + x` on the negative indices. -/
private lemma exists_invariant_eq_neg {C : HalfSeq →L[ℂ] HalfSeq} (h0 : ∀ a, C a 0 = 0)
    (h2 : ∀ a, a 0 = 0 → C (C a) = a)
    (hiso : ∀ a b, ⟪halfSign (C a), C b⟫_ℂ = -⟪halfSign a, b⟫_ℂ) (ε : HalfSeq) (hε : ε 0 = 0) :
    ∃ x : HalfSeq, x 0 = 0 ∧ C x = x ∧ ∀ n < 0, x n = ε n := by
  set e : HalfSeq →L[ℂ] ℂ := innerSL ℂ (lp.single 2 (0 : ℤ) (1 : ℂ) : HalfSeq) with he
  have hev : ∀ a : HalfSeq, e a = a 0 := fun a ↦ by
    rw [he, innerSL_apply_apply, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  set N : Submodule ℂ HalfSeq := e.ker ⊓ (e.ker ⊓ (C - .id ℂ HalfSeq).ker).comap
    halfSign.toLinearMap with hN
  have hmem : ∀ a, a ∈ N ↔ a 0 = 0 ∧ halfSign a 0 = 0 ∧ C (halfSign a) = halfSign a := by
    intro a
    rw [hN]
    change e a = 0 ∧ e (halfSign a) = 0 ∧ C (halfSign a) - halfSign a = 0 ↔ _
    rw [hev, hev, sub_eq_zero]
  have hcl : IsClosed (N : Set HalfSeq) :=
    e.isClosed_ker.inter <| IsClosed.preimage halfSign.continuous <|
      e.isClosed_ker.inter (C - .id ℂ HalfSeq).isClosed_ker
  have : CompleteSpace N := hcl.completeSpace_coe
  obtain ⟨p, hp, u, hu, hpu⟩ := N.exists_add_mem_mem_orthogonal ε
  rw [hmem] at hp
  have hsum : ∀ n, ε n = p n + u n := fun n ↦ by rw [hpu, lp.coeFn_add, Pi.add_apply]
  have hu0 : u 0 = 0 := by
    have := hsum 0
    rw [hε, hp.1, zero_add] at this
    exact this.symm
  have hself : ∀ y : HalfSeq, y 0 = 0 → ⟪y, halfSign (u - C u)⟫_ℂ = 0 := by
    intro y hy
    set s := y + C y with hs
    have hs0 : s 0 = 0 := by rw [hs, lp.coeFn_add, Pi.add_apply, hy, h0, add_zero]
    have hCs : C s = s := by rw [hs, map_add, h2 y hy, add_comm]
    have hsN : halfSign s ∈ N := by
      rw [hmem, halfSign_halfSign hs0]
      exact ⟨by rw [halfSign_apply, hs0, mul_zero], hs0, hCs⟩
    have h1 : ⟪halfSign s, u⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hsN hu
    have h3 : ⟪halfSign (C y), u⟫_ℂ = -⟪halfSign y, C u⟫_ℂ := by
      conv_lhs => rw [← h2 u hu0]
      rw [hiso]
    rw [hs, map_add, inner_add_left, h3, ← sub_eq_add_neg, ← inner_sub_right, inner_halfSign]
      at h1
    exact h1
  have hCu : C u = u := by
    have hd0 : (u - C u) 0 = 0 := by rw [lp.coeFn_sub, Pi.sub_apply, hu0, h0, sub_zero]
    have h1 := hself (halfSign (u - C u)) (by rw [halfSign_apply, hd0, mul_zero])
    rw [inner_self_eq_zero] at h1
    have h3 := halfSign_halfSign hd0
    rw [h1, map_zero] at h3
    exact (sub_eq_zero.1 h3.symm).symm
  refine ⟨u - halfSign p, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [lp.coeFn_sub, Pi.sub_apply, hu0, hp.2.1, sub_zero]
  · rw [map_sub, hCu, hp.2.2]
  · rw [lp.coeFn_sub, Pi.sub_apply, halfSign_apply, Int.sign_eq_neg_one_of_neg hn, hsum]
    push_cast
    ring

/-- The sequence of the pole: `|n|^{1/2} z₀^{-n-1}` for `n < 0`. -/
private lemma exists_poleSeq {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ∃ ε : HalfSeq, ε 0 = 0 ∧ ∀ k : ℕ, ε (-(k + 1)) = (√(k + 1) : ℝ) * z₀ ^ k := by
  set f : ℤ → ℂ := fun n ↦ if n < 0 then (√|(n : ℝ)| : ℝ) * z₀ ^ (-n - 1).toNat else 0 with hf
  have hneg : ∀ k : ℕ, f (-(k + 1)) = (√(k + 1) : ℝ) * z₀ ^ k := by
    intro k
    have h1 : (-(-((k : ℤ) + 1)) - 1).toNat = k := by lia
    have h2 := abs_neg_natCast_add_one k
    have h3 : -((k : ℤ) + 1) < 0 := by lia
    simp only [hf, h3, ↓reduceIte, h1, h2]
  have hm : Memℓp f 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine summable_zero.congr fun n ↦ ?_
      have : ¬ ((n : ℤ) < 0) := by lia
      simp only [hf, this, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    · have hr : ‖‖z₀‖ ^ 2‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_lt_one₀ (norm_nonneg _) hz₀ two_ne_zero
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_norm_lt_one hr)
      refine h1.congr fun k ↦ ?_
      rw [hneg, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity), norm_pow]
      ring
  refine ⟨⟨f, hm⟩, ?_, hneg⟩
  change f 0 = 0
  simp [hf]

/-- The invariance of the coefficients gives the invariance of the function. -/
private lemma ae_invariant_of_coeff (h : IsFold σ L) {u : ℝ → ℂ}
    (hp : Function.Periodic u (2 * π)) (hu : MemLp u 2 (volume.restrict (Ioc 0 (2 * π))))
    (hc : ∀ n : ℤ, n ≠ 0 → circleCoeff (u ∘ σ) n = circleCoeff u n) :
    ∀ᵐ θ, u (σ θ) = u θ := by
  have hu' := h.memLp_comp hp hu
  set d : ℝ → ℂ := fun θ ↦ u (σ θ) - u θ with hd
  have hdp : Function.Periodic d (2 * π) := fun θ ↦ by
    have := h.periodic_comp hp θ
    simp only [Function.comp_apply] at this
    simp only [hd, this, hp θ]
  have hd0 : ∀ n : ℤ, n ≠ 0 → circleCoeff d n = 0 := by
    intro n hn
    rw [hd, circleCoeff_sub (intervalIntegrable_of_memLp_turn hu')
      (intervalIntegrable_of_memLp_turn hu), ← Function.comp_def u σ, hc n hn, sub_self]
  have hae := ae_eq_const_of_circleCoeff hdp (hu'.sub hu) hd0
  set κ := circleCoeff d 0
  have hκ : κ = 0 := by
    have h1 := h.ae_comp hae
    obtain ⟨θ, h2, h3⟩ := (hae.and h1).exists
    simp only [hd, h.involutive] at h2 h3
    have : κ + κ = 0 := by
      nth_rewrite 1 [← h2]
      rw [← h3]
      ring
    exact add_self_eq_zero.1 this
  filter_upwards [hae] with θ hθ
  rw [hκ] at hθ
  exact sub_eq_zero.1 hθ

/-- The sequence of a function invariant under `σ` is fixed by the composition operator. -/
private lemma eq_of_ae_invariant {C : HalfSeq →L[ℂ] HalfSeq} (h0 : ∀ a, C a 0 = 0)
    (hC : ∀ (u : ℝ → ℂ) (a : HalfSeq), Function.Periodic u (2 * π) →
      MemLp u 2 (volume.restrict (Ioc 0 (2 * π))) →
      (∀ n : ℤ, n ≠ 0 → a n = (√|(n : ℝ)| : ℝ) * circleCoeff u n) →
      ∀ n : ℤ, n ≠ 0 → C a n = (√|(n : ℝ)| : ℝ) * circleCoeff (u ∘ σ) n)
    {w : ℝ → ℂ} {x : HalfSeq} (hp : Function.Periodic w (2 * π))
    (hw : MemLp w 2 (volume.restrict (Ioc 0 (2 * π))))
    (hx : ∀ n : ℤ, x n = (√|(n : ℝ)| : ℝ) * circleCoeff w n)
    (hσ : ∀ᵐ θ, w (σ θ) = w θ) : C x = x := by
  refine lp.ext (funext fun n ↦ ?_)
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn, h0, hx]
    simp
  have e : circleCoeff (w ∘ σ) n = circleCoeff w n := by
    rw [circleCoeff, circleCoeff]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hσ] with θ hθ _
    rw [Function.comp_apply, hθ]
  rw [hC w x hp hw (fun m _ ↦ hx m) n hn, e, hx]

/-- The sequence `|n|^{1/2} ŵ(n)` of a function with finite Dirichlet integral. -/
private lemma exists_seq {w : ℝ → ℂ}
    (hs : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖circleCoeff w n‖ ^ 2) :
    ∃ x : HalfSeq, ∀ n : ℤ, x n = (√|(n : ℝ)| : ℝ) * circleCoeff w n := by
  have hm : Memℓp (fun n : ℤ ↦ ((√|(n : ℝ)| : ℝ) : ℂ) * circleCoeff w n) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine hs.congr fun n ↦ ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (abs_nonneg _)]
  exact ⟨⟨_, hm⟩, fun _ ↦ rfl⟩

/-! ### The boundary term -/

/-- A bounded sequence of `ℓ²` whose coordinates tend to `0` tends weakly to `0`. -/
private lemma tendsto_inner_of_coord {d : ℕ → HalfSeq} {B : ℝ} (hB : ∀ j, ‖d j‖ ≤ B)
    (hd : ∀ n, Tendsto (fun j ↦ d j n) atTop (𝓝 0)) (z : HalfSeq) :
    Tendsto (fun j ↦ ⟪d j, z⟫_ℂ) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hz : HasSum (fun n ↦ lp.single 2 n (z n)) z := lp.hasSum_single ENNReal.ofNat_ne_top z
  have hδ : (0 : ℝ) < ε / (2 * (B + 1)) := by positivity
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 hz _ hδ).exists
  set z' := ∑ n ∈ s, lp.single 2 n (z n)
  have h1 : Tendsto (fun j ↦ ⟪d j, z'⟫_ℂ) atTop (𝓝 0) := by
    have e : ∀ j, ⟪d j, z'⟫_ℂ = ∑ n ∈ s, ⟪d j n, z n⟫_ℂ := fun j ↦ by
      simp only [z', inner_sum, lp.inner_single_right]
    simp only [e]
    rw [← Finset.sum_const_zero (s := s)]
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    have := (hd n).inner (𝕜 := ℂ) (tendsto_const_nhds (x := z n))
    rwa [inner_zero_left] at this
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)] with j hj
  rw [dist_zero_right] at hj ⊢
  have h2 : ‖⟪d j, z - z'⟫_ℂ‖ ≤ B * (ε / (2 * (B + 1))) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hB j) ?_ (norm_nonneg _) hB0)
    rw [← dist_eq_norm, dist_comm]
    exact hs.le
  have h3 : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h4 : ⟪d j, z⟫_ℂ = ⟪d j, z'⟫_ℂ + ⟪d j, z - z'⟫_ℂ := by
    rw [← inner_add_right, add_sub_cancel]
  rw [h4]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Absolute convergence of the two series of `ζ F'(ζ)` on a circle around the pole. -/
private lemma summable_norm_mul_deriv {z₀ : ℂ} {a : ℕ → ℂ}
    (ha : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) {ρ : ℝ} (hρ0 : ‖z₀‖ < ρ) (hρ1 : ρ < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) * ‖a m‖ * ρ ^ m) ∧
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖z₀‖ ^ k / ρ ^ (k + 1)) := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hρ0
  constructor
  · have hr : ‖ρ ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ hρ.le hρ1 two_ne_zero
    have h1 := (ha.add (summable_pow_mul_geometric_of_norm_lt_one 1 hr)).div_const 2
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) h1
    rw [pow_one, ← pow_mul, mul_comm 2 m, pow_mul]
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖a m‖ (ρ ^ m)) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  · have hq : ‖‖z₀‖ / ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_lt_one hρ]
      exact hρ0
    have h1 := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
      (summable_geometric_of_norm_lt_one hq)).mul_left ρ⁻¹
    refine h1.congr fun k ↦ ?_
    rw [pow_one, div_pow, pow_succ]
    field_simp

/-- The Fourier series of `ζ F'(ζ)`, for `F = polarMap z₀ a`. -/
private lemma hasSum_mul_deriv_polarMap {z₀ : ℂ} {w : ℝ → ℂ} {a : ℕ → ℂ}
    (hw : HasPolarCoeff w z₀ a) (ha : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) {ζ : ℂ}
    (hζ0 : ‖z₀‖ < ‖ζ‖) (hζ1 : ‖ζ‖ < 1) :
    HasSum (fun n : ℤ ↦ n * circleCoeff w n * ζ ^ n) (ζ * deriv (polarMap z₀ a) ζ) := by
  have hζ : ζ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hζ0)
  have hsub : ζ - z₀ ≠ 0 := sub_ne_zero.2 fun h ↦ by
    rw [h] at hζ0
    exact lt_irrefl _ hζ0
  obtain ⟨B, hB⟩ := exists_norm_le_of_summable_mul_sq ha
  set D := ∑' i : ℕ, a (i + 1) * (i + 1) * ζ ^ i with hD
  have hder : HasDerivAt (polarMap z₀ a) (-1 / (ζ - z₀) ^ 2 + D) ζ :=
    (((hasDerivAt_id ζ).sub_const z₀).inv hsub).add (hasDerivAt_powerSeries hB hζ1)
  have hS := summable_norm_mul_deriv ha hζ0 hζ1
  have hnat : HasSum (fun m : ℕ ↦ (m : ℂ) * a m * ζ ^ m) (ζ * D) := by
    have h1 : Summable fun m : ℕ ↦ (m : ℂ) * a m * ζ ^ m := by
      refine Summable.of_norm (hS.1.congr fun m ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    convert h1.hasSum using 1
    rw [h1.tsum_eq_zero_add, hD, ← tsum_mul_left, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ]
    push_cast
    ring
  have hneg : HasSum (fun k : ℕ ↦ -((k : ℂ) + 1) * z₀ ^ k / ζ ^ (k + 1))
      (ζ * (-1 / (ζ - z₀) ^ 2)) := by
    have hq : ‖z₀ / ζ‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hζ)]
      exact hζ0
    have h1 := ((hasSum_coe_mul_geometric_of_norm_lt_one hq).add
      (hasSum_geometric_of_norm_lt_one hq)).mul_left (-ζ⁻¹)
    have _h2 : 1 - z₀ / ζ ≠ 0 := by
      rw [one_sub_div hζ]
      exact div_ne_zero hsub hζ
    convert h1 using 1
    · funext k
      rw [div_pow, pow_succ]
      field_simp
    · field_simp
      ring
  rw [hder.deriv, mul_add, add_comm]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · refine hnat.congr_fun fun m ↦ ?_
    rw [hw.coeff_nat, zpow_natCast, Int.cast_natCast]
  · refine hneg.congr_fun fun k ↦ ?_
    have e : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hw.coeff_neg, e, zpow_neg, zpow_natCast, div_eq_mul_inv]
    push_cast
    ring

/-- The boundary term as a series of Fourier coefficients. -/
private lemma integral_eq_tsum_circleCoeff {z₀ : ℂ} {w : ℝ → ℂ} {a : ℕ → ℂ}
    (hw : HasPolarCoeff w z₀ a) (ha : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) {Ψ : ℝ → ℝ}
    (hΨ : Continuous Ψ) {ρ : ℝ} (hρ0 : ‖z₀‖ < ρ) (hρ1 : ρ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, (Ψ θ : ℂ) * (ρ * cis θ * deriv (polarMap z₀ a) (ρ * cis θ)) =
      2 * π * ∑' n : ℤ, n * circleCoeff w n * (ρ : ℂ) ^ n *
        (starRingEnd ℂ) (circleCoeff (fun θ ↦ Ψ θ) n) := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hρ0
  have hnorm : ∀ θ : ℝ, ‖(ρ : ℂ) * cis θ‖ = ρ := norm_ofReal_mul_cis hρ.le
  set c : ℤ → ℂ := fun n ↦ n * circleCoeff w n * (ρ : ℂ) ^ n with hc
  have hc1 : Summable fun n ↦ ‖c n‖ := by
    have hS := summable_norm_mul_deriv ha hρ0 hρ1
    refine Summable.of_nat_of_neg_add_one (hS.1.congr fun m ↦ ?_) (hS.2.congr fun k ↦ ?_)
    · simp only [hc, hw.coeff_nat, zpow_natCast, Int.cast_natCast, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    · have e : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have h1 : ‖(((-((k : ℤ) + 1)) : ℤ) : ℂ)‖ = k + 1 := by
        rw [Complex.norm_intCast]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
      simp only [hc, hw.coeff_neg, norm_mul, h1]
      rw [e, zpow_neg, zpow_natCast, norm_pow, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, div_eq_mul_inv]
  set f : ℤ → ℝ → ℂ := fun n θ ↦ (Ψ θ : ℂ) * (c n * cis (n * θ)) with hf
  have hfn : ∀ n θ, ‖f n θ‖ = ‖c n‖ * ‖Ψ θ‖ := fun n θ ↦ by
    rw [hf]
    simp only [norm_mul, cis, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    ring
  have h1 : HasSum (fun n ↦ ∫ θ in (0 : ℝ)..2 * π, f n θ)
      (∫ θ in (0 : ℝ)..2 * π, (Ψ θ : ℂ) * (ρ * cis θ * deriv (polarMap z₀ a) (ρ * cis θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ ↦ ‖c n‖ * ‖Ψ θ‖) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · have : Continuous (f n) := by rw [hf]; unfold cis; fun_prop
      exact this.aestronglyMeasurable
    · exact Eventually.of_forall fun θ _ ↦ (hfn n θ).le
    · exact Eventually.of_forall fun θ _ ↦ hc1.mul_right _
    · simp only [tsum_mul_right]
      exact (continuous_const.mul hΨ.norm).intervalIntegrable _ _
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have h2 := hasSum_mul_deriv_polarMap hw ha (ζ := ρ * cis θ)
        (by rwa [hnorm]) (by rwa [hnorm])
      refine (h2.mul_left (Ψ θ : ℂ)).congr_fun fun n ↦ ?_
      have e : cis (n * θ) = cis θ ^ n := by
        rw [cis, cis, ← Complex.exp_intCast_mul]
        push_cast
        ring_nf
      rw [hf]
      simp only [hc, mul_zpow, e]
      ring
  have h3 : ∀ n : ℤ, ∫ θ in (0 : ℝ)..2 * π, f n θ =
      2 * π * (c n * (starRingEnd ℂ) (circleCoeff (fun θ ↦ Ψ θ) n)) := by
    intro n
    have h4 : (starRingEnd ℂ) (circleCoeff (fun θ ↦ Ψ θ) n)
        = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (Ψ θ : ℂ) * cis (n * θ) := by
      rw [conj_circleCoeff_ofReal, circleCoeff]
      simp only [Int.cast_neg, neg_mul, neg_neg]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [h4, mul_left_comm (c n), ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hπ), one_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [hf]
    ring
  rw [← h1.tsum_eq]
  simp_rw [h3]
  rw [tsum_mul_left]

/-- A dominating sequence for `ρ^n x_n`, uniform for `ρ` near `1`. -/
private lemma exists_dominating {z₀ : ℂ} {w : ℝ → ℂ} {a : ℕ → ℂ} (hw : HasPolarCoeff w z₀ a)
    {x : HalfSeq} (hx : ∀ n : ℤ, x n = (√|(n : ℝ)| : ℝ) * circleCoeff w n) {r : ℝ}
    (hr0 : ‖z₀‖ < r) :
    ∃ g : ℤ → ℝ, Summable (fun n ↦ g n ^ 2) ∧ (∀ n, 0 ≤ g n) ∧
      ∀ ρ : ℝ, r ≤ ρ → ρ ≤ 1 → ∀ n : ℤ, ‖(ρ : ℂ) ^ n * x n‖ ≤ g n := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hr0
  set q := ‖z₀‖ / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rwa [hq, div_lt_one hr]
  set g : ℤ → ℝ := fun n ↦ if 0 ≤ n then ‖x n‖ else √|(n : ℝ)| * q ^ (-n - 1).toNat / r with hg
  have hgneg : ∀ k : ℕ, g (-(k + 1)) = √(k + 1) * q ^ k / r := by
    intro k
    have h1 : (-(-((k : ℤ) + 1)) - 1).toNat = k := by lia
    have h2 := abs_neg_natCast_add_one k
    have h3 : ¬ 0 ≤ -((k : ℤ) + 1) := by lia
    simp only [hg, h3, ↓reduceIte, h1, h2]
  have hx2 : Summable fun n : ℤ ↦ ‖x n‖ ^ 2 := by
    have := (lp.memℓp x).summable (p := 2) (by norm_num)
    simpa using this
  refine ⟨g, Summable.of_nat_of_neg_add_one ?_ ?_, fun n ↦ ?_, fun ρ hrρ hρ1 n ↦ ?_⟩
  · refine (hx2.comp_injective Nat.cast_injective).congr fun m ↦ ?_
    simp only [Function.comp_apply, hg, Int.natCast_nonneg, ↓reduceIte]
  · have hq2 : ‖q ^ 2‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ hq0 hq1 two_ne_zero
    have h1 := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq2).add
      (summable_geometric_of_norm_lt_one hq2)).div_const (r ^ 2)
    refine h1.congr fun k ↦ ?_
    rw [hgneg, hq, div_pow (√_ * _), mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · simp only [hg]
    split_ifs
    · exact norm_nonneg _
    · positivity
  have hρ : 0 < ρ := hr.trans_le hrρ
  rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k + 1) := ⟨(-n - 1).toNat, by lia⟩
    have e : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 := abs_neg_natCast_add_one k
    rw [hgneg, hx, hw.coeff_neg, norm_mul, h2, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), e, zpow_neg, zpow_natCast]
    calc (ρ ^ (k + 1))⁻¹ * (√(k + 1) * ‖z₀‖ ^ k)
        ≤ (r ^ (k + 1))⁻¹ * (√(k + 1) * ‖z₀‖ ^ k) := by gcongr
      _ = √(k + 1) * q ^ k / r := by
        rw [hq, div_pow, pow_succ]
        field_simp
  · have hgn : g n = ‖x n‖ := by simp only [hg, hn, ↓reduceIte]
    rw [hgn]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast]
    exact pow_le_one₀ hρ.le hρ1

/-- `x^ρ = (ρ^n x_n)` tends to `x` in `ℓ²` when `ρ → 1`. -/
private lemma exists_scaled {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {w : ℝ → ℂ} {a : ℕ → ℂ}
    (hw : HasPolarCoeff w z₀ a) {x : HalfSeq}
    (hx : ∀ n : ℤ, x n = (√|(n : ℝ)| : ℝ) * circleCoeff w n) {ρ : ℕ → ℝ}
    (hρ : ∀ j, ‖z₀‖ < ρ j ∧ ρ j < 1) (hρ1 : Tendsto ρ atTop (𝓝 1)) :
    ∃ X : ℕ → HalfSeq, (∀ j n, X j n = (ρ j : ℂ) ^ n * x n) ∧ Tendsto X atTop (𝓝 x) := by
  have hm : ∀ j, Memℓp (fun n : ℤ ↦ (ρ j : ℂ) ^ n * x n) 2 := by
    intro j
    obtain ⟨g, hg, -, hle⟩ := exists_dominating hw hx (hρ j).1
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine hg.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hle _ le_rfl (hρ j).2.le n) 2
  set X : ℕ → HalfSeq := fun j ↦ ⟨_, hm j⟩
  refine ⟨X, fun _ _ ↦ rfl, ?_⟩
  obtain ⟨r, hr0, hr1⟩ := exists_between hz₀
  obtain ⟨g, hg, -, hle⟩ := exists_dominating hw hx hr0
  have h1 : Tendsto (fun j ↦ ∑' n, ‖(X j - x) n‖ ^ 2) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ 4 * g n ^ 2)
      (hg.mul_left 4) (fun n ↦ ?_) ?_
    · have h2 : Tendsto (fun j ↦ (ρ j : ℂ) ^ n * x n - x n) atTop (𝓝 0) := by
        have h3 := ((continuous_ofReal.tendsto 1).comp hρ1).zpow₀ n (Or.inl (by simp))
        rw [ofReal_one, one_zpow] at h3
        simpa using (h3.mul_const (x n)).sub_const (x n)
      have h7 := h2.norm.pow 2
      rw [norm_zero, zero_pow two_ne_zero] at h7
      simpa only [X, lp.coeFn_sub, Pi.sub_apply] using h7
    · filter_upwards [hρ1.eventually (eventually_ge_nhds hr1)] with j hj n
      have h3 := hle _ hj (hρ j).2.le n
      have h4 : ‖x n‖ ≤ g n := by simpa using hle 1 hr1.le le_rfl n
      have h5 : ‖(X j - x) n‖ ≤ 2 * g n := by
        rw [lp.coeFn_sub, Pi.sub_apply, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add h3 h4)
      rw [Real.norm_of_nonneg (by positivity)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans_eq (by ring)
  rw [tsum_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h6 : ∀ j, ‖X j - x‖ = √(∑' n, ‖(X j - x) n‖ ^ 2) := fun j ↦ by
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (X j - x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [h6]
  simpa using h1.sqrt

/-- The sequences `|n|^{1/2} Ψ̂(n)`. -/
private lemma exists_bounded_seq {u : ℝ → ℂ} {M : ℝ}
    (hM : ∀ s : Finset ℤ, ∑ n ∈ s, |(n : ℝ)| * ‖circleCoeff u n‖ ^ 2 ≤ M) :
    ∃ y : HalfSeq, (∀ n : ℤ, y n = (√|(n : ℝ)| : ℝ) * circleCoeff u n) ∧ ‖y‖ ≤ √M := by
  have hM0 : 0 ≤ M := by simpa using hM ∅
  have e : ∀ n : ℤ, ‖((√|(n : ℝ)| : ℝ) : ℂ) * circleCoeff u n‖ ^ 2
      = |(n : ℝ)| * ‖circleCoeff u n‖ ^ 2 := fun n ↦ by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (abs_nonneg _)]
  obtain ⟨y, hy⟩ := exists_seq (w := u) (summable_of_sum_le (fun n ↦ by positivity) hM)
  refine ⟨y, hy, lp.norm_le_of_forall_sum_le (by norm_num) (Real.sqrt_nonneg _) fun s ↦ ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hy, e, Real.sq_sqrt hM0]
  exact hM s

/-- `u_j - u_j ∘ σ → 0` in `L²` if `u_j → v` in `L²` and `v` is invariant under `σ`. -/
private lemma tendsto_lintegral_sub_comp (h : IsFold σ L) {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ j, Continuous (u j)) (hup : ∀ j, Function.Periodic (u j) (2 * π))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 (2 * π)))) (hvp : Function.Periodic v (2 * π))
    (hvσ : ∀ᵐ θ, v (σ θ) = v θ)
    (hlim : Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖u j θ - v θ‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖u j θ - u j (σ θ)‖ₑ ^ 2) atTop (𝓝 0) := by
  have h1 : ∀ j, ∫⁻ θ in Ioc 0 (2 * π), ‖u j θ - u j (σ θ)‖ₑ ^ 2
      ≤ 2 * (1 + L) * ∫⁻ θ in Ioc 0 (2 * π), ‖u j θ - v θ‖ₑ ^ 2 := by
    intro j
    set d : ℝ → ℝ := fun θ ↦ u j θ - v θ with hd
    have hdm : AEStronglyMeasurable d (volume.restrict (Ioc 0 (2 * π))) :=
      (hu j).aestronglyMeasurable.sub hv.aestronglyMeasurable
    have hdp : Function.Periodic d (2 * π) := fun θ ↦ by simp only [hd, hup j θ, hvp θ]
    have h2 : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)),
        ‖u j θ - u j (σ θ)‖ₑ ^ 2 ≤ 2 * (‖d θ‖ₑ ^ 2 + ‖d (σ θ)‖ₑ ^ 2) := by
      filter_upwards [ae_restrict_of_ae hvσ] with θ hθ
      have e : u j θ - u j (σ θ) = d θ - d (σ θ) := by
        simp only [hd, hθ]
        ring
      rw [e]
      exact (pow_le_pow_left (eNorm_sub_le (a := d θ) (b := d (σ θ))) 2).trans
        (ennreal_add_sq_le _ _)
    have hm : AEMeasurable (fun θ ↦ ‖d θ‖ₑ ^ 2) (volume.restrict (Ioc 0 (2 * π))) :=
      hdm.eNorm.pow_const 2
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left' hm, mul_assoc,
      add_mul, one_mul]
    exact mul_le_mul_right (add_le_add le_rfl (h.lintegral_eNorm_sq_comp_le hdp hdm)) _
  have h5 := ENNReal.Tendsto.const_mul (a := 2 * (1 + (L : ℝ≥0∞))) hlim
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)))
  rw [mul_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le) h1

/-- Convergence to `0` in `L²` implies convergence to `0` of each Fourier coefficient. -/
private lemma tendsto_circleCoeff_zero {d : ℕ → ℝ → ℂ}
    (hd : ∀ j, AEStronglyMeasurable (d j) (volume.restrict (Ioc 0 (2 * π))))
    (hlim : Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖d j θ‖ₑ ^ 2) atTop (𝓝 0)) (n : ℤ) :
    Tendsto (fun j ↦ circleCoeff (d j) n) atTop (𝓝 0) := by
  set μ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h1 : Tendsto (fun j ↦ eLpNorm (d j) 2 μ) atTop (𝓝 0) := by
    have e : ∀ j, eLpNorm (d j) 2 μ = (∫⁻ θ in Ioc 0 (2 * π), ‖d j θ‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
      intro j
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hd j)]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← hμ]
    simp_rw [e]
    have := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this.comp hlim
  have h2 : Tendsto (fun j ↦ eLpNorm (d j) 1 μ) atTop (𝓝 0) := by
    set c : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hc
    have hct : c ≠ ∞ := by
      rw [hc]
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have h3 := ENNReal.Tendsto.mul_const h1 (Or.inr hct)
    rw [zero_mul] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
      fun j ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (hd j)
  have h4 : Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖d j θ * cis (-(n * θ))‖ₑ) atTop (𝓝 0) := by
    refine h2.congr fun j ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hd j)]
    refine lintegral_congr fun θ ↦ ?_
    rw [eNorm_mul, cis, ← ofReal_norm (exp _), norm_exp_ofReal_mul_I, ENNReal.ofReal_one, mul_one]
  have h5 : Tendsto (fun j ↦ ∫ θ in Ioc 0 (2 * π), d j θ * cis (-(n * θ))) atTop (𝓝 0) := by
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
      fun j ↦ eNorm_integral_le_lintegral_eNorm _
  have h6 := h5.const_mul (2 * π : ℂ)⁻¹
  rw [mul_zero] at h6
  refine h6.congr fun j ↦ ?_
  rw [circleCoeff, intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- The boundary term is the inner product of `|n|^{1/2} Ψ̂(n)` and `J x^ρ`. -/
private lemma integral_eq_inner {z₀ : ℂ} {w : ℝ → ℂ} {a : ℕ → ℂ} (hw : HasPolarCoeff w z₀ a)
    (ha : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) {ρ : ℝ}
    (hρ0 : ‖z₀‖ < ρ) (hρ1 : ρ < 1) {x y X : HalfSeq}
    (hx : ∀ n : ℤ, x n = (√|(n : ℝ)| : ℝ) * circleCoeff w n)
    (hy : ∀ n : ℤ, y n = (√|(n : ℝ)| : ℝ) * circleCoeff (fun θ ↦ Ψ θ) n)
    (hX : ∀ n : ℤ, X n = (ρ : ℂ) ^ n * x n) :
    ∫ θ in (0 : ℝ)..2 * π, (Ψ θ : ℂ) * (ρ * cis θ * deriv (polarMap z₀ a) (ρ * cis θ))
      = 2 * π * ⟪y, halfSign X⟫_ℂ := by
  rw [integral_eq_tsum_circleCoeff hw ha hΨ hρ0 hρ1, lp.inner_eq_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have h1 : ((√|(n : ℝ)| : ℝ) : ℂ) * (√|(n : ℝ)| : ℝ) * (n.sign : ℂ) = n := by
    have h2 : (n.sign : ℂ) * |(n : ℝ)| = n := by
      rw [← Int.cast_abs, ofReal_intCast, ← Int.cast_mul, Int.sign_mul_abs]
    rw [← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), mul_comm, h2]
  rw [RCLike.inner_apply, halfSign_apply, hX, hx, hy, map_mul, conj_ofReal]
  linear_combination (-(circleCoeff w n * (ρ : ℂ) ^ n *
    (starRingEnd ℂ) (circleCoeff (fun θ ↦ Ψ θ) n))) * h1

/-- The coordinates of `y_j - C y_j` tend to `0`. -/
private lemma tendsto_sub_comp_coord (h : IsFold σ L) {C : HalfSeq →L[ℂ] HalfSeq}
    (h0 : ∀ a, C a 0 = 0)
    (hC : ∀ (u : ℝ → ℂ) (a : HalfSeq), Function.Periodic u (2 * π) →
      MemLp u 2 (volume.restrict (Ioc 0 (2 * π))) →
      (∀ n : ℤ, n ≠ 0 → a n = (√|(n : ℝ)| : ℝ) * circleCoeff u n) →
      ∀ n : ℤ, n ≠ 0 → C a n = (√|(n : ℝ)| : ℝ) * circleCoeff (u ∘ σ) n)
    {Ψ : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (hΨc : ∀ j, Continuous (Ψ j))
    (hΨp : ∀ j, Function.Periodic (Ψ j) (2 * π))
    (hv : MemLp v 2 (volume.restrict (Ioc 0 (2 * π)))) (hvp : Function.Periodic v (2 * π))
    (hvσ : ∀ᵐ θ, v (σ θ) = v θ)
    (hlim : Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖Ψ j θ - v θ‖ₑ ^ 2) atTop (𝓝 0))
    (y : ℕ → HalfSeq)
    (hy : ∀ j, ∀ n : ℤ, y j n = (√|(n : ℝ)| : ℝ) * circleCoeff (fun θ ↦ Ψ j θ) n) (n : ℤ) :
    Tendsto (fun j ↦ (y j - C (y j)) n) atTop (𝓝 0) := by
  rcases eq_or_ne n 0 with hn | hn
  · refine tendsto_const_nhds.congr fun j ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, hn, h0, hy]
    simp
  set u : ℕ → ℝ → ℂ := fun j θ ↦ (Ψ j θ : ℂ) with hu
  have huc : ∀ j, Continuous (u j) := fun j ↦ continuous_ofReal.comp (hΨc j)
  have hup : ∀ j, Function.Periodic (u j) (2 * π) := fun j θ ↦ by simp only [hu, hΨp j θ]
  have huL : ∀ j, MemLp (u j) 2 (volume.restrict (Ioc 0 (2 * π))) := fun j ↦
    memLp_turn_of_continuous (huc j)
  have h6 : Tendsto (fun j ↦ circleCoeff (fun θ ↦ u j θ - u j (σ θ)) n) atTop (𝓝 0) := by
    refine tendsto_circleCoeff_zero (fun j ↦ ?_) ?_ n
    · exact ((huc j).sub ((huc j).comp h.continuous)).aestronglyMeasurable
    · have h7 := tendsto_lintegral_sub_comp h hΨc hΨp hv hvp hvσ hlim
      refine h7.congr fun j ↦ lintegral_congr fun θ ↦ ?_
      simp only [hu, ← ofReal_sub, ← ofReal_norm, Complex.norm_real]
  have h8 := h6.const_mul ((√|(n : ℝ)| : ℝ) : ℂ)
  rw [mul_zero] at h8
  refine h8.congr fun j ↦ ?_
  have h9 : circleCoeff (fun θ ↦ u j θ - u j (σ θ)) n
      = circleCoeff (u j) n - circleCoeff (u j ∘ σ) n :=
    circleCoeff_sub ((huc j).intervalIntegrable _ _)
      (((huc j).comp h.continuous).intervalIntegrable _ _) n
  rw [lp.coeFn_sub, Pi.sub_apply, hC (u j) (y j) (hup j) (huL j) (fun m _ ↦ hy j m) n hn, hy,
    h9, mul_sub]

/-- For each `z₀` in the disc there is a function `1 / (z - z₀) + ∑ a_m z^m`, with finite Dirichlet
integral near the circle, whose boundary values are invariant under `σ`. -/
theorem IsFold.exists_hasPolarCoeff (h : IsFold σ L) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ∃ (w : ℝ → ℂ) (a : ℕ → ℂ), HasPolarCoeff w z₀ a ∧ (Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) ∧
      ∀ᵐ θ, w (σ θ) = w θ := by
  obtain ⟨C, h0, h2, hiso, hC⟩ := h.exists_compOperator
  obtain ⟨ε, hε0, hε⟩ := exists_poleSeq hz₀
  obtain ⟨x, hx0, hCx, hneg⟩ := exists_invariant_eq_neg h0 h2 hiso ε hε0
  obtain ⟨w, hp, hw, hc, hxw⟩ : ∃ w : ℝ → ℂ, Function.Periodic w (2 * π) ∧
      MemLp w 2 (volume.restrict (Ioc 0 (2 * π))) ∧
      (∀ n : ℤ, circleCoeff w n = ((√|(n : ℝ)|)⁻¹ : ℝ) * x n) ∧
      ∀ n : ℤ, x n = (√|(n : ℝ)| : ℝ) * circleCoeff w n := by
    refine ⟨halfFun x, periodic_halfFun x, memLp_halfFun x, circleCoeff_halfFun x, fun n ↦ ?_⟩
    rw [circleCoeff_halfFun]
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn, hx0]
    · rw [← mul_assoc, mul_comm _ (weight n), weight_mul_sqrt hn, one_mul]
  refine ⟨w, fun m ↦ circleCoeff w m, ⟨hp, hw, fun _ ↦ rfl, fun k ↦ ?_⟩, ?_, ?_⟩
  · have h1 : x (-(k + 1)) = (√(k + 1) : ℝ) * z₀ ^ k := by rw [hneg _ (by lia), hε]
    have h3 := abs_neg_natCast_add_one k
    have h4 : (√((k : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [hc, h1, h3, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ h4, ofReal_one, one_mul]
  · have hs : Summable fun n : ℤ ↦ ‖x n‖ ^ 2 := by
      have := (lp.memℓp x).summable (p := 2) (by norm_num)
      simpa using this
    refine (hs.comp_injective Nat.cast_injective).congr fun m ↦ ?_
    rw [Function.comp_apply, hxw, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _),
      Int.cast_natCast, Nat.abs_cast]
  · refine ae_invariant_of_coeff h hp hw fun n hn ↦ ?_
    have h1 := hC w x hp hw (fun m _ ↦ hxw m) n hn
    rw [hCx, hxw] at h1
    refine (mul_left_cancel₀ ?_ h1).symm
    exact ofReal_ne_zero.2 (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 hn))).ne'

/-- A function without negative Fourier coefficients, with finite Dirichlet integral and invariant
under `σ` is constant. -/
theorem IsFold.coeff_eq_zero (h : IsFold σ L) {w : ℝ → ℂ} {a : ℕ → ℂ}
    (hp : Function.Periodic w (2 * π)) (hw : MemLp w 2 (volume.restrict (Ioc 0 (2 * π))))
    (hnat : ∀ m : ℕ, circleCoeff w m = a m) (hneg : ∀ n : ℕ, circleCoeff w (-(n + 1)) = 0)
    (ha : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) (hσ : ∀ᵐ θ, w (σ θ) = w θ) :
    ∀ m : ℕ, 0 < m → a m = 0 := by
  obtain ⟨C, h0, -, hiso, hC⟩ := h.exists_compOperator
  have hs : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖circleCoeff w n‖ ^ 2 := by
    refine Summable.of_nat_of_neg_add_one (ha.congr fun m ↦ ?_) (summable_zero.congr fun m ↦ ?_)
    · rw [hnat, Int.cast_natCast, Nat.abs_cast]
    · rw [hneg, norm_zero, zero_pow two_ne_zero, mul_zero]
  obtain ⟨x, hx⟩ := exists_seq hs
  have hCx := eq_of_ae_invariant h0 hC hp hw hx hσ
  have hJx : halfSign x = x := by
    refine lp.ext (funext fun n ↦ ?_)
    rw [halfSign_apply]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k + 1) := ⟨(-n - 1).toNat, by lia⟩
      rw [hx, hneg, mul_zero, mul_zero]
    · rw [hn, hx]
      simp
    · rw [Int.sign_eq_one_of_pos hn, Int.cast_one, one_mul]
  have hx0 : x = 0 := by
    have h1 := hiso x x
    rw [hCx, hJx, eq_neg_iff_add_eq_zero, add_self_eq_zero, inner_self_eq_zero] at h1
    exact h1
  intro m hm
  have h1 := hx m
  rw [hx0, hnat] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_left (ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne')
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast hm

/-- Let `F = polarMap z₀ a` have boundary values invariant under `σ`. If `Ψ_j` is bounded in
`H^{1/2}` and tends in `L²` to a function invariant under `σ`, and `ρ_j → 1`, then
`∫ Ψ_j(θ) ρ_j e^{iθ} F'(ρ_j e^{iθ}) dθ → 0`. -/
theorem IsFold.tendsto_pairing (h : IsFold σ L) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {w : ℝ → ℂ} {a : ℕ → ℂ}
    (hw : HasPolarCoeff w z₀ a) (ha : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2)
    (hσ : ∀ᵐ θ, w (σ θ) = w θ) {Ψ : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {ρ : ℕ → ℝ}
    (hρ : ∀ j, ‖z₀‖ < ρ j ∧ ρ j < 1) (hρ1 : Tendsto ρ atTop (𝓝 1))
    (hΨc : ∀ j, Continuous (Ψ j)) (hΨp : ∀ j, Function.Periodic (Ψ j) (2 * π)) {M : ℝ}
    (hM : ∀ j, ∀ s : Finset ℤ, ∑ n ∈ s, |(n : ℝ)| * ‖circleCoeff (fun θ ↦ Ψ j θ) n‖ ^ 2 ≤ M)
    (hv : MemLp v 2 (volume.restrict (Ioc 0 (2 * π)))) (hvp : Function.Periodic v (2 * π))
    (hvσ : ∀ᵐ θ, v (σ θ) = v θ)
    (hlim : Tendsto (fun j ↦ ∫⁻ θ in Ioc 0 (2 * π), ‖Ψ j θ - v θ‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ θ in (0 : ℝ)..2 * π,
      Ψ j θ * (ρ j * cis θ * deriv (polarMap z₀ a) (ρ j * cis θ))) atTop (𝓝 0) := by
  obtain ⟨C, h0, -, hiso, hC⟩ := h.exists_compOperator
  have hs : Summable fun n : ℤ ↦ |(n : ℝ)| * ‖circleCoeff w n‖ ^ 2 := by
    refine Summable.of_nat_of_neg_add_one (ha.congr fun m ↦ ?_) ?_
    · rw [hw.coeff_nat, Int.cast_natCast, Nat.abs_cast]
    · have hr : ‖‖z₀‖ ^ 2‖ < 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_lt_one₀ (norm_nonneg _) hz₀ two_ne_zero
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_norm_lt_one hr)
      refine h1.congr fun k ↦ ?_
      have h2 := abs_neg_natCast_add_one k
      rw [hw.coeff_neg, h2, norm_pow]
      ring
  obtain ⟨x, hx⟩ := exists_seq hs
  have hCx := eq_of_ae_invariant h0 hC hw.periodic hw.memLp hx hσ
  obtain ⟨X, hX, hXx⟩ := exists_scaled hz₀ hw hx hρ hρ1
  choose y hy hyM using fun j ↦ exists_bounded_seq (hM j)
  have hint := fun j ↦ integral_eq_inner hw ha (hΨc j) (hρ j).1 (hρ j).2 hx (hy j) (hX j)
  -- the part that tends to `0` because `X j → x`
  have h1 : Tendsto (fun j ↦ ⟪y j, halfSign (X j - x)⟫_ℂ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j ↦ √M * ‖halfSign (X j - x)‖) atTop (𝓝 0) := by
      have h3 := (halfSign.continuous.tendsto _).comp (hXx.sub_const x)
      rw [sub_self, map_zero] at h3
      simpa using h3.norm.const_mul √M
    refine squeeze_zero_norm (fun j ↦ ?_) h2
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hyM j) (norm_nonneg _))
  -- the part that tends to `0` weakly
  have h4 : ∀ z : HalfSeq, ⟪z, halfSign x⟫_ℂ = 2⁻¹ * ⟪z - C z, halfSign x⟫_ℂ := by
    intro z
    have h5 := hiso z x
    rw [hCx, inner_halfSign, inner_halfSign] at h5
    rw [inner_sub_left, h5]
    ring
  have hbd : ∀ j, ‖y j - C (y j)‖ ≤ √M + ‖C‖ * √M := fun j ↦
    (norm_sub_le _ _).trans (add_le_add (hyM j)
      ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hyM j) (norm_nonneg _))))
  have hcoord := tendsto_sub_comp_coord h h0 hC hΨc hΨp hv hvp hvσ hlim y hy
  have h10 := (tendsto_inner_of_coord hbd hcoord (halfSign x)).const_mul (2⁻¹ : ℂ)
  rw [mul_zero] at h10
  have h11 := (h1.add (h10.congr fun j ↦ (h4 (y j)).symm)).const_mul (2 * π : ℂ)
  rw [add_zero, mul_zero] at h11
  refine h11.congr fun j ↦ ?_
  rw [hint, map_sub, inner_sub_right, sub_add_cancel]

end PolyaTchebotarev
