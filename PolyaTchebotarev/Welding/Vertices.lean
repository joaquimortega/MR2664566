/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Crossing
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Continuity at the cut points

The solution of the linear problem extends continuously to the cut points: a length-area argument
with the short images of the circular arcs centred at the cut points.

See `blueprint/M04_Vertices.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `F` has a simple pole at the origin, is continuous up to the circle and even with respect to the
involution of `P`. (An exterior welding before one knows that it is injective.) -/
structure IsGluedMap {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (c : ℂ) : Prop where
  hasSimplePole : HasSimplePole F c
  continuousOn : ContinuousOn F (closedBall 0 1 \ {0})
  glue : ∀ k, ∀ θ ∈ P.arc k, F (cis (P.refl k θ)) = F (cis θ)

/-- A compact set and its frontier have the same projection on the lines, here along a
direction `e` in which the coordinate `f` is constant. -/
private lemma image_subset_image_frontier {A : Set ℂ} (hA : IsCompact A) {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {e : ℂ} (hfe : ∀ (z : ℂ) (t : ℝ), f (z + t * e) = f z)
    (hge : ∀ (z : ℂ) (t : ℝ), g (z + t * e) = g z + t) : f '' A ⊆ f '' frontier A := by
  rintro _ ⟨x, hx, rfl⟩
  have hK : IsCompact (A ∩ {z | f z = f x}) := hA.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨m, ⟨hmA, hmx⟩, hmax⟩ := hK.exists_isMaxOn ⟨x, hx, rfl⟩ hg.continuousOn
  refine ⟨m, ⟨subset_closure hmA, fun hint ↦ ?_⟩, hmx⟩
  have hc : Tendsto (fun t : ℝ ↦ m + t * e) (𝓝[>] 0) (𝓝 m) := by
    have h : Continuous fun t : ℝ ↦ m + t * e := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htA, ht0⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hint)).and
    self_mem_nhdsWithin).exists
  have hmem : m + t * e ∈ A ∩ {z | f z = f x} := ⟨htA, (hfe m t).trans hmx⟩
  have h1 := isMaxOn_iff.1 hmax _ hmem
  rw [hge] at h1
  exact not_le.2 (show (0 : ℝ) < t from ht0) (by linarith)

private lemma image_re_subset_frontier {A : Set ℂ} (hA : IsCompact A) :
    re '' A ⊆ re '' frontier A :=
  image_subset_image_frontier hA continuous_re continuous_im (e := I)
    (fun z t ↦ by simp) (fun z t ↦ by simp)

private lemma image_im_subset_frontier {A : Set ℂ} (hA : IsCompact A) :
    im '' A ⊆ im '' frontier A :=
  image_subset_image_frontier hA continuous_im continuous_re (e := 1)
    (fun z t ↦ by simp) (fun z t ↦ by simp)

/-- A compact subset of the plane with finite frontier is finite. -/
lemma finite_of_finite_frontier {A : Set ℂ} (hA : IsCompact A) (h : (frontier A).Finite) :
    A.Finite := by
  have hinj : Function.Injective fun z : ℂ ↦ (z.re, z.im) := fun _ _ h ↦
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine (((h.image re).prod (h.image im)).preimage hinj.injOn).subset fun x hx ↦ ?_
  exact ⟨image_re_subset_frontier hA (mem_image_of_mem _ hx),
    image_im_subset_frontier hA (mem_image_of_mem _ hx)⟩

/-- **Projection lemma.** If the frontier of a compact set `A` is covered by finitely many sets `S
i` of diameter at most `d i`, every connected subset of `A` has diameter at most `2 ∑ d i`: each
line that meets `A` meets its frontier. -/
lemma dist_le_of_frontier_subset {A C : Set ℂ} (hA : IsCompact A) (hC : IsPreconnected C)
    (hCA : C ⊆ A) {ι : Type*} [Fintype ι] {S : ι → Set ℂ} {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y ≤ d i) (h : frontier A ⊆ ⋃ i, S i) {x y : ℂ}
    (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ 2 * ∑ i, d i := by
  have key : ∀ f : ℂ → ℝ, Continuous f → LipschitzWith 1 f → f '' A ⊆ f '' frontier A →
      |f x - f y| ≤ ∑ i, d i := by
    intro f hf hlip hfr
    have h1 : uIcc (f x) (f y) ⊆ ⋃ i, f '' S i := by
      refine ((hC.image f hf.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem f hx)
        (mem_image_of_mem f hy)).trans ((image_mono hCA).trans (hfr.trans ?_))
      rw [← image_iUnion]
      exact image_mono h
    have h2 : ∀ i, volume (f '' S i) ≤ ENNReal.ofReal (d i) := by
      intro i
      refine (Real.volume_le_diam _).trans (ediam_le ?_)
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((hlip.dist_le_mul u v).trans ?_)
      simpa using hS i u hu v hv
    have h3 := (measure_mono (μ := volume) h1).trans
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h2 i))
    rw [Real.volume_interval, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hd i),
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hd i), abs_sub_comm] at h3
    exact h3
  have hre := key re continuous_re (LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_re_le_norm (u - v)) (image_re_subset_frontier hA)
  have him := key im continuous_im (LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_im_le_norm (u - v)) (image_im_subset_frontier hA)
  have := norm_le_abs_re_add_abs_im (x - y)
  rw [dist_eq_norm]
  rw [sub_re, sub_im] at this
  linarith

/-! ### The energy of the regular part -/

/-- The derivative of `∑ a_m z^m` in the disc, when `a` is bounded. -/
private lemma hasDerivAt_powerSeries {a : ℕ → ℂ} {B : ℝ} (hB : ∀ m, ‖a m‖ ≤ B) {z : ℂ}
    (hz : ‖z‖ < 1) : HasDerivAt (fun y ↦ ∑' m, a m * y ^ m)
      (∑' i : ℕ, a (i + 1) * (i + 1) * z ^ i) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hu : Summable fun m : ℕ ↦ B * (m * r ^ (m - 1)) := by
    refine Summable.mul_left B ((summable_nat_add_iff 1).1 ?_)
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := r) (by rwa [Real.norm_of_nonneg hr0.le])).add (summable_geometric_of_lt_one hr0.le hr1)
    refine h1.congr fun n ↦ ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hbound : ∀ (m : ℕ), ∀ y ∈ ball (0 : ℂ) r,
      ‖a m * (m * y ^ (m - 1))‖ ≤ B * (m * r ^ (m - 1)) := by
    intro m y hy
    rw [mem_ball_zero_iff] at hy
    rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast]
    gcongr
    exact hB m
  have hzm : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 hzr
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y ↦ a m * y ^ m)
    (g' := fun m y ↦ a m * (m * y ^ (m - 1))) hu isOpen_ball (convex_ball _ _).isPreconnected
    (fun m y _ ↦ (hasDerivAt_pow m y).const_mul _) hbound (mem_ball_self hr0)
    (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      rw [zero_pow (by simpa using hm), mul_zero]) hzm
  refine h.congr_deriv ?_
  have hs : Summable fun m : ℕ ↦ a m * (m * z ^ (m - 1)) :=
    Summable.of_norm_bounded hu fun m ↦ hbound m z hzm
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, mul_assoc]

/-- The square integral of a polynomial over the circle of radius `ρ`. -/
private lemma integral_norm_sq_sum_circle (b : ℕ → ℂ) (N : ℕ) (ρ : ℝ) :
    ∫ θ in -π..π, ‖∑ i ∈ Finset.range N, b i * circleMap 0 ρ θ ^ i‖ ^ 2
      = 2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i) := by
  set q : ℂ[X] := ∑ i ∈ Finset.range N, Polynomial.C (b i * ρ ^ i) * Polynomial.X ^ i with hq
  have hcoeff : ∀ j, q.coeff j = if j < N then b j * ρ ^ j else 0 := by
    intro j
    simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, Finset.mem_range]
  have heval : ∀ θ : ℝ, q.eval (circleMap 0 1 θ)
      = ∑ i ∈ Finset.range N, b i * circleMap 0 ρ θ ^ i := by
    intro θ
    simp only [hq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, circleMap_zero, Complex.ofReal_one, one_mul,
      mul_pow, mul_assoc]
  have hsum : ∑ i ∈ q.support, ‖q.coeff i‖ ^ 2
      = ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * |ρ| ^ (2 * i) := by
    rw [Finset.sum_subset (s₂ := Finset.range N)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hcoeff, if_pos (Finset.mem_range.1 hj), norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      ring
    · intro j hj
      rw [Polynomial.mem_support_iff, hcoeff] at hj
      exact Finset.mem_range.2 (by_contra fun h ↦ hj (if_neg h))
    · intro j _ hj
      rw [Polynomial.notMem_support_iff.1 hj, norm_zero, zero_pow two_ne_zero]
  have hper : Function.Periodic (fun θ ↦ ‖q.eval (circleMap 0 1 θ)‖ ^ 2) (2 * π) := by
    intro θ
    simp only [periodic_circleMap 0 1 θ]
  have h := q.sum_sq_norm_coeff_eq_circleAverage
  rw [hsum, Real.circleAverage] at h
  have h' := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h'
  simp_rw [← heval]
  rw [h', show ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i)
      = ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * |ρ| ^ (2 * i) by
    simp only [pow_mul, sq_abs], h, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- The square integral of a polynomial over the unit disc. -/
private lemma lintegral_sq_sum_disc (b : ℕ → ℂ) (N : ℕ) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2
      = ENNReal.ofReal (π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 / (i + 1)) := by
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    fun z ↦ ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2 with hg
  have hcont : Continuous fun z : ℂ ↦ ∑ i ∈ Finset.range N, b i * z ^ i := by fun_prop
  have hgm : Measurable g := (hcont.enorm.measurable.pow_const 2).indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball, ← hg,
    ← TauCeti.lintegral_circleLIntegral_eq_lintegral hgm 0]
  set S : ℝ → ℝ := fun ρ ↦ ρ * (2 * π * ∑ i ∈ Finset.range N, ‖b i‖ ^ 2 * ρ ^ (2 * i)) with hS
  have hin : ∀ ρ ∈ Ioi (0 : ℝ), TauCeti.circleLIntegral g 0 ρ
      = (Ioo (0 : ℝ) 1).indicator (fun ρ ↦ ENNReal.ofReal (S ρ)) ρ := by
    intro ρ (hρ : 0 < ρ)
    have hnorm : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := by
      intro θ
      rw [norm_circleMap_zero, abs_of_pos hρ]
    rw [TauCeti.circleLIntegral_def]
    by_cases h1 : ρ < 1
    · rw [indicator_of_mem (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨hρ, h1⟩), hS,
        ENNReal.ofReal_mul hρ.le]
      congr 1
      rw [← integral_norm_sq_sum_circle, intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun θ ↦ ?_
        have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hnorm]
        rw [hg, indicator_of_mem hmem, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · exact ((hcont.comp (continuous_circleMap 0 ρ)).norm.pow 2).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      · exact ae_of_all _ fun θ ↦ sq_nonneg _
    · rw [indicator_of_notMem (show ρ ∉ Ioo (0 : ℝ) 1 from fun h ↦ h1 h.2)]
      have : ∀ θ, g (circleMap 0 ρ θ) = 0 := by
        intro θ
        refine indicator_of_notMem ?_ _
        rwa [mem_ball_zero_iff, hnorm]
      simp only [this, lintegral_zero, mul_zero]
  have hScont : Continuous S := by fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi hin, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self, ← ofReal_integral_eq_lintegral_ofReal
    (hScont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  swap
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have := hρ.1.le
    simp only [hS, Pi.zero_apply]
    positivity
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h1 : ∀ ρ : ℝ, S ρ
      = ∑ i ∈ Finset.range N, 2 * π * ‖b i‖ ^ 2 * ρ ^ (2 * i + 1) := by
    intro ρ
    simp only [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum
    fun i _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [one_pow, zero_pow (by omega), sub_zero]
  field_simp
  ring

/-- The derivative of `∑ a_m z^m` is square integrable in the disc when `∑ m |a_m|² < ∞`. -/
private lemma lintegral_sq_deriv_ne_top {a : ℕ → ℂ} {B : ℝ} (hB : ∀ m, ‖a m‖ ≤ B)
    (hsum : Summable fun m : ℕ ↦ m * ‖a m‖ ^ 2) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2 ≠ ∞ := by
  set b : ℕ → ℂ := fun i ↦ a (i + 1) * (i + 1) with hb
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun N ↦ ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2)
      atTop (𝓝 (‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2)) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [(hasDerivAt_powerSeries hB hz).deriv]
    have hs : Summable fun i ↦ b i * z ^ i := by
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := ‖z‖) (by rwa [norm_norm])).add (summable_geometric_of_lt_one (norm_nonneg z) hz)
      refine Summable.of_norm_bounded (h1.mul_left B) fun i ↦ ?_
      have : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
      rw [hb, norm_mul, norm_mul, norm_pow, this, pow_one, mul_assoc, add_one_mul]
      gcongr
      exact hB _
    exact ((ENNReal.continuous_pow 2).tendsto _).comp hs.hasSum.tendsto_sum_nat.enorm
  have hbound : ∀ N, ∫⁻ z in ball (0 : ℂ) 1, ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2
      ≤ ENNReal.ofReal (π * ∑' m : ℕ, m * ‖a m‖ ^ 2) := by
    intro N
    rw [lintegral_sq_sum_disc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
    have h1 : ∀ i : ℕ, ‖b i‖ ^ 2 / (i + 1) = ((i + 1 : ℕ) : ℝ) * ‖a (i + 1)‖ ^ 2 := by
      intro i
      have : ‖(i : ℂ) + 1‖ = i + 1 := by
        rw [← Nat.cast_add_one, RCLike.norm_natCast, Nat.cast_add_one]
      have : (i : ℝ) + 1 ≠ 0 := by positivity
      simp only [norm_mul, Nat.cast_add_one, *]
      field_simp
    simp_rw [h1]
    have h2 := Finset.sum_range_succ' (fun m : ℕ ↦ (m : ℝ) * ‖a m‖ ^ 2) N
    have h3 := hsum.sum_le_tsum (Finset.range (N + 1)) fun m _ ↦ by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero] at h2
    exact h2 ▸ h3
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := π * ∑' m : ℕ, m * ‖a m‖ ^ 2)) ?_
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖deriv (fun y ↦ ∑' m, a m * y ^ m) z‖ₑ ^ 2
      = ∫⁻ z in ball (0 : ℂ) 1,
          liminf (fun N ↦ ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2) atTop :=
        setLIntegral_congr_fun measurableSet_ball fun z hz ↦ (hlim z hz).liminf_eq.symm
    _ ≤ liminf (fun N ↦ ∫⁻ z in ball (0 : ℂ) 1,
          ‖∑ i ∈ Finset.range N, b i * z ^ i‖ₑ ^ 2) atTop :=
        lintegral_liminf_le fun N ↦ (Continuous.enorm (by fun_prop)).measurable.pow_const 2
    _ ≤ ENNReal.ofReal (π * ∑' m : ℕ, m * ‖a m‖ ^ 2) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- **Existence of the glued map.** -/
theorem exists_isGluedMap {n : ℕ} (P : NestedPartition n) : ∃ F, IsGluedMap P F 1 := by
  sorry


end PolyaTchebotarev
