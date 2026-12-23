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

## Implementation notes

* The half rings `halfRing ζ r ρ` are parametrised by polar coordinates centred at `ζ`, with the
  angle scaled by `arccos (r / 2)`; this gives their connectedness and describes the crosscuts.
* The cut off weight of the length-area argument is supported in `1 / 2 < ‖z‖ < 1`.
* The finiteness of the Dirichlet integral uses Parseval for polynomials and Fatou's lemma.
* The function is first built on `gluedDomain P` (closed disc without the origin and the nodes)
  and extended to the nodes with `extendFrom`.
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
      rw [hcoeff, ite_eq_left (Finset.mem_range.1 hj), norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      ring
    · intro j hj
      rw [Polynomial.mem_support_iff, hcoeff] at hj
      exact Finset.mem_range.2 (by_contra fun h ↦ hj (ite_eq_right h))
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
  have hgm : Measurable g := (hcont.eNorm.measurable.pow_const 2).indicator measurableSet_ball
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
    exact ((ENNReal.continuous_pow 2).tendsto _).comp hs.hasSum.tendsto_sum_nat.eNorm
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
        lintegral_liminf_le fun N ↦ (Continuous.eNorm (by fun_prop)).measurable.pow_const 2
    _ ≤ ENNReal.ofReal (π * ∑' m : ℕ, m * ‖a m‖ ^ 2) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-! ### Geometry of the circle and of the half discs centred on it -/

/-- The part of the closed disc at distance between `r` and `ρ` from `ζ`. -/
private def halfRing (ζ : ℂ) (r ρ : ℝ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ r ≤ ‖z - ζ‖ ∧ ‖z - ζ‖ ≤ ρ}

private lemma isCompact_halfRing (ζ : ℂ) (r ρ : ℝ) : IsCompact (halfRing ζ r ρ) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun z hz ↦ mem_closedBall_zero_iff.2 hz.1
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))

private lemma normSq_one_sub_exp (r φ : ℝ) :
    ‖1 - (r : ℂ) * cexp (φ * I)‖ ^ 2 = 1 - 2 * r * Real.cos φ + r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, exp_ofReal_mul_I_re, ofReal_im,
    exp_ofReal_mul_I_im, zero_mul, sub_zero, sub_im, one_im, mul_im, add_zero, zero_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ

/-- Polar coordinates centred at a point of the circle: the point at distance `r` in the direction
`-ζ e^{iφ}` is in the closed disc if and only if `|φ| ≤ arccos (r / 2)`. -/
private lemma norm_sub_polar_le_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r φ : ℝ} (hr : 0 < r) (hr2 : r ≤ 2)
    (hφ : |φ| ≤ π) :
    ‖ζ * (1 - r * cexp (φ * I))‖ ≤ 1 ↔ |φ| ≤ Real.arccos (r / 2) := by
  rw [norm_mul, hζ, one_mul, ← abs_norm, ← sq_le_one_iff_abs_le_one, normSq_one_sub_exp]
  have h1 : 1 - 2 * r * Real.cos φ + r ^ 2 ≤ 1 ↔ r / 2 ≤ Real.cos |φ| := by
    rw [Real.cos_abs]
    constructor
    · intro h
      have : r * r ≤ r * (2 * Real.cos φ) := by nlinarith
      linarith [le_of_mul_le_mul_left this hr]
    · intro h
      nlinarith
  rw [h1]
  have hmem : r / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have harc : Real.cos (Real.arccos (r / 2)) = r / 2 := Real.cos_arccos hmem.1 hmem.2
  have hA : Real.arccos (r / 2) ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  conv_lhs => rw [← harc]
  exact Real.strictAntiOn_cos.le_iff_ge hA ⟨abs_nonneg _, hφ⟩

private lemma norm_polar_sub {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r φ : ℝ} (hr : 0 ≤ r) :
    ‖ζ * (1 - r * cexp (φ * I)) - ζ‖ = r := by
  rw [mul_sub, mul_one, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul, hζ,
    norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hr, one_mul, mul_one]

/-- A half ring centred at a point of the circle is connected. -/
private lemma isPreconnected_halfRing {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < 2) :
    IsPreconnected (halfRing ζ r ρ) := by
  set f : ℝ × ℝ → ℂ := fun p ↦ ζ * (1 - p.1 * cexp ((p.2 * Real.arccos (p.1 / 2) : ℝ) * I))
    with hf
  have hfc : Continuous f := by
    have : Continuous Real.arccos := Real.continuous_arccos
    fun_prop
  have h : halfRing ζ r ρ = f '' (Icc r ρ ×ˢ Icc (-1) 1) := by
    have habs : ∀ s : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1,
        |u * Real.arccos (s / 2)| ≤ Real.arccos (s / 2) := by
      intro s u hu
      rw [abs_mul, abs_of_nonneg (Real.arccos_nonneg _)]
      exact mul_le_of_le_one_left (Real.arccos_nonneg _) (abs_le.2 hu)
    ext z
    constructor
    · rintro ⟨hz1, hz2, hz3⟩
      set s := ‖z - ζ‖
      have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
      set w := 1 - z / ζ with hw
      have hwn : ‖w‖ = s := by
        rw [hw, one_sub_div hζ0, norm_div, hζ, div_one, norm_sub_rev]
      have hzw : ζ * (1 - s * cexp (w.arg * I)) = z := by
        rw [← hwn, norm_mul_exp_arg_mul_I, hw, sub_sub_cancel, mul_div_cancel₀ _ hζ0]
      have hs0 : 0 < s := hr.trans_le hz2
      have hs2 : s < 2 := hz3.trans_lt hρ
      have harg : |w.arg| ≤ Real.arccos (s / 2) :=
        (norm_sub_polar_le_iff hζ hs0 hs2.le (abs_arg_le_pi _)).1 (by rwa [hzw])
      have hA : 0 < Real.arccos (s / 2) := Real.arccos_pos.2 (by linarith)
      refine ⟨(s, w.arg / Real.arccos (s / 2)), ⟨⟨hz2, hz3⟩, abs_le.1 ?_⟩, ?_⟩
      · rw [abs_div, abs_of_pos hA]
        exact (div_le_one hA).2 harg
      · simp only [hf, div_mul_cancel₀ _ hA.ne', hzw]
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      have hs0 : 0 < s := hr.trans_le hs.1
      have hs2 : s < 2 := hs.2.trans_lt hρ
      have h1 := habs s u hu
      refine ⟨(norm_sub_polar_le_iff hζ hs0 hs2.le (h1.trans (Real.arccos_le_pi _))).2 h1, ?_⟩
      simp only [hf, norm_polar_sub hζ hs0.le]
      exact hs
  rw [h]
  exact ((convex_Icc r ρ).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _ hfc.continuousOn

/-- An arc without the point `β` stays away from `β` at least as much as its end points do. -/
private lemma min_le_norm_cis_sub {a b β t : ℝ} (hb : b < β) (ha : β < a + 2 * π)
    (ht : t ∈ Icc a b) : min ‖cis a - cis β‖ ‖cis b - cis β‖ ≤ ‖cis t - cis β‖ := by
  have key : ∀ u ∈ Icc a b, ‖cis u - cis β‖ = 2 * Real.sin ((β - u) / 2) := by
    intro u hu
    have h1 : cis u - cis β = -(cis u * (cis (β - u) - 1)) := by
      have : cis u * cis (β - u) = cis β := by
        rw [← cis_add]
        congr 1
        ring
      linear_combination this
    have h2 : cis (β - u) = cexp (I * (β - u : ℝ)) := by
      unfold cis
      rw [mul_comm]
    have h3 : 0 ≤ Real.sin ((β - u) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.1])
    rw [h1, norm_neg, norm_mul, norm_cis, one_mul, h2, norm_exp_I_mul_ofReal_sub_one,
      Real.norm_of_nonneg (by positivity)]
  have hab : a ≤ b := ht.1.trans ht.2
  rw [key a (left_mem_Icc.2 hab), key b (right_mem_Icc.2 hab), key t ht]
  have hmem : ∀ u ∈ Icc a b, (β - u) / 2 ∈ Icc 0 π := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    (hmem b (right_mem_Icc.2 hab)) (hmem a (left_mem_Icc.2 hab))
    (show (β - t) / 2 ∈ Icc ((β - b) / 2) ((β - a) / 2) from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rcases min_le_iff.1 this with h | h
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- A node close to a point of an open interval, closer than half the distances between the nodes,
is an end point of that interval. -/
private lemma node_eq_endpoint {n : ℕ} (P : NestedPartition n) {ρ₀ : ℝ}
    (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖) {j k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) (h : ‖cis θ - P.node j‖ < ρ₀) :
    P.node j = cis (P.cut k.castSucc) ∨ P.node j = cis (P.cut k.succ) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hna, hnb⟩ := hcon
  set α := P.cut k.castSucc
  set β := toIocMod Real.two_pi_pos α (P.cut j.castSucc) with hβ
  have hβmem : β ∈ Ioc α (α + 2 * π) := toIocMod_mem_Ioc _ _ _
  have hcis : cis β = P.node j := by
    rw [NestedPartition.node, cis_eq_cis_iff]
    refine ⟨-toIocDiv Real.two_pi_pos α (P.cut j.castSucc), ?_⟩
    rw [hβ, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  have hlt : β < α + 2 * π := by
    refine lt_of_le_of_ne hβmem.2 fun h' ↦ hna ?_
    rw [← hcis, h', cis_add_two_pi]
  have hgt : P.cut k.succ < β := by
    refine lt_of_le_of_ne (not_lt.1 fun h' ↦ ?_) fun h' ↦ hnb (by rw [← hcis, ← h'])
    exact P.node_ne_cis j (show β ∈ P.arc k from ⟨hβmem.1, h'⟩) hcis.symm
  have hmin := min_le_norm_cis_sub hgt hlt (Ioo_subset_Icc_self hθ)
  rw [hcis] at hmin
  have h1 : 2 * ρ₀ < ‖cis α - P.node j‖ := by
    refine hsep k j fun h' ↦ hna ?_
    rw [← h']
    rfl
  have h2 : 2 * ρ₀ < ‖cis (P.cut k.succ) - P.node j‖ := by
    obtain ⟨m, hm⟩ := P.exists_node_eq_cut k.succ
    rw [← hm]
    refine hsep m j fun h' ↦ hnb ?_
    rw [← h', hm]
  have hρ0 : 0 < ρ₀ := (norm_nonneg _).trans_lt h
  have := lt_min h1 h2
  linarith

/-- The reflection `z ↦ e^{is_k} / z` sends an end point of the interval `k` to a node. -/
private lemma exists_node_eq_div {n : ℕ} (P : NestedPartition n) {j k : Fin (2 * n)}
    (h : P.node j = cis (P.cut k.castSucc) ∨ P.node j = cis (P.cut k.succ)) :
    ∃ i, P.node i = cis (P.cut k.castSucc + P.cut (P.pair k).succ) / P.node j := by
  rcases h with h | h
  · obtain ⟨i, hi⟩ := P.exists_node_eq_cut (P.pair k).succ
    refine ⟨i, ?_⟩
    rw [hi, h, ← cis_sub, add_sub_cancel_left]
  · refine ⟨P.pair k, ?_⟩
    rw [NestedPartition.node, h, ← cis_sub]
    congr 1
    have := P.length_eq k
    linarith

/-- The radius `ρ₀`. -/
private lemma exists_separation {n : ℕ} (P : NestedPartition n) :
    ∃ ρ₀ > (0 : ℝ), ρ₀ < 1 / 4 ∧ ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖ := by
  have h : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < 1 / 4 ∧ ∀ i j, i ≠ j → 2 * ρ < ‖P.node i - P.node j‖ := by
    refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))) ?_
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    have hpos : 0 < ‖P.node i - P.node j‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (P.node_injective.ne hij))
    have : ∀ᶠ ρ : ℝ in 𝓝 0, 2 * ρ < ‖P.node i - P.node j‖ := by
      refine (continuous_const_mul (2 : ℝ)).tendsto 0 |>.eventually_lt_const ?_
      simpa using hpos
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h _ ↦ h
  obtain ⟨ρ₀, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ρ₀, h2, h1⟩

/-! ### Short crosscuts -/

/-- The diameter of the image of the circular crosscut of radius `ρ` centred at a point `ζ` of the
circle is at most its length. -/
private lemma dist_le_crosscut {F F₀ : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1 / 4) (heq : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = F₀ z)
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ F₀ z)
    (hderiv : ContinuousOn (deriv F₀) (ball 0 1 \ {0}))
    (hcont : ContinuousOn F (halfRing ζ ρ ρ)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlen : ENNReal.ofReal ρ * ∫⁻ t in Ioo (ζ.arg + π - Real.arccos (ρ / 2))
      (ζ.arg + π + Real.arccos (ρ / 2)), ‖deriv F₀ (circleMap ζ ρ t)‖ₑ ≤ L)
    {x y : ℂ} (hx : x ∈ halfRing ζ ρ ρ) (hy : y ∈ halfRing ζ ρ ρ) :
    dist (F x) (F y) ≤ L.toReal := by
  set A := Real.arccos (ρ / 2) with hA
  set m := ζ.arg + π with hm
  have hA0 : 0 < A := Real.arccos_pos.2 (by linarith)
  have hρ2 : ρ ≤ 2 := by linarith
  have hpolar : ∀ φ : ℝ, circleMap ζ ρ (m + φ) = ζ * (1 - ρ * cexp (φ * I)) := by
    intro φ
    have h1 : ζ = cexp (ζ.arg * I) := by
      have := norm_mul_exp_arg_mul_I ζ
      rw [hζ, ofReal_one, one_mul] at this
      exact this.symm
    have h2 : cexp ((m + φ : ℝ) * I) = -(ζ * cexp (φ * I)) := by
      have : ((m + φ : ℝ) : ℂ) * I = ζ.arg * I + π * I + φ * I := by
        rw [hm]
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_add, exp_pi_mul_I, ← h1]
      ring
    rw [circleMap, h2]
    ring
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = circleMap ζ ρ := ⟨_, rfl⟩
  have hcc : Continuous c := hc ▸ continuous_circleMap ζ ρ
  have hmem : ∀ t ∈ Icc (m - A) (m + A), c t ∈ halfRing ζ ρ ρ := by
    intro t ht
    have hφ : |t - m| ≤ A := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hpolar (t - m)
    rw [add_sub_cancel] at h1
    rw [hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]
      exact (norm_sub_polar_le_iff hζ hρ0 hρ2 (hφ.trans (Real.arccos_le_pi _))).2 hφ
    all_goals rw [h1, norm_polar_sub hζ hρ0.le]
  have hin : ∀ t ∈ Ioo (m - A) (m + A), c t ∈ ball (0 : ℂ) 1 \ {0} := by
    intro t ht
    have hφ : |t - m| < A := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hct := hmem t (Ioo_subset_Icc_self ht)
    refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hct.1 fun h1 ↦ ?_), fun h0 ↦ ?_⟩
    · have h2 := hpolar (t - m)
      rw [add_sub_cancel] at h2
      rw [hc, h2, norm_mul, hζ, one_mul] at h1
      have h3 := normSq_one_sub_exp ρ (t - m)
      rw [h1, one_pow] at h3
      have h4 : Real.cos |t - m| = ρ / 2 := by
        rw [Real.cos_abs]
        have : ρ * (2 * Real.cos (t - m)) = ρ * ρ := by nlinarith
        linarith [mul_left_cancel₀ hρ0.ne' this]
      have h5 : |t - m| = A := by
        rw [hA, ← h4, Real.arccos_cos (abs_nonneg _) (hφ.le.trans (Real.arccos_le_pi _))]
      exact hφ.ne h5
    · have h1 := hct.2.2
      rw [mem_singleton_iff.1 h0, zero_sub, norm_neg, hζ] at h1
      linarith
  -- two points of the arc in the open disc
  have hstep : ∀ s ∈ Ioo (m - A) (m + A), ∀ t ∈ Ioo (m - A) (m + A), s ≤ t →
      dist (F (c s)) (F (c t)) ≤ L.toReal := by
    intro s hs t ht hst
    have hsub : Icc s t ⊆ Ioo (m - A) (m + A) := Icc_subset_Ioo hs.1 ht.2
    set c' : ℝ → ℂ := fun u ↦ circleMap 0 ρ u * I with hc'
    have hd' : ∀ u ∈ uIcc s t, HasDerivAt (fun u ↦ F₀ (c u)) (deriv F₀ (c u) * c' u) u := by
      intro u hu
      rw [uIcc_of_le hst] at hu
      have h := hasDerivAt_circleMap ζ ρ u
      rw [← hc] at h
      exact (hd _ (hin u (hsub hu))).hasDerivAt.comp u h
    have hcont' : ContinuousOn (fun u ↦ deriv F₀ (c u) * c' u) (uIcc s t) := by
      rw [uIcc_of_le hst]
      refine (hderiv.comp hcc.continuousOn fun u hu ↦ hin u (hsub hu)).mul ?_
      exact ((continuous_circleMap 0 ρ).mul continuous_const).continuousOn
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hcont'.intervalIntegrable
    rw [heq _ (hin s hs), heq _ (hin t ht), dist_comm, dist_eq_norm, ← h1]
    refine ENNReal.ofReal_le_iff_le_toReal hL |>.1 (le_trans ?_ hlen)
    rw [ofReal_norm, intervalIntegral.integral_of_le hst]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hn : ∀ u, ‖deriv F₀ (c u) * c' u‖ₑ
        = ENNReal.ofReal ρ * ‖deriv F₀ (circleMap ζ ρ u)‖ₑ := by
      intro u
      rw [hc, eNorm_mul, mul_comm]
      congr 1
      rw [← ofReal_norm, hc', norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ0]
    simp_rw [hn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)) _
  have hinterior : ∀ p ∈ Ioo (m - A) (m + A) ×ˢ Ioo (m - A) (m + A),
      dist (F (c p.1)) (F (c p.2)) ≤ L.toReal := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases le_total s t with h | h
    · exact hstep s hs t ht h
    · rw [dist_comm]
      exact hstep t ht s hs h
  have hclos : ∀ p ∈ Icc (m - A) (m + A) ×ˢ Icc (m - A) (m + A),
      dist (F (c p.1)) (F (c p.2)) ≤ L.toReal := by
    intro p hp
    have hFc : ContinuousOn (fun t ↦ F (c t)) (Icc (m - A) (m + A)) :=
      hcont.comp hcc.continuousOn hmem
    have hcl : closure (Ioo (m - A) (m + A) ×ˢ Ioo (m - A) (m + A))
        = Icc (m - A) (m + A) ×ˢ Icc (m - A) (m + A) := by
      rw [closure_prod_eq, closure_Ioo (by linarith : m - A < m + A).ne]
    refine le_on_closure hinterior ?_ continuousOn_const (hcl ▸ hp)
    rw [hcl]
    exact continuous_dist.comp_continuousOn ((hFc.comp continuousOn_fst mapsTo_fst_prod).prodMk
      (hFc.comp continuousOn_snd mapsTo_snd_prod))
  -- every point of the crosscut is on the arc
  have hsurj : ∀ z ∈ halfRing ζ ρ ρ, ∃ t ∈ Icc (m - A) (m + A), c t = z := by
    rintro z ⟨hz1, hz2, hz3⟩
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
    set w := 1 - z / ζ with hw
    have hwn : ‖w‖ = ρ := by
      rw [hw, one_sub_div hζ0, norm_div, hζ, div_one, norm_sub_rev]
      exact le_antisymm hz3 hz2
    have hzw : ζ * (1 - ρ * cexp (w.arg * I)) = z := by
      rw [← hwn, norm_mul_exp_arg_mul_I, hw, sub_sub_cancel, mul_div_cancel₀ _ hζ0]
    have harg : |w.arg| ≤ A :=
      (norm_sub_polar_le_iff hζ hρ0 hρ2 (abs_arg_le_pi _)).1 (by rwa [hzw])
    refine ⟨m + w.arg, ⟨by linarith [(abs_le.1 harg).1], by linarith [(abs_le.1 harg).2]⟩, ?_⟩
    rw [hc, hpolar, hzw]
  obtain ⟨s, hs, rfl⟩ := hsurj x hx
  obtain ⟨t, ht, rfl⟩ := hsurj y hy
  exact hclos (s, t) ⟨hs, ht⟩

/-- There are arbitrarily small radii at which the total length of the images of the crosscuts
centred at finitely many points of the circle is small. -/
private lemma exists_radius {ι : Type*} [Fintype ι] {ζ : ι → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) {G : ℂ → ℂ}
    (hG : ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 (1 / 2), ‖G z‖ₑ ^ 2 ≠ ∞) (hGm : Measurable G)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ4 : ρ₀ < 1 / 4) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < ρ₀ ∧ ∑ j, ENNReal.ofReal ρ *
      ∫⁻ t in Ioo ((ζ j).arg + π - Real.arccos (ρ / 2)) ((ζ j).arg + π + Real.arccos (ρ / 2)),
        ‖G (circleMap (ζ j) ρ t)‖ₑ < δ := by
  set ann : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 (1 / 2) with hann
  have hannm : MeasurableSet ann := measurableSet_ball.diff measurableSet_closedBall
  set W : ℂ → ℝ≥0∞ := ann.indicator fun z ↦ ‖G z‖ₑ with hW
  have hWm : Measurable W := hGm.eNorm.indicator hannm
  set g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) ρ₀).indicator fun u ↦ ∑ j, W (ζ j + u) with hg
  have hgm : Measurable g := (Finset.measurable_fun_sum _ fun j _ ↦
    hWm.comp (measurable_const_add _)).indicator measurableSet_ball
  have hW2 : ∫⁻ z, W z ^ 2 ≠ ∞ := by
    have : (fun z ↦ W z ^ 2) = ann.indicator fun z ↦ ‖G z‖ₑ ^ 2 := by
      funext z
      by_cases hz : z ∈ ann
      · simp only [hW, indicator_of_mem hz]
      · simp only [hW, indicator_of_notMem hz, zero_pow two_ne_zero]
    rw [this, lintegral_indicator hannm]
    exact hG
  have hfin : ∫⁻ z, g z ^ 2 ≠ ∞ := by
    set N : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
    have hle : ∀ u, g u ^ 2 ≤ N ^ 2 * ∑ j, W (ζ j + u) ^ 2 := by
      intro u
      refine (pow_le_pow_left (indicator_le_self _ _ u) 2).trans ?_
      set M := Finset.univ.sup fun j ↦ W (ζ j + u) with hM
      have h1 : ∑ j, W (ζ j + u) ≤ N * M := by
        have := Finset.sum_le_card_nsmul Finset.univ (fun j ↦ W (ζ j + u)) M
          fun j hj ↦ Finset.le_sup (f := fun j ↦ W (ζ j + u)) hj
        rwa [Finset.card_univ, nsmul_eq_mul] at this
      have h2 : M ^ 2 ≤ ∑ j, W (ζ j + u) ^ 2 := by
        rcases isEmpty_or_nonempty ι with h | h
        · simp [hM]
        obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          fun j ↦ W (ζ j + u)
        rw [hM, hjM]
        exact Finset.single_le_sum (f := fun j ↦ W (ζ j + u) ^ 2) (fun _ _ ↦ zero_le) hj
      refine (pow_le_pow_left h1 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_right h2 _
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
      lintegral_finsetSum]
    · refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        (ENNReal.sum_ne_top.2 fun j _ ↦ ?_)
      rwa [lintegral_add_left_eq_self (fun z ↦ W z ^ 2)]
    · exact fun j _ ↦ (hWm.comp (measurable_const_add _)).pow_const 2
  obtain ⟨ρ, hρ, hlt⟩ := TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top hgm hfin 0 hδ
    (lt_min hR hρ₀)
  have hρ0 : 0 < ρ := hρ.1
  have hρρ : ρ < ρ₀ := hρ.2.trans_le (min_le_right _ _)
  refine ⟨ρ, hρ0, hρ.2.trans_le (min_le_left _ _), hρρ, lt_of_le_of_lt ?_ hlt⟩
  have hgc : ∀ u : ℝ, g (circleMap 0 ρ u) = ∑ j, W (circleMap (ζ j) ρ u) := by
    intro u
    have : circleMap 0 ρ u ∈ ball (0 : ℂ) ρ₀ := by
      rwa [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]
    rw [hg, indicator_of_mem this]
    simp only [circleMap, zero_add]
  have hA : Real.arccos (ρ / 2) ≤ π := Real.arccos_le_pi _
  rw [← Finset.mul_sum, TauCeti.circleLIntegral_def]
  refine mul_le_mul_right ?_ _
  have hWc : ∀ j, Measurable fun u ↦ W (circleMap (ζ j) ρ u) := fun j ↦
    hWm.comp (continuous_circleMap _ _).measurable
  simp_rw [hgc]
  rw [lintegral_finsetSum _ fun j _ ↦ hWc j]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set A := Real.arccos (ρ / 2) with hAdef
  set m := (ζ j).arg + π with hm
  have hAlt : A < π := by
    refine lt_of_le_of_ne hA fun h ↦ ?_
    rw [hAdef, Real.arccos_eq_pi] at h
    linarith
  -- on the arc the weight is the modulus of `G`
  have h1 : ∫⁻ t in Ioo (m - A) (m + A), ‖G (circleMap (ζ j) ρ t)‖ₑ
      ≤ ∫⁻ t in Ioo (m - A) (m + A), W (circleMap (ζ j) ρ t) := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ le_of_eq ?_
    have hmem : circleMap (ζ j) ρ t ∈ ann := by
      have hφ : |t - m| < A := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : circleMap (ζ j) ρ t = ζ j * (1 - ρ * cexp ((t - m : ℝ) * I)) := by
        have h3 : ζ j = cexp ((ζ j).arg * I) := by
          have := norm_mul_exp_arg_mul_I (ζ j)
          rw [hζ, ofReal_one, one_mul] at this
          exact this.symm
        have h4 : cexp (t * I) = -(ζ j * cexp ((t - m : ℝ) * I)) := by
          have : (t : ℂ) * I = (ζ j).arg * I + π * I + (t - m : ℝ) * I := by
            rw [hm]
            push_cast
            ring
          rw [this, Complex.exp_add, Complex.exp_add, exp_pi_mul_I, ← h3]
          ring
        rw [circleMap, h4]
        ring
      have hcos : ρ / 2 < Real.cos (t - m) := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (t - m)) hA hφ
        rwa [Real.cos_abs, hAdef, Real.cos_arccos (by linarith) (by linarith)] at this
      have h5 := normSq_one_sub_exp ρ (t - m)
      rw [h2, hann]
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, hζ, one_mul,
          ← sq_lt_one_iff₀ (norm_nonneg _), h5]
        nlinarith
      · rw [mem_closedBall_zero_iff, not_le]
        have h6 := norm_sub_norm_le (ζ j) (ζ j * (ρ * cexp ((t - m : ℝ) * I)))
        rw [norm_mul, norm_mul, hζ, norm_exp_ofReal_mul_I, Complex.norm_of_nonneg hρ0.le,
          one_mul, mul_one, ← mul_one_sub] at h6
        linarith
    rw [hW, indicator_of_mem hmem]
  refine h1.trans ?_
  have h2 := TauCeti.circleLIntegral_eq_lintegral_Ioc W (ζ j) ρ (m - π)
  rw [TauCeti.circleLIntegral_def] at h2
  have h3 := (ENNReal.mul_right_inj (by simpa using hρ0) ENNReal.ofReal_ne_top).1 h2
  rw [h3]
  refine lintegral_mono_set fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A holomorphic function on the punctured disc with a simple pole at the origin is not constant
near any point. -/
private lemma not_eventually_const {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) {z₀ e : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ {0}) : ¬ ∀ᶠ z in 𝓝 z₀, 1 / z + h z = e := by
  intro hev
  have han : AnalyticOnNhd ℂ (fun z ↦ 1 + z * (h z - e)) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add (differentiableOn_id.mul
      (hh.sub (differentiableOn_const e)))).analyticOnNhd isOpen_ball
  have hev' : (fun z ↦ 1 + z * (h z - e)) =ᶠ[𝓝 z₀] fun _ ↦ 0 := by
    filter_upwards [hev, isOpen_compl_singleton.mem_nhds hz₀.2] with z hz hz0
    have hz0' : z ≠ 0 := hz0
    rw [← hz]
    field_simp
    ring
  have h0 := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
    (convex_ball _ _).isPreconnected hz₀.1 hev' (mem_ball_self one_pos)
  simp at h0

/-- The energy of `1 / z + h z` near the circle is finite when that of `h` is. -/
private lemma lintegral_sq_deriv_annulus_ne_top {F₀ h : ℂ → ℂ} (hF₀h : F₀ = fun z ↦ 1 / z + h z)
    (hhd : DifferentiableOn ℂ h (ball 0 1))
    (hfin : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv h z‖ₑ ^ 2 ≠ ∞) :
    ∫⁻ z in ball (0 : ℂ) 1 \ closedBall 0 (1 / 2), ‖deriv F₀ z‖ₑ ^ 2 ≠ ∞ := by
  set ann : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 (1 / 2)
  have hannm : MeasurableSet ann := measurableSet_ball.diff measurableSet_closedBall
  have hle : ∀ z ∈ ann, ‖deriv F₀ z‖ₑ ^ 2 ≤ 4 * (16 + ‖deriv h z‖ₑ ^ 2) := by
    intro z hz
    have hz2 : 1 / 2 < ‖z‖ := by simpa using hz.2
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hd : deriv F₀ z = -(z ^ 2)⁻¹ + deriv h z := by
      rw [hF₀h]
      have h1 : HasDerivAt (fun y : ℂ ↦ 1 / y) (-(z ^ 2)⁻¹) z := by
        simp only [one_div]
        exact hasDerivAt_inv hz0
      exact (h1.add (hhd.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt).deriv
    have h4 : ‖-(z ^ 2)⁻¹‖ₑ ≤ 4 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 4]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_neg, norm_inv, norm_pow, show (4 : ℝ) = ((1 / 2) ^ 2)⁻¹ by norm_num]
      gcongr
    have key : ∀ x y : ℝ≥0∞, (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
      intro x y
      have h1 : x + y ≤ 2 * max x y := by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (pow_le_pow_left h1 2).trans ?_
      rw [mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      refine mul_le_mul_right ?_ _
      rcases max_cases x y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      exacts [le_self_add, le_add_self]
    rw [hd]
    refine (pow_le_pow_left (eNorm_add_le _ _) 2).trans ((key _ _).trans ?_)
    refine mul_le_mul_right (add_le_add ?_ le_rfl) _
    exact (pow_le_pow_left h4 2).trans_eq (by norm_num)
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' hannm hle)
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
    setLIntegral_const]
  refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (by norm_num)
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (sdiff_subset (t := closedBall 0 (1 / 2))))
    exact hfin

/-- The points of the circle in the crossing domain of an interval are in that interval. -/
private lemma exists_cis_eq_of_mem {n : ℕ} (P : NestedPartition n) (k : Fin (2 * n)) {z : ℂ}
    (hz : z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ)) (hz1 : ‖z‖ = 1) :
    ∃ θ ∈ P.arc k, z = cis θ := by
  set θ := toIocMod Real.two_pi_pos (P.cut k.castSucc) z.arg with hθ
  have hθmem := toIocMod_mem_Ioc Real.two_pi_pos (P.cut k.castSucc) z.arg
  have hcis : cis θ = z := by
    have h1 : cis θ = cis z.arg := by
      rw [cis_eq_cis_iff]
      refine ⟨-toIocDiv Real.two_pi_pos (P.cut k.castSucc) z.arg, ?_⟩
      rw [hθ, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    have h2 := norm_mul_exp_arg_mul_I z
    rw [hz1, ofReal_one, one_mul] at h2
    exact h1.trans h2
  exact ⟨θ, ⟨hθmem.1, not_le.1 fun h' ↦ hz.2 θ ⟨h', hθmem.2⟩ hcis.symm⟩, hcis.symm⟩

/-- A point of the closed disc which is not a node is in the open disc or in an arc. -/
private lemma exists_mem_crossingDomain {n : ℕ} (P : NestedPartition n) {z : ℂ} (hz1 : ‖z‖ ≤ 1)
    (hzn : ∀ j, z ≠ P.node j) :
    ‖z‖ < 1 ∨ ∃ k : Fin (2 * n),
      z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ) ∧ ‖z‖ = 1 := by
  refine hz1.lt_or_eq.imp_right fun h1 ↦ ?_
  rcases P.exists_eq_node_or_mem_arc h1 with ⟨k, hk⟩ | ⟨k, θ, hθ, rfl⟩
  · exact absurd hk (hzn k)
  · exact ⟨k, cis_mem_crossingDomain hθ, h1⟩

/-- The closed disc without the origin and the nodes of `P`. -/
private def gluedDomain {n : ℕ} (P : NestedPartition n) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ z ≠ 0 ∧ ∀ j, z ≠ P.node j}

/-- The frontier of the image of the half rings centred at the nodes is covered by the images of
their crosscuts: the open mapping theorem, in the disc and across the arcs. -/
private lemma frontier_image_halfRing {n : ℕ} (P : NestedPartition n) {F₀ F₁ h : ℂ → ℂ}
    {G : Fin (2 * n) → ℂ → ℂ} {s : Fin (2 * n) → ℝ}
    (hs : ∀ k, s k = P.cut k.castSucc + P.cut (P.pair k).succ) (hF₀h : F₀ = fun z ↦ 1 / z + h z)
    (hhd : DifferentiableOn ℂ h (ball 0 1))
    (hGan : ∀ k, ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), AnalyticAt ℂ (G k) z)
    (hGin : ∀ k, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G k z = F₀ z)
    (hGout : ∀ k z, 1 < ‖z‖ → G k z = F₀ (cis (s k) / z))
    (hF₁G : ∀ k, ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), ‖z‖ = 1 → F₁ z = G k z)
    (hF₁in : ∀ z ∈ ball (0 : ℂ) 1, F₁ z = F₀ z) (hF₁c : ContinuousOn F₁ (gluedDomain P))
    {ρ₀ : ℝ} (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖)
    (hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ gluedDomain P)
    {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < ρ₀) :
    frontier (⋃ j, F₁ '' halfRing (P.node j) r ρ) ⊆
      ⋃ j : Fin (2 * n) ⊕ Fin (2 * n), j.elim (fun j ↦ F₁ '' halfRing (P.node j) ρ ρ)
        (fun j ↦ F₁ '' halfRing (P.node j) r r) := by
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hF₀an : AnalyticOnNhd ℂ F₀ (ball 0 1 \ {0}) := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    rw [hF₀h]
    have h0 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z ≠ 0 := fun z hz ↦ hz.2
    exact ((differentiableOn_const 1).div differentiableOn_id h0).add (hhd.mono sdiff_subset)
  have hnode : ∀ j, ‖P.node j‖ = 1 := fun j ↦ norm_cis _
  have hF₁Ω : ∀ k, ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), ‖z‖ ≤ 1 →
      F₁ z = G k z := by
    intro k z hz hz1
    rcases hz1.lt_or_eq with h1 | h1
    · have : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h1, hz.1⟩
      rw [hF₁in z this.1, hGin k z this]
    · exact hF₁G k z hz h1
  intro x hx
  set A := ⋃ j, F₁ '' halfRing (P.node j) r ρ
  have hAc : IsCompact A := isCompact_iUnion fun j ↦
    (isCompact_halfRing _ _ _).image_of_continuousOn (hF₁c.mono (hringD j r ρ hr hρ))
  obtain ⟨j, z, hz, rfl⟩ : ∃ j, x ∈ F₁ '' halfRing (P.node j) r ρ :=
    mem_iUnion.1 (hAc.isClosed.frontier_subset hx)
  have hzD := hringD j r ρ hr hρ hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  rw [mem_iUnion]
  rcases hz3.lt_or_eq with h3 | h3
  swap
  · exact ⟨Sum.inl j, z, ⟨hz1, h3.ge, h3.le⟩, rfl⟩
  rcases hz2.lt_or_eq with h2 | h2
  swap
  · exact ⟨Sum.inr j, z, ⟨hz1, h2.le, h2.ge⟩, rfl⟩
  refine absurd (mem_interior_iff_mem_nhds.2 ?_) hx.2
  have hR : ∀ i, ∀ y : ℂ, ‖y‖ ≤ 1 → r < ‖y - P.node i‖ → ‖y - P.node i‖ < ρ → F₁ y ∈ A :=
    fun i y h1 h2 h3 ↦ mem_iUnion.2 ⟨i, y, ⟨h1, h2.le, h3.le⟩, rfl⟩
  have hdist : ∀ i, ∀ f : ℂ → ℂ, ContinuousAt f z → r < ‖f z - P.node i‖ →
      ‖f z - P.node i‖ < ρ → ∀ᶠ y in 𝓝 z, r < ‖f y - P.node i‖ ∧ ‖f y - P.node i‖ < ρ := by
    intro i f hf h1 h2
    have hc : ContinuousAt (fun y ↦ ‖f y - P.node i‖) z := (hf.sub continuousAt_const).norm
    exact (hc.eventually_const_lt h1).and (hc.eventually_lt_const h2)
  rcases hz1.lt_or_eq with h1 | h1
  · have hz' : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h1, hzD.2.1⟩
    rw [hF₁in z hz'.1]
    rcases (hF₀an z hz').eventually_constant_or_nhds_le_map_nhds with hc | hmap
    · rw [hF₀h] at hc
      exact absurd hc (not_eventually_const hhd hz')
    refine hmap (mem_map.2 ?_)
    filter_upwards [isOpen_ball.mem_nhds hz'.1, hdist j id continuousAt_id h2 h3] with y hy hy'
    rw [mem_preimage, ← hF₁in y hy]
    exact hR j y (mem_ball_zero_iff.1 hy).le hy'.1 hy'.2
  · rcases exists_mem_crossingDomain P hzD.1 hzD.2.2 with h' | ⟨k, hk, -⟩
    · exact absurd h1 h'.ne
    rw [hF₁G k z hk h1]
    rcases (hGan k z hk).eventually_constant_or_nhds_le_map_nhds with hc | hmap
    · exfalso
      -- `G k` would be constant on an open subset of the disc
      have hrad : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
        have : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) :=
          (Complex.continuous_ofReal.tendsto 1).mul_const _
        rw [ofReal_one, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, htc⟩ := (((show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 from
        Ioo_mem_nhdsLT one_pos)).and (hrad.eventually hc.eventually_nhds)).exists
      have hmem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, mul_ne_zero (by exact_mod_cast ht.1.ne') hzD.2.1⟩
        rw [mem_ball_zero_iff, norm_mul, h1, mul_one, Complex.norm_of_nonneg ht.1.le]
        exact ht.2
      refine not_eventually_const hhd hmem (e := G k z) ?_
      filter_upwards [htc, hopen.mem_nhds hmem] with y hy hy'
      rw [← hy, hGin k y hy', hF₀h]
    refine hmap (mem_map.2 ?_)
    obtain ⟨θ, hθ, hzθ⟩ := exists_cis_eq_of_mem P k hk h1
    have hend := node_eq_endpoint P hsep (j := j) hθ (by rw [← hzθ]; exact h3.trans hρ)
    obtain ⟨i, hi⟩ := exists_node_eq_div P hend
    have hz0 : z ≠ 0 := hzD.2.1
    have hinv : ‖cis (s k) / z - P.node i‖ = ‖z - P.node j‖ := by
      have hn0 : P.node j ≠ 0 := cis_ne_zero _
      rw [hi, ← hs, show cis (s k) / z - cis (s k) / P.node j
        = cis (s k) * (P.node j - z) / (z * P.node j) by field_simp, norm_div, norm_mul,
        norm_mul, norm_cis, hnode, h1, one_mul, mul_one, div_one, norm_sub_rev]
    have hc : ContinuousAt (fun y ↦ cis (s k) / y) z :=
      continuousAt_const.div continuousAt_id hz0
    filter_upwards [(isOpen_crossingDomain _ _).mem_nhds hk, hdist j id continuousAt_id h2 h3,
      hdist i _ hc (hinv ▸ h2) (hinv ▸ h3)] with y hy hy' hy''
    rcases le_or_gt ‖y‖ 1 with hy1 | hy1
    · rw [mem_preimage, ← hF₁Ω k y hy hy1]
      exact hR j y hy1 hy'.1 hy'.2
    · have hmem : cis (s k) / y ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, div_ne_zero (cis_ne_zero _) hy.1⟩
        rw [mem_ball_zero_iff, norm_div, norm_cis, one_div]
        exact inv_lt_one_of_one_lt₀ hy1
      rw [mem_preimage, hGout k y hy1, ← hF₁in _ hmem.1]
      exact hR i _ (mem_ball_zero_iff.1 hmem.1).le hy''.1 hy''.2

/-- A node is in the closure of the punctured disc without the nodes. -/
private lemma node_mem_closure {n : ℕ} (P : NestedPartition n) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ4 : ρ₀ < 1 / 4)
    (hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ gluedDomain P)
    (j : Fin (2 * n)) : P.node j ∈ closure (gluedDomain P) := by
  have hnode : ‖P.node j‖ = 1 := norm_cis _
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (ρ₀ / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hρ₀)
  have htρ : t < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀)
  have htn : ‖((1 - t : ℝ) : ℂ) * P.node j - P.node j‖ = t := by
    rw [ofReal_sub, ofReal_one, sub_mul, one_mul, sub_sub_cancel_left, norm_neg, norm_mul,
      hnode, mul_one, Complex.norm_of_nonneg ht0.le]
  refine ⟨((1 - t : ℝ) : ℂ) * P.node j, hringD j t t ht0 htρ ⟨?_, htn.ge, htn.le⟩, ?_⟩
  · have : t ≤ ρ₀ / 2 := min_le_right _ _
    rw [norm_mul, hnode, mul_one, Complex.norm_of_nonneg (by linarith)]
    linarith
  · rw [dist_eq_norm, norm_sub_rev, htn]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- The Cauchy property at a node: there are short crosscuts around it, and the projection lemma
bounds the oscillation inside them. -/
private lemma exists_tendsto_node {n : ℕ} (P : NestedPartition n) {F₁ : ℂ → ℂ}
    {ℓ : Fin (2 * n) → ℝ → ℝ≥0∞} {ρ₀ : ℝ} (hρ4 : ρ₀ < 1 / 4)
    (hF₁c : ContinuousOn F₁ (gluedDomain P))
    (hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ gluedDomain P)
    (hradius : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ R > (0 : ℝ),
      ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < ρ₀ ∧ ∑ j, ℓ j ρ < δ)
    (hdiam : ∀ j ρ, 0 < ρ → ρ < ρ₀ → ℓ j ρ ≠ ∞ → ∀ x ∈ F₁ '' halfRing (P.node j) ρ ρ,
      ∀ y ∈ F₁ '' halfRing (P.node j) ρ ρ, dist x y ≤ (ℓ j ρ).toReal)
    (hfront : ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → frontier (⋃ j, F₁ '' halfRing (P.node j) r ρ) ⊆
      ⋃ j : Fin (2 * n) ⊕ Fin (2 * n), j.elim (fun j ↦ F₁ '' halfRing (P.node j) ρ ρ)
        (fun j ↦ F₁ '' halfRing (P.node j) r r))
    (j : Fin (2 * n)) (hne : (𝓝[gluedDomain P] P.node j).NeBot) :
    ∃ y, Tendsto F₁ (𝓝[gluedDomain P] P.node j) (𝓝 y) := by
  have hnode : ∀ j, ‖P.node j‖ = 1 := fun j ↦ norm_cis _
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hne.map _, fun ε hε ↦ ?_⟩)
  have hδ : ENNReal.ofReal (ε / 8) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨ρ, hρ, -, hρρ, hρs⟩ := hradius _ hδ 1 one_pos
  refine ⟨F₁ '' (gluedDomain P ∩ ball (P.node j) ρ), image_mem_map
    (inter_mem_nhdsWithin (gluedDomain P) (ball_mem_nhds _ hρ)), ?_⟩
  rintro _ ⟨z, ⟨hzD, hz⟩, rfl⟩ _ ⟨z', ⟨hzD', hz'⟩, rfl⟩
  rw [mem_ball, dist_eq_norm] at hz hz'
  have hpos : ∀ y ∈ gluedDomain P, 0 < ‖y - P.node j‖ := fun y hy ↦
    norm_pos_iff.2 (sub_ne_zero.2 (hy.2.2 j))
  obtain ⟨r, hr, hrR, -, hrs⟩ := hradius _ hδ (min (min ‖z - P.node j‖ ‖z' - P.node j‖) ρ)
    (lt_min (lt_min (hpos z hzD) (hpos z' hzD')) hρ)
  obtain ⟨hrz, hrρ⟩ := lt_min_iff.1 hrR
  obtain ⟨hrz1, hrz2⟩ := lt_min_iff.1 hrz
  set d : Fin (2 * n) ⊕ Fin (2 * n) → ℝ :=
    Sum.elim (fun i ↦ (ℓ i ρ).toReal) (fun i ↦ (ℓ i r).toReal) with hd
  have hfin : ∀ t, ∑ i, ℓ i t < ENNReal.ofReal (ε / 8) → ∀ i, ℓ i t ≠ ∞ := fun t ht i ↦
    ne_top_of_lt ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt ht)
  have hsumd : ∀ t, ∑ i, ℓ i t < ENNReal.ofReal (ε / 8) → ∑ i, (ℓ i t).toReal < ε / 8 := by
    intro t ht
    rw [← ENNReal.toReal_sum fun i _ ↦ hfin t ht i]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt ht)).1 ht
  have hrρ0 : r < ρ₀ := hrρ.trans hρρ
  have hC : IsPreconnected (F₁ '' halfRing (P.node j) r ρ) :=
    (isPreconnected_halfRing (hnode j) hr (by linarith)).image _
      (hF₁c.mono (hringD j r ρ hr hρρ))
  have hAc : IsCompact (⋃ i, F₁ '' halfRing (P.node i) r ρ) := isCompact_iUnion fun i ↦
    (isCompact_halfRing _ _ _).image_of_continuousOn (hF₁c.mono (hringD i r ρ hr hρρ))
  have hbound := dist_le_of_frontier_subset hAc hC
    (subset_iUnion (fun i ↦ F₁ '' halfRing (P.node i) r ρ) j) (d := d)
    (S := fun i ↦ i.elim (fun i ↦ F₁ '' halfRing (P.node i) ρ ρ)
      (fun i ↦ F₁ '' halfRing (P.node i) r r))
    (fun i ↦ by cases i <;> exact ENNReal.toReal_nonneg)
    (fun i ↦ by
      rcases i with i | i
      · exact hdiam i ρ hρ hρρ (hfin ρ hρs i)
      · exact hdiam i r hr hrρ0 (hfin r hrs i))
    (hfront r ρ hr hρρ) (x := F₁ z) (y := F₁ z')
    ⟨z, ⟨hzD.1, hrz1.le, hz.le⟩, rfl⟩ ⟨z', ⟨hzD'.1, hrz2.le, hz'.le⟩, rfl⟩
  refine hbound.trans_lt ?_
  rw [Fintype.sum_sum_type]
  simp only [hd, Sum.elim_inl, Sum.elim_inr]
  linarith [hsumd ρ hρs, hsumd r hrs]

/-- **Existence of the glued map.** -/
theorem exists_isGluedMap {n : ℕ} (P : NestedPartition n) : ∃ F, IsGluedMap P F 1 := by
  obtain ⟨w, a, hw, hsum, hglue⟩ := exists_boundary_function P
  -- the coefficients are bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ m, ‖a m‖ ≤ B := by
    refine ⟨‖a 0‖ + √(∑' m : ℕ, m * ‖a m‖ ^ 2), fun m ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    refine le_add_of_nonneg_of_le (norm_nonneg _) (Real.le_sqrt_of_sq_le ?_)
    refine le_trans ?_ (hsum.le_tsum m fun _ _ ↦ by positivity)
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm)
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun y ↦ ∑' m, a m * y ^ m := ⟨_, rfl⟩
  have hhd : DifferentiableOn ℂ h (ball 0 1) := fun z hz ↦ by
    rw [hh]
    exact (hasDerivAt_powerSeries hB
      (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℂ → ℂ, F₀ = laurentMap 1 a := ⟨_, rfl⟩
  have hF₀h : F₀ = fun z ↦ 1 / z + h z := by
    rw [hF₀, hh]
    rfl
  have hF₀d : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ F₀ z := by
    intro z hz
    rw [hF₀h]
    exact ((differentiableAt_const 1).div differentiableAt_id (show z ≠ 0 from hz.2)).add
      (hhd.differentiableAt (isOpen_ball.mem_nhds hz.1))
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hF₀an : AnalyticOnNhd ℂ F₀ (ball 0 1 \ {0}) :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (hF₀d z hz).differentiableWithinAt) hopen
  -- the continuations across the arcs
  set s : Fin (2 * n) → ℝ := fun k ↦ P.cut k.castSucc + P.cut (P.pair k).succ
  have hG : ∀ k, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (crossingDomain (P.cut k.castSucc) (P.cut k.succ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = F₀ z) ∧
      ∀ z, 1 < ‖z‖ → G z = F₀ (cis (s k) / z) := by
    intro k
    rw [hF₀]
    exact exists_crossing hw (hglue k)
  choose G hGd hGin hGout using hG
  set Ω : Fin (2 * n) → Set ℂ := fun k ↦ crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have hΩo : ∀ k, IsOpen (Ω k) := fun k ↦ isOpen_crossingDomain _ _
  have hGan : ∀ k, ∀ z ∈ Ω k, AnalyticAt ℂ (G k) z := fun k z hz ↦
    (hGd k).analyticAt ((hΩo k).mem_nhds hz)
  have harcΩ : ∀ k, ∀ θ ∈ P.arc k, cis θ ∈ Ω k := fun k θ hθ ↦ cis_mem_crossingDomain hθ
  have huniq : ∀ k k', ∀ z ∈ Ω k, z ∈ Ω k' → ‖z‖ = 1 → k = k' := by
    intro k k' z hz hz' hz1
    obtain ⟨θ, hθ, rfl⟩ := exists_cis_eq_of_mem P k hz hz1
    obtain ⟨θ', hθ', he⟩ := exists_cis_eq_of_mem P k' hz' hz1
    have hIco : Ioo (P.cut 0) (P.cut 0 + 2 * π) ⊆ Ico (P.cut 0) (P.cut 0 + 2 * π) :=
      Ioo_subset_Ico_self
    have := cis_injOn_Ico (P.cut 0) (hIco (P.arc_subset k hθ)) (hIco (P.arc_subset k' hθ')) he
    by_contra hne
    exact disjoint_left.1 (P.disjoint_arc hne) hθ (this ▸ hθ')
  -- the function on the closed disc without the origin and the nodes
  obtain ⟨D, hD⟩ : ∃ D, D = gluedDomain P := ⟨_, rfl⟩
  have hDmem : ∀ z, z ∈ D ↔ ‖z‖ ≤ 1 ∧ z ≠ 0 ∧ ∀ j, z ≠ P.node j := fun z ↦ by
    rw [hD]
    rfl
  obtain ⟨F₁, hF₁G, hF₁in⟩ : ∃ F₁ : ℂ → ℂ, (∀ k, ∀ z ∈ Ω k, ‖z‖ = 1 → F₁ z = G k z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, F₁ z = F₀ z := by
    classical
    refine ⟨fun z ↦ if h : ‖z‖ = 1 ∧ ∃ k, z ∈ Ω k then G h.2.choose z else F₀ z, ?_, ?_⟩
    · intro k z hz hz1
      have h : ‖z‖ = 1 ∧ ∃ k, z ∈ Ω k := ⟨hz1, k, hz⟩
      simp only [dite_eq_left h]
      rw [huniq _ _ z h.2.choose_spec hz hz1]
    · intro z hz
      have h : ¬ (‖z‖ = 1 ∧ ∃ k, z ∈ Ω k) := fun h ↦
        (mem_ball_zero_iff.1 hz).ne h.1
      simp only [dite_eq_right h]
  have hF₁Ω : ∀ k, ∀ z ∈ Ω k, ‖z‖ ≤ 1 → F₁ z = G k z := by
    intro k z hz hz1
    rcases hz1.lt_or_eq with h1 | h1
    · have : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h1, hz.1⟩
      rw [hF₁in z this.1, hGin k z this]
    · exact hF₁G k z hz h1
  have hF₁c : ContinuousOn F₁ D := by
    intro z hz
    rcases exists_mem_crossingDomain P ((hDmem z).1 hz).1 ((hDmem z).1 hz).2.2 with
      h1 | ⟨k, hk, -⟩
    · have hz' : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h1, ((hDmem z).1 hz).2.1⟩
      refine ((hF₀d z hz').continuousAt.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ball.mem_nhds hz'.1] with y hy using (hF₁in y hy).symm
    · have hmem : ∀ y ∈ D, y ∈ Ω k → F₁ y = G k y := fun y hy hyk ↦ hF₁Ω k y hyk ((hDmem y).1 hy).1
      refine (hGan k z hk).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
        (hmem z hz hk)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hΩo k).mem_nhds hk)]
        with y hy hyk using hmem y hy hyk
  have henergy := lintegral_sq_deriv_annulus_ne_top hF₀h hhd
    (by rw [hh]; exact lintegral_sq_deriv_ne_top hB hsum)
  -- the crosscuts
  obtain ⟨ρ₀, hρ₀, hρ4, hsep⟩ := exists_separation P
  have hnode : ∀ j, ‖P.node j‖ = 1 := fun j ↦ norm_cis _
  have hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ D := by
    intro j r ρ hr hρ z ⟨hz1, hz2, hz3⟩
    refine (hDmem z).2 ⟨hz1, fun h0 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [h0, zero_sub, norm_neg, hnode] at hz3
      linarith
    · rcases eq_or_ne i j with rfl | hij
      · rw [hi, sub_self, norm_zero] at hz2
        linarith
      · rw [hi] at hz3
        linarith [hsep i j hij]
  set ℓ : Fin (2 * n) → ℝ → ℝ≥0∞ := fun j ρ ↦ ENNReal.ofReal ρ *
    ∫⁻ t in Ioo ((P.node j).arg + π - Real.arccos (ρ / 2))
      ((P.node j).arg + π + Real.arccos (ρ / 2)), ‖deriv F₀ (circleMap (P.node j) ρ t)‖ₑ
  have hradius : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ R > (0 : ℝ),
      ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < ρ₀ ∧ ∑ j, ℓ j ρ < δ := fun δ hδ R hR ↦
    exists_radius hnode henergy (measurable_deriv F₀) hρ₀ hρ4 hδ hR
  have hdiam : ∀ j ρ, 0 < ρ → ρ < ρ₀ → ℓ j ρ ≠ ∞ → ∀ x ∈ F₁ '' halfRing (P.node j) ρ ρ,
      ∀ y ∈ F₁ '' halfRing (P.node j) ρ ρ, dist x y ≤ (ℓ j ρ).toReal := by
    rintro j ρ hρ hρρ hfin _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine dist_le_crosscut (F := F₁) (F₀ := F₀) (hnode j) hρ (hρρ.trans hρ4)
      (fun z hz ↦ hF₁in z hz.1) hF₀d ?_ (hF₁c.mono (hringD j ρ ρ hρ hρρ)) hfin le_rfl hx hy
    exact hF₀an.deriv.continuousOn
  have hfront := fun r ρ (hr : 0 < r) (hρ : ρ < ρ₀) ↦
    frontier_image_halfRing P (s := s) (fun _ ↦ rfl) hF₀h hhd hGan hGin hGout hF₁G hF₁in
      (hD ▸ hF₁c) hsep (hD ▸ hringD) hr hρ
  -- the extension
  have hex : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0},
      z ∈ closure D ∧ ∃ y, Tendsto F₁ (𝓝[D] z) (𝓝 y) := by
    intro z hz
    by_cases hzn : ∃ j, z = P.node j
    · obtain ⟨j, rfl⟩ := hzn
      have hcl : P.node j ∈ closure D := hD ▸ node_mem_closure P hρ₀ hρ4 (hD ▸ hringD) j
      refine ⟨hcl, ?_⟩
      subst hD
      exact exists_tendsto_node P hρ4 hF₁c hringD hradius hdiam hfront j
        (mem_closure_iff_nhdsWithin_neBot.1 hcl)
    · have hzD : z ∈ D :=
        (hDmem z).2 ⟨mem_closedBall_zero_iff.1 hz.1, hz.2, fun j h ↦ hzn ⟨j, h⟩⟩
      exact ⟨subset_closure hzD, F₁ z, hF₁c z hzD⟩
  have hFD : ∀ z ∈ D, extendFrom D F₁ z = F₁ z := fun z hz ↦
    extendFrom_eq (subset_closure hz) (hF₁c z hz)
  have hFin : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, extendFrom D F₁ z = F₀ z := by
    intro z hz
    have hzD : z ∈ D := by
      refine (hDmem z).2 ⟨(mem_ball_zero_iff.1 hz.1).le, hz.2, fun j h ↦ ?_⟩
      have := mem_ball_zero_iff.1 hz.1
      rw [h, hnode] at this
      exact lt_irrefl _ this
    rw [hFD z hzD, hF₁in z hz.1]
  refine ⟨extendFrom D F₁, ⟨one_ne_zero, h, hhd, fun z hz ↦ ?_⟩,
    continuousOn_extendFrom (fun z hz ↦ (hex z hz).1) fun z hz ↦ (hex z hz).2, fun k θ hθ ↦ ?_⟩
  · rw [hFin z hz, hF₀h]
  -- the glueing
  have harcD : ∀ k, ∀ θ ∈ P.arc k, cis θ ∈ D := fun k θ hθ ↦ (hDmem _).2
    ⟨(norm_cis θ).le, cis_ne_zero θ, fun j h ↦ P.node_ne_cis j hθ h.symm⟩
  have hθ' := P.refl_mem_arc hθ
  rw [hFD _ (harcD _ _ hθ'), hFD _ (harcD _ _ hθ),
    hF₁G _ _ (harcΩ _ _ hθ') (norm_cis _), hF₁G _ _ (harcΩ _ _ hθ) (norm_cis _)]
  have hrad : ∀ (z : ℂ) (l : Filter ℝ), l ≤ 𝓝 1 → Tendsto (fun t : ℝ ↦ (t : ℂ) * z) l (𝓝 z) := by
    intro z l hl
    have : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) :=
      (Complex.continuous_ofReal.tendsto 1).mul_const _
    rw [ofReal_one, one_mul] at this
    exact this.mono_left hl
  set y := cis (P.refl k θ)
  have hy' : y = cis (s k) / cis θ := P.cis_refl k θ
  have h1 : Tendsto (fun t : ℝ ↦ G (P.pair k) (t * y)) (𝓝[<] 1) (𝓝 (G (P.pair k) y)) :=
    (hGan _ _ (harcΩ _ _ hθ')).continuousAt.tendsto.comp (hrad _ _ nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℝ ↦ G k (cis θ / t)) (𝓝[<] 1) (𝓝 (G k (cis θ))) := by
    refine (hGan _ _ (harcΩ _ _ hθ)).continuousAt.tendsto.comp ?_
    have : Tendsto (fun t : ℝ ↦ cis θ / (t : ℂ)) (𝓝 1) (𝓝 (cis θ / ((1 : ℝ) : ℂ))) :=
      tendsto_const_nhds.div (Complex.continuous_ofReal.tendsto 1) (by simp)
    rw [ofReal_one, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos]
    with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have hmem : (t : ℂ) * y ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, mul_ne_zero ht0 (cis_ne_zero _)⟩
    rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_of_nonneg ht.1.le]
    exact ht.2
  have hbig : 1 < ‖cis θ / (t : ℂ)‖ := by
    rw [norm_div, norm_cis, Complex.norm_of_nonneg ht.1.le, one_lt_div ht.1]
    exact ht.2
  rw [hGin _ _ hmem, hGout k _ hbig]
  congr 1
  rw [hy']
  field_simp [cis_ne_zero θ]

end PolyaTchebotarev
