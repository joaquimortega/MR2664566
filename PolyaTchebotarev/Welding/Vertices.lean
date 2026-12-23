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
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hn : ∀ u, ‖deriv F₀ (c u) * c' u‖ₑ
        = ENNReal.ofReal ρ * ‖deriv F₀ (circleMap ζ ρ u)‖ₑ := by
      intro u
      rw [hc, enorm_mul, mul_comm]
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
  have hWm : Measurable W := hGm.enorm.indicator hannm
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
      refine (pow_le_pow_left' (indicator_le_self _ _ u) 2).trans ?_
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
      refine (pow_le_pow_left' h1 2).trans ?_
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
      rw [hann, h2]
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

/-- **Existence of the glued map.** -/
theorem exists_isGluedMap {n : ℕ} (P : NestedPartition n) : ∃ F, IsGluedMap P F 1 := by
  sorry


end PolyaTchebotarev
