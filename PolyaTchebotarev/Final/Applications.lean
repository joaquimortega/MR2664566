/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.ExitTime
public import PolyaTchebotarev.Applications.Lifetime
public import PolyaTchebotarev.Applications.SixPoints
public import PolyaTchebotarev.Applications.TestFunction
public import PolyaTchebotarev.Extremal.Continuity
public import PolyaTchebotarev.Extremal.Laurentiev
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# The continuity remark and the applications

The proofs behind the theorems of `PolyaTchebotarev.Main` on Remark 4.1 and Section 5 of the paper:
the continuity of the extremal map with respect to the points; Lemma 5.2, by approximating the
first eigenfunction `J₀ (j₀ |z|)` of the disc by smooth functions with compact support; Lemma 5.3,
by exhausting the domain with images of smaller discs; the inequalities (5.2) and (5.3); and
Proposition 5.4, where the conformal map of the disc onto `D_{w₁,w₂,R}` is a cube root of
`φ⁻¹ ∘ F`, `F` being the exterior map of the extremal continuum. See `blueprint/M28_Main.md`.

## Implementation notes

In Proposition 5.4 the surjectivity of the cube root onto `D` follows from a count of the roots of
`X³ - z³`, without the identity `f (ω z) = ω f z`; and `g → 0` at the origin from the boundedness
of `g` together with `F → ∞`.
-/

open Complex Metric Set Filter MeasureTheory Polynomial
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-! ### Continuity (Remark 4.1) -/

/-- Two maps of the disc which differ by a rotation and have the same nonzero derivative at the
origin are equal. -/
lemma eqOn_of_rotation {f g : ℂ → ℂ}
    (h : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = f (u * z))
    (hd : deriv g 0 = deriv f 0) (h0 : deriv f 0 ≠ 0) : EqOn g f (ball 0 1) := by
  obtain ⟨u, -, hu⟩ := h
  have h1 : g =ᶠ[𝓝 0] fun z ↦ f (u * z) := eventually_of_mem (ball_mem_nhds 0 one_pos) hu
  have h2 := h1.deriv_eq
  rw [hd, deriv_comp_mul_left, mul_zero, smul_eq_mul] at h2
  have hu1 : u = 1 := mul_right_cancel₀ h0 (by rw [← h2, one_mul])
  intro z hz
  rw [hu z hz, hu1, one_mul]

/-- A sequence of functions such that every subsequence has a subsequence that converges locally
uniformly to `f` converges locally uniformly to `f`. -/
lemma tendstoLocallyUniformlyOn_of_subseq {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun k ↦ F (ns (φ k))) f atTop U) :
    TendstoLocallyUniformlyOn F f atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK u hu
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop hne
  obtain ⟨φ, -, hφ⟩ := h ns hns
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hφ
  obtain ⟨k, hk⟩ := (hφ K hKU hK u hu).exists
  exact hbad (φ k) hk

/-- **Remark 4.1**, assuming the uniqueness of the extremal map up to rotations. -/
lemma tendstoLocallyUniformlyOn_of_isExtremalMap {m : ℕ} (hm : 0 < m) {a : Fin m → ℂ}
    {ak : ℕ → Fin m → ℂ} (hlim : Tendsto ak atTop (𝓝 a)) {f : ℂ → ℂ} {fk : ℕ → ℂ → ℂ}
    (hf : IsExtremalMap (range a) f) (hfk : ∀ k, IsExtremalMap (range (ak k)) (fk k))
    (hpos : ∃ r : ℝ, 0 < r ∧ deriv f 0 = r)
    (hposk : ∀ k, ∃ r : ℝ, 0 < r ∧ deriv (fk k) 0 = r)
    (huniq : ∀ g, IsExtremalMap (range a) g →
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = f (u * z)) :
    TendstoLocallyUniformlyOn fk f atTop (ball 0 1) := by
  obtain ⟨r, hr, hd⟩ := hpos
  have hd0 : deriv f 0 ≠ 0 := by
    rw [hd]; exact_mod_cast hr.ne'
  have hnorm := tendsto_isExtremalMap_aux hm hlim hf hfk
  refine tendstoLocallyUniformlyOn_of_subseq isOpen_ball fun ns hns ↦ ?_
  obtain ⟨M, hM⟩ := hnorm.bddAbove_range
  have hadm : ∀ k, IsAdmissibleMap ∅ (fk (ns k)) := fun k ↦
    ⟨(hfk _).differentiableOn, (hfk _).injOn, fun _ _ ↦ by simp, (hfk _).map_zero⟩
  obtain ⟨φ, g, hφ, hg, -, hconv, hder⟩ :=
    exists_subseq_tendsto hadm (M := M) fun k ↦ hM (mem_range_self _)
  refine ⟨φ, hφ, ?_⟩
  have hsub : Tendsto (fun k ↦ ns (φ k)) atTop atTop := (hns.comp hφ).tendsto_atTop
  have hnormg : ‖deriv g 0‖ = ‖deriv f 0‖ := tendsto_nhds_unique hder.norm (hnorm.comp hsub)
  have hdg : deriv g 0 = deriv f 0 := by
    have h1 : ∀ k, deriv (fk k) 0 = (‖deriv (fk k) 0‖ : ℂ) := fun k ↦ by
      obtain ⟨s, hs, h⟩ := hposk k
      rw [h, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have h2 : Tendsto (fun k ↦ deriv (fk (ns (φ k))) 0) atTop (𝓝 (‖deriv f 0‖ : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (hnorm.comp hsub)).congr
        fun k ↦ (h1 (ns (φ k))).symm
    rw [tendsto_nhds_unique hder h2, hd, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hgadm : IsAdmissibleMap (range a) g := by
    refine isAdmissibleMap_of_tendsto (Ek := fun k ↦ range (ak (ns (φ k))))
      (fun k ↦ (hfk _).toIsAdmissibleMap) hg hconv (by rwa [hdg]) ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨fun k ↦ ak (ns (φ k)) i, fun k ↦ mem_range_self i,
      (tendsto_pi_nhds.1 hlim i).comp hsub⟩
  have hgext : IsExtremalMap (range a) g :=
    ⟨hgadm, fun k hk ↦ by rw [hnormg]; exact hf.norm_deriv_le k hk⟩
  exact hconv.congr_right (eqOn_of_rotation (huniq g hgext) hdg hd0)

/-! ### Lemma 5.2 -/

/-- Integration of the square of a radial function over the disc, in polar coordinates. -/
lemma lintegral_ball_radial_sq {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (g ‖z‖ ^ 2) =
      ENNReal.ofReal (2 * π * ∫ r in (0 : ℝ)..1, g r ^ 2 * r) := by
  have h := lintegral_radial_mul_deriv_sq (F := id) differentiableOn_id hg
  simp only [deriv_id, norm_one, one_pow, mul_one] at h
  have hid : ∀ n : ℕ, n ≠ 1 → iteratedDeriv n (id : ℂ → ℂ) 0 = 0 := by
    intro n hn
    rw [iteratedDeriv_id]
    split_ifs
    · rfl
    · rfl
  rw [h, tsum_eq_single 1 fun n hn ↦ by simp [hid n hn]]
  simp [iteratedDeriv_one]

/-- The smoothed positive part: it is smooth, it vanishes up to `ε`, its derivative is in
`[0, 1]`, and it differs from the identity by at most `2 ε` on the positive half line. -/
lemma exists_smooth_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ y ≤ ε, χ y = 0) ∧
      (∀ y, 0 ≤ deriv χ y ∧ deriv χ y ≤ 1) ∧ ∀ y, 0 ≤ y → |χ y - y| ≤ 2 * ε := by
  set η : ℝ → ℝ := fun t ↦ Real.smoothTransition (t / ε - 1) with hη
  have hηs : ContDiff ℝ (⊤ : ℕ∞) η :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)
  have hηc : Continuous η := hηs.continuous
  have hη0 : ∀ t ≤ ε, η t = 0 := fun t ht ↦ by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_one hε]
    exact ht
  have hη1 : ∀ t, 2 * ε ≤ t → η t = 1 := fun t ht ↦ by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hε]
    linarith
  have hηI : ∀ a b : ℝ, IntervalIntegrable η volume a b := fun a b ↦ hηc.intervalIntegrable a b
  set χ : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, η t with hχ
  have hder : ∀ y, HasDerivAt χ (η y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hηI _ _)
      (hηc.stronglyMeasurableAtFilter _ _) hηc.continuousAt
  have hderiv : deriv χ = η := funext fun y ↦ (hder y).deriv
  have hzero : ∀ y ≤ ε, χ y = 0 := fun y hy ↦ by
    change ∫ t in (0 : ℝ)..y, η t = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
    · simp
    · intro t ht
      exact hη0 t (ht.2.trans (max_le hε.le hy))
  refine ⟨χ, ?_, hzero, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun y ↦ (hder y).differentiableAt, ?_⟩
    rw [hderiv]
    exact hηs
  · rw [hderiv]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hupper : χ y ≤ y := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hy (hηI 0 y)
      intervalIntegrable_const fun t _ ↦ Real.smoothTransition.le_one (t / ε - 1)
    simpa [hχ, hη] using h
  have hnn : ∀ b, 0 ≤ b → 0 ≤ χ b := fun b hb ↦
    intervalIntegral.integral_nonneg hb fun t _ ↦ Real.smoothTransition.nonneg _
  have hlower : y - 2 * ε ≤ χ y := by
    rcases le_total y (2 * ε) with h | h
    · linarith [hnn y hy]
    have hsplit : χ y = χ (2 * ε) + ∫ t in (2 * ε)..y, η t :=
      (intervalIntegral.integral_add_adjacent_intervals (hηI _ _) (hηI _ _)).symm
    have h1 : ∫ t in (2 * ε)..y, η t = y - 2 * ε := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le h] at ht
        exact hη1 t ht.1
    linarith [hnn (2 * ε) (by positivity)]
  rw [abs_le]
  constructor <;> linarith

/-- Smooth radial functions of the disc that vanish near the circle, approximate `J₀ (j₀ |z|)`
within `2 ε` and have no more energy than it. -/
private lemma exists_radial_approx {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ (∃ r < 1, ∀ t, r ≤ t → G t = 0) ∧
      (∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, |G (x ^ 2) - besselJZero (besselZero * x)| ≤ 2 * ε) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, (2 * x * deriv G (x ^ 2)) ^ 2 ≤
        (besselZero * deriv besselJZero (besselZero * x)) ^ 2 := by
  set j := besselZero
  have hj : 0 < j := isLeast_besselZero_aux.1.1
  have hJs : ContDiff ℝ (⊤ : ℕ∞) besselJZero := contDiff_besselJZero
  obtain ⟨H0, hH0, hJH⟩ := exists_besselJZero_eq
  set H : ℝ → ℝ := fun s ↦ H0 (j ^ 2 * s)
  have hHs : ContDiff ℝ (⊤ : ℕ∞) H := hH0.comp (contDiff_const.mul contDiff_id)
  have hHJ : ∀ r : ℝ, H (r ^ 2) = besselJZero (j * r) := fun r ↦ by
    rw [hJH, mul_pow]
  have hH1 : H 1 = 0 := by
    have h := hHJ 1
    rw [one_pow, mul_one] at h
    rw [h]
    exact isLeast_besselZero_aux.1.2
  have hH00 : H 0 = 1 := by
    have h := hHJ 0
    rw [zero_pow two_ne_zero, mul_zero, besselJZero_zero] at h
    exact h
  have hHd : Differentiable ℝ H := hHs.differentiable (by simp)
  have hHder : ∀ r : ℝ, 2 * r * deriv H (r ^ 2) = j * deriv besselJZero (j * r) := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ ↦ H (t ^ 2)) (deriv H (r ^ 2) * (2 * r)) r := by
      have := (hHd (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun t : ℝ ↦ besselJZero (j * t))
        (deriv besselJZero (j * r) * j) r := by
      have h3 : HasDerivAt (fun t : ℝ ↦ j * t) j r := by
        simpa using (hasDerivAt_id r).const_mul j
      exact ((hJs.differentiable (by simp)) (j * r)).hasDerivAt.comp r h3
    rw [funext hHJ] at h1
    have := h1.unique h2
    linarith
  obtain ⟨χ, hχs, hχ0, hχd, hχ⟩ := exists_smooth_cutoff hε0
  set G : ℝ → ℝ := fun s ↦ if s < 1 then χ (H s) else 0 with hGdef
  obtain ⟨δ, hδ, hδH⟩ := Metric.eventually_nhds_iff.1
    ((hHs.continuous.tendsto 1).eventually_lt_const (u := ε) (by rwa [hH1]))
  set r : ℝ := 1 - min δ 1 / 2 with hr
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  have hr1 : r < 1 := by rw [hr]; linarith
  have hGr : ∀ t, r ≤ t → G t = 0 := by
    intro t ht
    rcases lt_or_ge t 1 with h | h
    · simp only [hGdef, ite_eq_left h]
      refine hχ0 _ (hδH ?_).le
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor
      · linarith
      · linarith [min_le_left δ 1]
    · simp [hGdef, h.not_gt]
  have hGlt : ∀ s < 1, G =ᶠ[𝓝 s] fun s ↦ χ (H s) := fun s hs ↦ by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact ite_eq_left ht
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := by
    refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
    rcases lt_or_ge s 1 with h | h
    · exact (hχs.comp hHs).contDiffAt.congr_of_eventuallyEq (hGlt s h)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (hr1.trans_le h)] with t ht
      exact hGr t (le_of_lt ht)
  have hG0 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 3 / 4 < H t :=
      nhdsWithin_le_nhds (hHs.continuous.continuousAt.eventually_const_lt (by
        rw [hH00]; norm_num))
    obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨t, ht', ?_⟩
    simp only [hGdef, ite_eq_left ht'.2]
    have := (abs_le.1 (hχ (H t) (by linarith))).1
    exact (by linarith : (0 : ℝ) < χ (H t)).ne'
  have hx1 : ∀ x ∈ Ico (0 : ℝ) 1, x ^ 2 < 1 := fun x hx ↦
    pow_lt_one₀ hx.1 hx.2 two_ne_zero
  refine ⟨G, hGs, ⟨r, hr1, hGr⟩, hG0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [hGdef, ite_eq_left (hx1 x hx), ← hHJ]
    refine hχ _ ?_
    rw [hHJ]
    exact (besselJZero_pos (mul_nonneg hj.le hx.1) (mul_lt_of_lt_one_right hj hx.2)).le
  rw [← hHder x, (hGlt _ (hx1 x hx)).deriv_eq]
  have hcomp : deriv (fun s ↦ χ (H s)) (x ^ 2) = deriv χ (H (x ^ 2)) * deriv H (x ^ 2) :=
    ((hχs.differentiable (by simp) _).hasDerivAt.comp _ (hHd _).hasDerivAt).deriv
  rw [hcomp]
  refine sq_le_sq.2 ?_
  rw [abs_mul, abs_mul (2 * x), abs_mul (deriv χ _)]
  gcongr
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [abs_of_nonneg (hχd _).1]
  exact (hχd _).2

/-- The inequality of Lemma 5.2 with the test function replaced by `J₀ (j₀ |z|)`. -/
lemma dirichletEigenvalue_mul_lintegral_le {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) :
    dirichletEigenvalue D * ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (besselJZero (besselZero * ‖z‖) ^ 2 * ‖deriv F z‖ ^ 2) ≤
      ENNReal.ofReal (besselZero ^ 2) * ENNReal.ofReal
        (2 * π * ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r) := by
  set j := besselZero
  have hJ'c : Continuous (deriv besselJZero) :=
    (contDiff_besselJZero (n := (⊤ : ℕ∞))).continuous_deriv (by exact_mod_cast le_top)
  -- the radial test functions
  set R := ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((j * deriv besselJZero (j * ‖z‖)) ^ 2)
    with hR
  have hRval : R = ENNReal.ofReal (j ^ 2) * ENNReal.ofReal
      (2 * π * ∫ r in (0 : ℝ)..1, besselJZero (j * r) ^ 2 * r) := by
    have h := lintegral_ball_radial_sq (g := fun r ↦ j * deriv besselJZero (j * r))
      (by fun_prop)
    rw [hR, h, ← ENNReal.ofReal_mul (sq_nonneg j)]
    congr 1
    simp_rw [mul_pow, mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_deriv_besselJZero_sq]
    ring
  have key : ∀ k : ℕ, ∃ G : ℝ → ℝ, Continuous G ∧
      (∀ x ∈ Ico (0 : ℝ) 1, |G (x ^ 2) - besselJZero (j * x)| ≤ 2 * (1 / (k + 4))) ∧
      dirichletEigenvalue D * ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (G (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) ≤ R := by
    intro k
    have hε4 : (1 : ℝ) / (k + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
    obtain ⟨G, hGs, ⟨r, hr1, hGr⟩, hG0, hGJ, hGd⟩ :=
      exists_radial_approx (by positivity) hε4
    refine ⟨G, hGs.continuous, hGJ, ?_⟩
    refine (dirichletEigenvalue_mul_le_of_radial hF hbij hGs hr1 hGr hG0).trans ?_
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    exact hGd _ ⟨norm_nonneg _, mem_ball_zero_iff.1 hz⟩
  choose G hGc hGH hGR using key
  rw [← hRval]
  rcases eq_or_ne (dirichletEigenvalue D) 0 with h0 | h0
  · simp [h0]
  have hRtop : R ≠ ⊤ := hRval ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set A : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ z in ball (0 : ℂ) 1,
    ENNReal.ofReal (G k (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2)
  have hAR : ∀ k, A k ≤ R / dirichletEigenvalue D := fun k ↦ by
    refine (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inr hRtop)).2 ?_
    rw [mul_comm]
    exact hGR k
  -- passage to the limit
  set I : ℝ≥0∞ := ∫⁻ z in ball (0 : ℂ) 1,
    ENNReal.ofReal (besselJZero (j * ‖z‖) ^ 2 * ‖deriv F z‖ ^ 2)
  have hlim : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun k ↦ ENNReal.ofReal (G k (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (besselJZero (j * ‖z‖) ^ 2 * ‖deriv F z‖ ^ 2))) := by
    intro z hz
    have h1 : Tendsto (fun k ↦ G k (‖z‖ ^ 2)) atTop (𝓝 (besselJZero (j * ‖z‖))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hGH k _ ⟨norm_nonneg _, mem_ball_zero_iff.1 hz⟩) ?_)
      have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) := by
        have := (tendsto_add_atTop_iff_nat 4).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
        simpa using this
      simpa using h2.const_mul 2
    exact ENNReal.tendsto_ofReal ((h1.pow 2).mul_const _)
  have hmeas : ∀ k, Measurable
      fun z : ℂ ↦ ENNReal.ofReal (G k (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) := fun k ↦
    ((((hGc k).measurable.comp (measurable_norm.pow_const 2)).pow_const 2).mul
      ((measurable_deriv F).norm.pow_const 2)).ennreal_ofReal
  have hIA : I ≤ liminf A atTop := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le hmeas)
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    exact (hlim z hz).liminf_eq.symm
  have hIR : I ≤ R / dirichletEigenvalue D :=
    hIA.trans (liminf_le_of_frequently_le' (Frequently.of_forall hAR))
  rw [mul_comm]
  exact ENNReal.mul_le_of_le_div hIR

/-- **Lemma 5.2**, with the coefficients of the map. -/
lemma dirichletEigenvalue_mul_tsum_le {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) :
    dirichletEigenvalue D *
        ∑' n : ℕ, ENNReal.ofReal (‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 * besselDelta n) ≤
      ENNReal.ofReal (besselZero ^ 2) := by
  set I0 := ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r with hI0
  have hI0pos : 0 < I0 := integral_besselJZero_sq_pos
  have hc : Continuous besselJZero := (contDiff_besselJZero (n := 0)).continuous
  set c := ENNReal.ofReal (2 * π * I0) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hser : ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (besselJZero (besselZero * ‖z‖) ^ 2 * ‖deriv F z‖ ^ 2) =
      c * ∑' n : ℕ, ENNReal.ofReal
        (‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 * besselDelta n) := by
    rw [lintegral_radial_mul_deriv_sq (g := fun r ↦ besselJZero (besselZero * r)) hF
      (by fun_prop), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hcdef, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [besselDelta, ← hI0]
    field_simp
  have h := dirichletEigenvalue_mul_lintegral_le hF hbij
  rw [hser, ← hI0, ← hcdef, mul_left_comm, mul_comm (ENNReal.ofReal _) c] at h
  exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 h

/-! ### Lemma 5.3 and the inequalities (5.2), (5.3) -/

/-- **Lemma 5.3**, by exhaustion of the domain with the images of smaller discs. -/
lemma lintegral_exitTime_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ}
    {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) :
    ∫⁻ ω, exitTime B (F 0) D ω ∂P =
      2⁻¹ * ∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ₑ ^ 2 := by
  set r : ℕ → ℝ := fun k ↦ 1 - 1 / (k + 2) with hr
  have hrm : Monotone r := fun i j hij ↦ by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) 1
  have hr01 : ∀ k, r k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [k.cast_nonneg (α := ℝ)])
    have h2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by simp only [hr]; linarith, by simp only [hr]; linarith⟩
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      simpa using this
    have := h2.const_sub 1
    rw [sub_zero] at this
    exact this
  have hsub : ∀ k, ball (0 : ℂ) (r k) ⊆ ball 0 1 := fun k ↦ ball_subset_ball (hr01 k).2.le
  have hopen : ∀ k, IsOpen (F '' ball 0 (r k)) := fun k ↦
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (hF.mono (hsub k))
      (hbij.injOn.mono (hsub k))
  have hmono : Monotone fun k ↦ F '' ball 0 (r k) := fun i j hij ↦
    image_mono (ball_subset_ball (hrm hij))
  have hD : ⋃ k, F '' ball 0 (r k) = D := by
    rw [← hbij.image_eq, ← image_iUnion]
    congr 1
    refine subset_antisymm (iUnion_subset hsub) fun z hz ↦ ?_
    obtain ⟨k, hk⟩ := (hrlim.eventually_const_lt (mem_ball_zero_iff.1 hz)).exists
    exact mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 hk⟩
  rw [← hD, hB.lintegral_exitTime_iUnion hopen hmono]
  simp_rw [hB.lintegral_exitTime_ball hF hbij.injOn (hr01 _)]
  rw [← ENNReal.mul_iSup]
  congr 1
  set a : ℕ → ℝ := fun n ↦ ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖
  set t : ℕ → ℕ → ℝ≥0∞ := fun k n ↦ ENNReal.ofReal (a n ^ 2 * r k ^ (2 * (n + 1)))
  have htm : ∀ n, Monotone fun k ↦ t k n := fun n i j hij ↦ by
    have := (hr01 i).1.le
    have := hrm hij
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have htsup : ∀ n, ⨆ k, t k n = ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ₑ ^ 2 := by
    intro n
    refine iSup_eq_of_tendsto (htm n) ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.tendsto_ofReal ?_
    have := (hrlim.pow (2 * (n + 1))).const_mul (a n ^ 2)
    rwa [one_pow, mul_one] at this
  change ⨆ k, ∑' n, t k n = _
  simp_rw [← htsup, tsum_eq_iSup_sum]
  rw [iSup_comm]
  exact iSup_congr fun s ↦ (ENNReal.finsetSum_iSup_of_monotone htm).symm

/-- **Inequality (5.2)**, with the constant `32`. -/
lemma iSup_lintegral_exitTime_le {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ}
    {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ} (hD : IsOpen D)
    (hs : IsSimplyConnected D) :
    ⨆ z ∈ D, ∫⁻ ω, exitTime B z D ω ∂P ≤ (32 : ℝ≥0) * inradius D ^ 2 := by
  rcases eq_or_ne D univ with h | h
  · rw [h, inradius_univ, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simp)]
    exact le_top
  refine iSup₂_le fun z hz ↦ ?_
  obtain ⟨F, hF, hbij, rfl⟩ := exists_conformal hD hs h hz
  rw [lintegral_exitTime_eq_tsum hB hF hbij]
  refine (mul_le_mul_right (tsum_coeff_sq_le hF hbij) _).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [show (64 : ℝ≥0∞) = 2 * 32 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  norm_num

/-- **Inequality (5.3)** with `𝒰 ≥ 1 / 4`. -/
lemma one_div_four_le_blochLandau_and_mul_le :
    1 / 4 ≤ blochLandau ∧ blochLandau ≠ ⊤ ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
        blochLandau * ‖deriv f 0‖ₑ ≤ inradius (f '' ball 0 1) := by
  refine ⟨?_, ?_, fun f hf hi ↦ ?_⟩
  · refine le_iInf fun f ↦ le_iInf fun hf ↦ le_iInf fun hi ↦ ?_
    have hd : deriv f 0 ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hi (mem_ball_self one_pos)
    refine (ENNReal.le_div_iff_mul_le (Or.inl (eNorm_ne_zero.2 hd)) (Or.inl eNorm_ne_top)).2 ?_
    have h4 : (1 / 4 : ℝ≥0∞) * ‖deriv f 0‖ₑ = ((‖deriv f 0‖₊ / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div four_ne_zero, one_div, ENNReal.coe_ofNat, ENNReal.div_eq_inv_mul,
        eNorm_eq_nnNorm]
    rw [h4]
    refine le_iSup_of_le (f 0) (le_iSup_of_le (‖deriv f 0‖₊ / 4) (le_iSup_of_le ?_ le_rfl))
    simpa using ball_subset_image hf hi
  · have h1 : inradius (ball (0 : ℂ) 1) ≤ 1 := by
      refine iSup_le fun z ↦ iSup_le fun r ↦ iSup_le fun h ↦ ?_
      rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, NNReal.coe_one]
      refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
      rcases lt_or_ge t 0 with h0 | h0
      · linarith
      have hmem : ∀ w : ℂ, ‖w‖ = t → ‖z + w‖ < 1 := fun w hw ↦ by
        refine mem_ball_zero_iff.1 (h ?_)
        rwa [mem_ball_iff_norm, add_sub_cancel_left, hw]
      have h2 := hmem t (by simp [abs_of_nonneg h0])
      have h3 := hmem (-t) (by simp [abs_of_nonneg h0])
      have h4 := norm_sub_le (z + t) (z + -t)
      rw [show z + (t : ℂ) - (z + -t) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h4
      linarith
    have h2 : blochLandau ≤ 1 := by
      refine iInf_le_of_le id (iInf_le_of_le differentiableOn_id (iInf_le_of_le (injOn_id _) ?_))
      simpa using h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h2
  · exact ENNReal.mul_le_of_le_div (iInf_le_of_le f (iInf_le_of_le hf (iInf_le _ hi)))

/-! ### Proposition 5.4 -/

/-- `z φ z` in the punctured plane: it has no pole at the origin. -/
lemma mul_phi {R : ℝ} (hR : R ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    z * phi R z = (-(1 - z / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 - z * psi R 1) /
      (‖psi R (-8) - psi R 1‖ : ℂ) := by
  have : (R : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hR)
  have h : z * psi R z = -(1 - z / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 := by
    unfold psi koebe
    rw [div_div_eq_mul_div]
    field_simp
  rw [phi, ← mul_div_assoc, mul_sub, h]

/-- `φ` is holomorphic in the punctured disc of radius `R³`. -/
lemma differentiableOn_phi {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (phi R) (ball 0 (R ^ 3) \ {0}) := by
  intro z hz
  have hR3 : (R : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hR.ne')
  have hz0 : z ≠ 0 := hz.2
  have hz1 : (R : ℂ) ^ 3 - z ≠ 0 := by
    intro h
    have h1 := mem_ball_zero_iff.1 hz.1
    rw [← sub_eq_zero.1 h, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at h1
    exact h1.false
  have h1 : 1 - z / (R : ℂ) ^ 3 ≠ 0 := by
    rw [one_sub_div hR3]
    exact div_ne_zero hz1 hR3
  have hk : koebe (z / (R : ℂ) ^ 3) ≠ 0 :=
    div_ne_zero (div_ne_zero hz0 hR3) (pow_ne_zero 2 h1)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold phi psi
  have h2 : DifferentiableAt ℂ (fun w ↦ koebe (w / (R : ℂ) ^ 3)) z := by
    unfold koebe
    exact (differentiableAt_id.div_const _).div
      (((differentiableAt_const _).sub (differentiableAt_id.div_const _)).pow 2)
      (pow_ne_zero 2 h1)
  exact (((differentiableAt_const _).div h2 hk).sub_const _).div_const _

/-- Two conformal maps of the disc onto the same domain that fix the origin: the derivative of one
of them at the origin is at most that of the other. -/
lemma norm_deriv_le_of_bijOn {f g : ℂ → ℂ} {D : Set ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hfb : BijOn f (ball 0 1) D)
    (hgb : BijOn g (ball 0 1) D) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ‖deriv g 0‖ ≤ ‖deriv f 0‖ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set h : ℂ → ℂ := Function.invFunOn f (ball 0 1) ∘ g
  have hex : ∀ z ∈ ball (0 : ℂ) 1, ∃ w ∈ ball (0 : ℂ) 1, f w = g z := fun z hz ↦ by
    have := hgb.mapsTo hz
    rwa [← hfb.image_eq] at this
  have hinv : DifferentiableOn ℂ (Function.invFunOn f (ball 0 1)) D :=
    hfb.image_eq ▸ DifferentiableOn.invFunOn hf isOpen_ball hfb.injOn
  have hd : DifferentiableOn ℂ h (ball 0 1) := hinv.comp hg hgb.mapsTo
  have h0 : h 0 = 0 := by
    change Function.invFunOn f (ball 0 1) (g 0) = 0
    rw [hg0]
    have h := hfb.injOn.leftInvOn_invFunOn h00
    rwa [hf0] at h
  have hmaps : MapsTo h (ball 0 1) (closedBall (h 0) 1) := fun z hz ↦ by
    rw [h0]
    exact ball_subset_closedBall (Function.invFunOn_mem (hex z hz))
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmaps one_pos
  have hcomp : f ∘ h =ᶠ[𝓝 0] g := eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦
    Function.invFunOn_eq (hex z hz)
  have hdf : HasDerivAt f (deriv f 0) (h 0) := by
    rw [h0]
    exact (hf.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hdh := (hd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hchain := (HasDerivAt.comp 0 hdf hdh).congr_of_eventuallyEq hcomp.symm
  rw [hchain.deriv, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hle

/-- If `g F = (-(1 - g / R³)² R³ - g p) / μ` with `F` an exterior map and `g → 0` at the origin,
then `g' 0 = -R³ / (μ c)`, where `c` is the residue of `F`. -/
private lemma deriv_eq_of_mul_exterior {R c : ℝ} {F g : ℂ → ℂ} {p μ : ℂ} (hc : 0 < c)
    (hF : IsExteriorMap F c) (hgd : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hgt : Tendsto g (𝓝[≠] 0) (𝓝 0))
    (hprod : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      g z * F z = (-(1 - g z / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 - g z * p) / μ)
    (hF0 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z ≠ 0) :
    deriv g 0 = -((R : ℂ) ^ 3) / (μ * (c : ℂ)) := by
  have hpunct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)) self_mem_nhdsWithin
  have hslope : Tendsto (fun z ↦ g z / z) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    have h := (hgd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.tendsto_slope
    refine h.congr fun z ↦ ?_
    rw [slope_def_field, hg0, sub_zero, sub_zero]
  obtain ⟨-, h, hh, hFh⟩ := hF.hasSimplePole
  have hzF : Tendsto (fun z ↦ z * F z) (𝓝[≠] 0) (𝓝 (c : ℂ)) := by
    have h1 : Tendsto (fun z ↦ (c : ℂ) + z * h z) (𝓝[≠] 0) (𝓝 ((c : ℂ) + 0 * h 0)) :=
      (tendsto_const_nhds.add (continuousAt_id.mul
        (hh.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt)).mono_left
        nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpunct] with z hz
    have hz0 : z ≠ 0 := hz.2
    rw [hFh z hz]
    field_simp
  have hgF : Tendsto (fun z ↦ g z * F z) (𝓝[≠] 0) (𝓝 (-((R : ℂ) ^ 3) / μ)) := by
    have h1 : Tendsto (fun z ↦ (-(1 - g z / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 - g z * p) / μ)
        (𝓝[≠] 0) (𝓝 ((-(1 - 0 / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 - 0 * p) / μ)) :=
      (((((hgt.div_const _).const_sub 1).pow 2).neg.mul_const _).sub
        (hgt.mul_const _)).div_const _
    simp only [zero_div, sub_zero, one_pow, neg_mul, one_mul, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hpunct] with z hz
    rw [hprod z hz, neg_mul]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h2 := hgF.div hzF hc0
  rw [← div_div]
  refine tendsto_nhds_unique hslope (h2.congr' ?_)
  filter_upwards [hpunct] with z hz
  rw [Pi.div_apply, mul_div_mul_right _ _ (hF0 z hz)]

/-- If `g F = (-(1 - g / R³)² R³ - g p) / μ` with `|g| ≤ R³` and `F → ∞` at the origin, then
`g → 0` at the origin. -/
private lemma tendsto_zero_of_mul_exterior {R : ℝ} (hR : 0 < R) {F g : ℂ → ℂ} {p μ : ℂ}
    (hF : Tendsto (fun z ↦ ‖F z‖) (𝓝[≠] 0) atTop)
    (hg : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖g z‖ ≤ R ^ 3)
    (hprod : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      g z * F z = (-(1 - g z / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 - g z * p) / μ) :
    Tendsto g (𝓝[≠] 0) (𝓝 0) := by
  have hpunct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)) self_mem_nhdsWithin
  set M : ℝ := (4 * R ^ 3 + R ^ 3 * ‖p‖) / ‖μ‖
  refine squeeze_zero_norm' ?_ (hF.const_div_atTop M)
  filter_upwards [hpunct, hF.eventually_gt_atTop 0] with z hz hFz
  rw [le_div_iff₀ hFz, ← norm_mul, hprod z hz, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hu : ‖g z‖ ≤ R ^ 3 := hg z hz
  have hR3 : ‖(R : ℂ) ^ 3‖ = R ^ 3 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have h1 : ‖1 - g z / (R : ℂ) ^ 3‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, hR3]
    have : ‖g z‖ / R ^ 3 ≤ 1 := (div_le_one (by positivity)).2 hu
    linarith
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, norm_pow, hR3]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [norm_nonneg (1 - g z / (R : ℂ) ^ 3)]
  · rw [norm_mul]
    gcongr

/-- The map `g = φ⁻¹ ∘ F` of the disc, where `F` is the exterior map of the extremal continuum of
the six points: its image is the domain `Ω` of the proof of Proposition 5.4. -/
lemma exists_omega_map {R : ℝ} (hR : 2 < R) {z₁ z₂ : ℂ} {K : Set ℂ}
    (hK : IsExtremalContinuum (sixPoints R z₁ z₂) K) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ InjOn g (ball 0 1) ∧ g 0 = 0 ∧
      g '' ball 0 1 = {u | ‖u‖ < R ^ 3 ∧ (u = 0 ∨ phi R u ∉ K)} ∧
      deriv g 0 = -((R : ℂ) ^ 3) /
        ((‖psi R (-8) - psi R 1‖ : ℂ) * (logCapacity K : ℂ)) := by
  have hR0 : 0 < R := two_pos.trans hR
  have hE : (sixPoints R z₁ z₂).Finite := by
    unfold sixPoints
    exact Set.toFinite _
  have hEn : (sixPoints R z₁ z₂).Nontrivial :=
    ⟨0, by simp [sixPoints], 1, by simp [sixPoints], zero_ne_one⟩
  obtain ⟨F, c, hc, hF, hFK, hcap⟩ := hK.exists_isExteriorMap hEn
  have hKF : K = omitted F := (hK.exists_isExteriorWelding hE hEn hF hFK).1
  have hFim : F '' (ball 0 1 \ {0}) = Kᶜ := by
    rw [hKF, omitted, compl_compl]
  obtain ⟨s, t, hs, -, ht, hφ⟩ := phi_bijOn hR
  set S : Set ℂ := ball 0 (R ^ 3) \ {0}
  set T : Set ℂ := ((fun x : ℝ ↦ (x : ℂ)) '' Icc s t)ᶜ
  have hSo : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  set μ : ℝ := ‖psi R (-8) - psi R 1‖
  have hFT : MapsTo F (ball 0 1 \ {0}) T := by
    rintro z hz ⟨x, hx, hxz⟩
    have h1 : F z ∈ Kᶜ := hFim ▸ mem_image_of_mem F hz
    exact h1 (hxz ▸ segment_subset hK x ⟨hs.le.trans hx.1, hx.2.trans ht.le⟩)
  set ψ := Function.invFunOn (phi R) S
  set g : ℂ → ℂ := fun z ↦ if z = 0 then 0 else ψ (F z)
  have hg0 : g 0 = 0 := ite_eq_left rfl
  have hgz : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z = ψ (F z) := fun z hz ↦ ite_eq_right hz.2
  have hex : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∃ u ∈ S, phi R u = F z := fun z hz ↦
    hφ.surjOn (hFT hz)
  have hgS : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z ∈ S ∧ phi R (g z) = F z := fun z hz ↦ by
    rw [hgz z hz]
    exact ⟨Function.invFunOn_mem (hex z hz), Function.invFunOn_eq (hex z hz)⟩
  have hψd : DifferentiableOn ℂ ψ T :=
    hφ.image_eq ▸ DifferentiableOn.invFunOn (differentiableOn_phi hR0) hSo hφ.injOn
  -- the values of `g z * F z`
  have hprod : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z * F z =
      (-(1 - g z / (R : ℂ) ^ 3) ^ 2 * (R : ℂ) ^ 3 - g z * psi R 1) / (μ : ℂ) := fun z hz ↦ by
    rw [← (hgS z hz).2]
    exact mul_phi hR0.ne' (hgS z hz).1.2
  have hFinf : Tendsto (fun z ↦ ‖F z‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_cobounded_atTop.comp hF.tendsto_zero
  have hgt : Tendsto g (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_of_mul_exterior hR0 hFinf
      (fun z hz ↦ (mem_ball_zero_iff.1 (hgS z hz).1.1).le) hprod
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds 0 one_pos)).1 ⟨?_, ?_⟩
    · exact (hψd.comp hF.differentiableOn hFT).congr hgz
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg0]
      exact hgt
  refine ⟨g, hgd, ?_, hg0, ?_, ?_⟩
  · intro z hz w hw h
    rcases eq_or_ne z 0 with rfl | hz0
    · by_contra hw0
      exact (hgS w ⟨hw, Ne.symm hw0⟩).1.2 (h.symm.trans hg0)
    rcases eq_or_ne w 0 with rfl | hw0
    · exact absurd (h.trans hg0) (hgS z ⟨hz, hz0⟩).1.2
    refine hF.injOn ⟨hz, hz0⟩ ⟨hw, hw0⟩ ?_
    rw [← (hgS z ⟨hz, hz0⟩).2, ← (hgS w ⟨hw, hw0⟩).2, h]
  · ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [hg0]
        exact ⟨by rw [norm_zero]; positivity, Or.inl rfl⟩
      have h := hgS z ⟨hz, hz0⟩
      refine ⟨mem_ball_zero_iff.1 h.1.1, Or.inr ?_⟩
      rw [h.2]
      exact (hFim ▸ mem_image_of_mem F (show z ∈ ball (0 : ℂ) 1 \ {0} from ⟨hz, hz0⟩) :
        F z ∈ Kᶜ)
    · rintro ⟨hu, h⟩
      rcases eq_or_ne u 0 with rfl | hu0
      · exact ⟨0, mem_ball_self one_pos, hg0⟩
      have huS : u ∈ S := ⟨mem_ball_zero_iff.2 hu, hu0⟩
      obtain ⟨z, hz, hzu⟩ : phi R u ∈ F '' (ball 0 1 \ {0}) := by
        rw [hFim]
        exact h.resolve_left hu0
      refine ⟨z, hz.1, ?_⟩
      rw [hgz z hz, hzu]
      exact hφ.injOn.leftInvOn_invFunOn huS
  · rw [hcap]
    refine deriv_eq_of_mul_exterior hc hF hgd hg0 hgt hprod fun z hz h0 ↦ ?_
    have h1 : F z ∈ Kᶜ := hFim ▸ mem_image_of_mem F hz
    exact h1 (hK.subset (by simp [sixPoints, h0]))

/-- A conformal map of the disc onto `D_{w₁,w₂,R}` which is a cube root of the map onto `Ω`. -/
lemma exists_map_domainD {R : ℝ} (hR : 2 < R) {K : Set ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hinj : InjOn g (ball 0 1)) (hg0 : g 0 = 0)
    (him : g '' ball 0 1 = {u | ‖u‖ < R ^ 3 ∧ (u = 0 ∨ phi R u ∉ K)}) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ BijOn f (ball 0 1) (domainD R K) ∧
      f 0 = 0 ∧ deriv f 0 ^ 3 = deriv g 0 := by
  have hR0 : 0 < R := two_pos.trans hR
  obtain ⟨f, hf, hfi, hf0, hfg⟩ := exists_cube_root hg hinj hg0
  have hcube : ∀ z ∈ ball (0 : ℂ) 1, z ^ 3 ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) three_ne_zero
  have hmem : ∀ z : ℂ, z ∈ domainD R K ↔ z ^ 3 ∈ g '' ball 0 1 := fun z ↦ by
    rw [him]
    simp only [domainD, mem_ofPred_eq, norm_pow, pow_eq_zero_iff three_ne_zero,
      pow_lt_pow_iff_left₀ (norm_nonneg z) hR0.le three_ne_zero]
  refine ⟨f, hf, ⟨fun z hz ↦ ?_, hfi, fun z hz ↦ ?_⟩, hf0, ?_⟩
  · rw [hmem, hfg z hz]
    exact mem_image_of_mem g (hcube z hz)
  · obtain ⟨ζ, hζ, hζz⟩ := (hmem z).1 hz
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ζ three_pos
    have hη1 : ‖η‖ < 1 := by
      rw [← pow_lt_one_iff_of_nonneg (norm_nonneg η) three_ne_zero, ← norm_pow, hη]
      exact mem_ball_zero_iff.1 hζ
    rcases eq_or_ne η 0 with h0 | h0
    · have hz3 : z ^ 3 = 0 := by rw [← hζz, ← hη, h0, zero_pow three_ne_zero, hg0]
      exact ⟨0, mem_ball_self one_pos, by rw [hf0, (pow_eq_zero_iff three_ne_zero).1 hz3]⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3
    have hωn : ‖ω‖ = 1 := hω.norm'_eq_one three_ne_zero
    have hmemη : ∀ i : ℕ, ω ^ i * η ∈ ball (0 : ℂ) 1 := fun i ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hωn, one_pow, one_mul]
      exact hη1
    have hroot : ∀ i : ℕ, f (ω ^ i * η) ∈ (nthRoots 3 (z ^ 3)).toFinset := fun i ↦ by
      rw [Multiset.mem_toFinset, mem_nthRoots three_pos, hfg _ (hmemη i), mul_pow, ← pow_mul,
        mul_comm i 3, pow_mul, hω.pow_eq_one, one_pow, one_mul, hη, hζz]
    set s : Finset ℂ := (Finset.range 3).image fun i ↦ f (ω ^ i * η) with hs
    have hsub : s ⊆ (nthRoots 3 (z ^ 3)).toFinset :=
      Finset.image_subset_iff.2 fun i _ ↦ hroot i
    have hcard : s.card = 3 := by
      rw [hs, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj h
      exact hω.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
        (mul_right_cancel₀ h0 (hfi (hmemη i) (hmemη j) h))
    have heq : s = (nthRoots 3 (z ^ 3)).toFinset :=
      Finset.eq_of_subset_of_card_le hsub
        (by
          rw [hcard]
          exact (Multiset.toFinset_card_le _).trans (card_nthRoots 3 _))
    have hzs : z ∈ s := by
      rw [heq, Multiset.mem_toFinset, mem_nthRoots three_pos]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hzs
    exact ⟨_, hmemη i, hi⟩
  · have hfd := (hf.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.tendsto_slope
    have hgd := (hg.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt.tendsto_slope
    have hpow : Tendsto (fun z : ℂ ↦ z ^ 3) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_pow 3).tendsto' (0 : ℂ) 0 (zero_pow three_ne_zero)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact pow_ne_zero 3 hz
    refine tendsto_nhds_unique (hfd.pow 3) ((hgd.comp hpow).congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    simp only [Function.comp_apply, slope_def_field, hg0, hf0, sub_zero, div_pow, hfg z hz]

/-- **Proposition 5.4.** -/
lemma exists_domainD_map_and_norm_deriv {R : ℝ} (hR : 2 < R) {z₁ z₂ : ℂ} {K : Set ℂ}
    (hK : IsExtremalContinuum (sixPoints R z₁ z₂) K) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ BijOn f (ball 0 1) (domainD R K) ∧
      f 0 = 0) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → BijOn f (ball 0 1) (domainD R K) → f 0 = 0 →
      1 / ‖deriv f 0‖ =
        1 / R * (‖psi R (-8) - psi R 1‖ * logCapacity K) ^ (1 / 3 : ℝ) := by
  have hR0 : 0 < R := two_pos.trans hR
  obtain ⟨g, hg, hinj, hg0, him, hdg⟩ := exists_omega_map hR hK
  obtain ⟨f, hf, hfb, hf0, hf3⟩ := exists_map_domainD hR hg hinj hg0 him
  refine ⟨⟨f, hf, hfb, hf0⟩, fun f₁ hf₁ hfb₁ hf₁0 ↦ ?_⟩
  rw [le_antisymm (norm_deriv_le_of_bijOn hf hf₁ hfb hfb₁ hf0 hf₁0)
    (norm_deriv_le_of_bijOn hf₁ hf hfb₁ hfb hf₁0 hf0)]
  set μ : ℝ := ‖psi R (-8) - psi R 1‖ with hμ
  have hd0 : deriv f 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hfb.injOn (mem_ball_self one_pos)
  have hcap : 0 ≤ logCapacity K := logCapacity_nonneg K
  have hnorm : ‖deriv f 0‖ ^ 3 = R ^ 3 / (μ * logCapacity K) := by
    rw [← norm_pow, hf3, hdg, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR0.le,
      Real.norm_of_nonneg (hμ ▸ norm_nonneg _), Real.norm_of_nonneg hcap]
  refine (pow_left_inj₀ (by positivity) (by positivity) three_ne_zero).1 ?_
  have hroot : ((μ * logCapacity K) ^ (1 / 3 : ℝ)) ^ 3 = μ * logCapacity K := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (mul_nonneg (hμ ▸ norm_nonneg _) hcap) three_ne_zero
  rw [mul_pow, hroot, div_pow, div_pow, one_pow, hnorm, one_div_div]
  ring

end PolyaTchebotarev
