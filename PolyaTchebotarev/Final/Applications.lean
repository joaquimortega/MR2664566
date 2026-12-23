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
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Assembly of the continuity remark and of the applications

Helper lemmas for `PolyaTchebotarev.Main`: Remark 4.1, Lemmas 5.2 and 5.3, the inequalities
(5.2) and (5.3), and Proposition 5.4. See `blueprint/M28_Main.md`.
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

private lemma besselJZero_zero : besselJZero 0 = 1 := by
  unfold besselJZero
  rw [tsum_eq_single 0 fun k hk ↦ by simp [zero_pow (mul_ne_zero two_ne_zero hk)]]
  simp

private lemma besselJZero_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x < besselZero) :
    0 < besselJZero x := by
  have hc : Continuous besselJZero := (contDiff_besselJZero (n := 0)).continuous
  by_contra h
  have h0 : (0 : ℝ) ∈ Icc (besselJZero x) (besselJZero 0) := by
    rw [besselJZero_zero]
    exact ⟨not_lt.1 h, zero_le_one⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx0 hc.continuousOn h0
  have hy1 : 0 < y := by
    refine hy.1.lt_of_ne fun e ↦ ?_
    rw [← e, besselJZero_zero] at hy0
    exact one_ne_zero hy0
  exact (hy.2.trans_lt hx).not_ge (isLeast_besselZero_aux.2 ⟨hy1, hy0⟩)

/-- The norm of `J₀ (j₀ r)` in the unit disc, in polar coordinates, is positive. -/
lemma integral_besselJZero_sq_pos :
    0 < ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r := by
  have hc : Continuous besselJZero := (contDiff_besselJZero (n := 0)).continuous
  have hj := isLeast_besselZero_aux.1.1
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr ↦ ?_) one_pos
  have : 0 < besselJZero (besselZero * r) :=
    besselJZero_pos (mul_nonneg hj.le hr.1.le) (mul_lt_of_lt_one_right hj hr.2)
  have := hr.1
  positivity

/-- The inequality of Lemma 5.2 with the test function replaced by `J₀ (j₀ |z|)`. -/
lemma dirichletEigenvalue_mul_lintegral_le {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) :
    dirichletEigenvalue D * ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (besselJZero (besselZero * ‖z‖) ^ 2 * ‖deriv F z‖ ^ 2) ≤
      ENNReal.ofReal (besselZero ^ 2) * ENNReal.ofReal
        (2 * π * ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r) := by
  set j := besselZero
  have hj : 0 < j := isLeast_besselZero_aux.1.1
  have hJs : ContDiff ℝ (⊤ : ℕ∞) besselJZero := contDiff_besselJZero
  have hJ'c : Continuous (deriv besselJZero) :=
    hJs.continuous_deriv (by exact_mod_cast le_top)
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
      (∀ s ∈ Ico (0 : ℝ) 1, |G s - H s| ≤ 2 * (1 / (k + 4))) ∧
      dirichletEigenvalue D * ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (G (‖z‖ ^ 2) ^ 2 * ‖deriv F z‖ ^ 2) ≤ R := by
    intro k
    set ε : ℝ := 1 / (k + 4) with hε
    have hε0 : 0 < ε := by positivity
    have hε4 : ε ≤ 1 / 4 := by
      rw [hε]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])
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
    refine ⟨G, hGs.continuous, fun s hs ↦ ?_, ?_⟩
    · simp only [hGdef, ite_eq_left hs.2]
      refine hχ _ ?_
      have h := hHJ (Real.sqrt s)
      rw [Real.sq_sqrt hs.1] at h
      rw [h]
      refine (besselJZero_pos (mul_nonneg hj.le (Real.sqrt_nonneg s)) ?_).le
      exact mul_lt_of_lt_one_right hj
        ((Real.sqrt_lt' one_pos).2 (by simpa using hs.2))
    refine (dirichletEigenvalue_mul_le_of_radial hF hbij hGs hr1 hGr hG0).trans ?_
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    have hz1 : ‖z‖ ^ 2 < 1 := by
      have := mem_ball_zero_iff.1 hz
      nlinarith [norm_nonneg z]
    rw [← hHder ‖z‖, (hGlt _ hz1).deriv_eq]
    have hcomp : deriv (fun s ↦ χ (H s)) (‖z‖ ^ 2) =
        deriv χ (H (‖z‖ ^ 2)) * deriv H (‖z‖ ^ 2) :=
      ((hχs.differentiable (by simp) _).hasDerivAt.comp _ (hHd _).hasDerivAt).deriv
    rw [hcomp]
    refine sq_le_sq.2 ?_
    rw [abs_mul, abs_mul (2 * ‖z‖), abs_mul (deriv χ _)]
    gcongr
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (hχd _).1]
    exact (hχd _).2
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
    have hz1 : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 := by
      have := mem_ball_zero_iff.1 hz
      exact ⟨sq_nonneg _, by nlinarith [norm_nonneg z]⟩
    have h1 : Tendsto (fun k ↦ G k (‖z‖ ^ 2)) atTop (𝓝 (H (‖z‖ ^ 2))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hGH k _ hz1) ?_)
      have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) := by
        have := (tendsto_add_atTop_iff_nat 4).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
        simpa using this
      simpa using h2.const_mul 2
    rw [hHJ] at h1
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
  · have htop : inradius D = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      exact le_iSup_of_le 0 (le_iSup_of_le r (le_iSup_of_le (h ▸ subset_univ _) le_rfl))
    rw [htop, ENNReal.top_pow two_ne_zero, ENNReal.mul_top (by simp)]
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

end PolyaTchebotarev
