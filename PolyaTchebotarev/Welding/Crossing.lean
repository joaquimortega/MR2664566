/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Hilbert

/-!
# Analytic continuation across the intervals

If the boundary values `w` of `F(z) = c / z + ∑ a_m z^m` satisfy `w (s - θ) = w θ` on an arc
`(α, β)`, then `F z` inside the disc and `F (e^{is} / z)` outside are analytic continuations of each
other across the arc (`exists_crossing`). This is the step of the proof of Theorem 2.3 of the paper
that makes the boundary values analytic on the open intervals.

The continuation is the Cauchy integral over one period of the density `w θ - w (s - θ)`, plus
elementary terms. The density vanishes on the arc, so the integral is holomorphic in
`crossingDomain α β`; no relation between `α` and `β` is needed. The two sides are identified by
expanding the Cauchy kernel in a geometric series and computing the moments of the density from the
Fourier coefficients of `w`.

For `F` continuous up to the circle the boundary values have such a Fourier series
(`hasBoundaryCoeff_of_continuousOn`), which gives the versions `exists_crossing_of_continuousOn` and
`exists_crossing_of_differentiableOn`.

See `blueprint/M03_Crossing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The function `c / z + ∑ a_m z^m`. -/
def laurentMap (c : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ := c / z + ∑' m : ℕ, a m * z ^ m

/-- The plane without the origin and without the closed arc of the circle from `β` to `α + 2π`. -/
def crossingDomain (α β : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ∀ θ ∈ Icc β (α + 2 * π), z ≠ cis θ}

/-- The crossing domain is open. -/
lemma isOpen_crossingDomain (α β : ℝ) : IsOpen (crossingDomain α β) := by
  have h : crossingDomain α β = ({0} ∪ cis '' Icc β (α + 2 * π))ᶜ := by
    ext z
    simp only [crossingDomain, mem_ofPred_eq, mem_compl_iff, mem_union, mem_singleton_iff,
      mem_image, not_or, not_exists, not_and]
    exact and_congr_right fun _ ↦ forall₂_congr fun θ _ ↦ ne_comm
  rw [h]
  exact (isClosed_singleton.union (isCompact_Icc.image continuous_cis).isClosed).isOpen_compl

/-- The points `e^{iθ}` with `α < θ < β` are in the crossing domain. -/
lemma cis_mem_crossingDomain {α β θ : ℝ} (h : θ ∈ Ioo α β) :
    cis θ ∈ crossingDomain α β := by
  refine ⟨cis_ne_zero θ, fun φ hφ he ↦ ?_⟩
  have h1 : θ ∈ Ico θ (θ + 2 * π) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have h2 : φ ∈ Ico θ (θ + 2 * π) := ⟨by linarith [h.2, hφ.1], by linarith [h.1, hφ.2]⟩
  have := cis_injOn_Ico θ h1 h2 he
  linarith [h.2, hφ.1]

/-- The points of a ray `t z` tend to `z` as `t → 1`. -/
lemma tendsto_ofReal_mul (z : ℂ) {l : Filter ℝ} (hl : l ≤ 𝓝 1) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) * z) l (𝓝 z) := by
  have : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * z)) :=
    (Complex.continuous_ofReal.tendsto 1).mul_const _
  rw [Complex.ofReal_one, one_mul] at this
  exact this.mono_left hl

private lemma cis_pow (θ : ℝ) (n : ℕ) : cis θ ^ n = cis (n * θ) := by
  unfold cis
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

private lemma cis_mul_cis_neg (θ : ℝ) : cis θ * cis (-θ) = 1 := by
  rw [← cis_add, add_neg_cancel]
  simp [cis]

private lemma cis_neg_eq_inv (θ : ℝ) : cis (-θ) = (cis θ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (cis_mul_cis_neg θ)

private lemma periodic_cis_int (k : ℤ) : Function.Periodic (fun θ : ℝ ↦ cis (k * θ)) (2 * π) := by
  intro θ
  simp only [cis_eq_cis_iff]
  exact ⟨k, by ring⟩

private lemma norm_intervalIntegral_coeff_le {w : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    ‖∫ θ in a..b, w θ * cis (φ θ)‖ ≤ ∫ θ in a..b, ‖w θ‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
  simp [norm_cis]

private lemma intervalIntegrable_of_hasBoundaryCoeff {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ}
    (hw : HasBoundaryCoeff w c a) (t u : ℝ) : IntervalIntegrable w volume t u := by
  refine hw.periodic.intervalIntegrable₀ Real.two_pi_pos.ne' ?_ t u
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  exact hw.memLp.integrable one_le_two

/-- The integral over one period, with the reflected function. -/
private lemma integral_reflect {w : ℝ → ℂ} (hw : Function.Periodic w (2 * π)) (s α : ℝ) (k : ℤ) :
    ∫ θ in α..α + 2 * π, w (s - θ) * cis (k * θ)
      = cis (k * s) * ∫ u in (0 : ℝ)..2 * π, w u * cis ((-k : ℤ) * u) := by
  have h1 : ∀ θ, w (s - θ) * cis (k * θ)
      = (fun u ↦ cis (k * s) * (w u * cis ((-k : ℤ) * u))) (s - θ) := by
    intro θ
    have : cis (k * s) * cis ((-k : ℤ) * (s - θ)) = cis (k * θ) := by
      rw [← cis_add]
      congr 1
      push_cast
      ring
    rw [← this]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_left
    (fun u ↦ cis (k * s) * (w u * cis ((-k : ℤ) * u))),
    intervalIntegral.integral_const_mul]
  congr 1
  have hp : Function.Periodic (fun u ↦ w u * cis ((-k : ℤ) * u)) (2 * π) :=
    hw.mul (periodic_cis_int (-k))
  have h := hp.intervalIntegral_add_eq (s - (α + 2 * π)) 0
  rw [zero_add] at h
  rw [← h]
  congr 1
  ring

/-- Termwise integration of a geometric series. -/
private lemma hasSum_integral_geometric {v e : ℝ → ℂ} {a b : ℝ} {x : ℂ}
    (hv : IntervalIntegrable v volume a b) (he : Continuous e) (he1 : ∀ θ, ‖e θ‖ = 1)
    (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ n * ∫ θ in a..b, v θ * e θ ^ n)
      (∫ θ in a..b, v θ * (1 - x * e θ)⁻¹) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := a)
    (b := b) (F := fun n θ ↦ x ^ n * (v θ * e θ ^ n)) (f := fun θ ↦ v θ * (1 - x * e θ)⁻¹)
    (fun n θ ↦ ‖v θ‖ * ‖x‖ ^ n) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
  · simpa only [intervalIntegral.integral_const_mul] using h
  · exact ((hv.def'.aestronglyMeasurable.mul (he.pow n).aestronglyMeasurable).const_mul _)
  · refine ae_of_all _ fun θ _ ↦ le_of_eq ?_
    simp [he1, mul_comm]
  · exact ae_of_all _ fun θ _ ↦ (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left _
  · simp_rw [tsum_mul_left]
    exact hv.norm.mul_const _
  · refine ae_of_all _ fun θ _ ↦ ?_
    have hxe : ‖x * e θ‖ < 1 := by rwa [norm_mul, he1, mul_one]
    have := (hasSum_geometric_of_norm_lt_one hxe).mul_left (v θ)
    refine this.congr_fun fun n ↦ ?_
    ring

/-- A Cauchy integral is holomorphic off the set where its density lives. -/
private lemma differentiableAt_cauchy {u : ℝ → ℂ} {μ : Measure ℝ} (hu : Integrable u μ) {K : Set ℂ}
    (hK : IsClosed K) (hKne : K.Nonempty) (huK : ∀ᵐ θ ∂μ, u θ ≠ 0 → cis θ ∈ K) {z : ℂ}
    (hz : z ∉ K) : DifferentiableAt ℂ (fun x ↦ ∫ θ, u θ * (cis θ / (cis θ - x)) ∂μ) z := by
  set δ := infDist z K
  have hδ0 : 0 < δ := (hK.notMem_iff_infDist_pos hKne).1 hz
  have hfar : ∀ θ, cis θ ∈ K → ∀ x ∈ ball z (δ / 2), δ / 2 ≤ ‖cis θ - x‖ := by
    intro θ hθ x hx
    have h1 : δ ≤ dist z (cis θ) := infDist_le_dist_of_mem hθ
    have h2 := dist_triangle z x (cis θ)
    rw [mem_ball, dist_comm] at hx
    rw [← dist_eq_norm, dist_comm]
    linarith
  have hmeas : ∀ x : ℂ, AEStronglyMeasurable (fun θ ↦ u θ * (cis θ / (cis θ - x))) μ :=
    fun x ↦ hu.aestronglyMeasurable.mul (continuous_cis.measurable.div
      (continuous_cis.measurable.sub_const x)).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := z)
    (F := fun x θ ↦ u θ * (cis θ / (cis θ - x)))
    (F' := fun x θ ↦ u θ * (cis θ / (cis θ - x) ^ 2)) (bound := fun θ ↦ ‖u θ‖ * ((δ / 2) ^ 2)⁻¹)
    (ball_mem_nhds z (half_pos hδ0)) (Eventually.of_forall hmeas) ?_ ?_ ?_ (hu.norm.mul_const _) ?_
  · exact h.2.differentiableAt
  · refine (hu.norm.mul_const (δ / 2)⁻¹).mono' (hmeas z) ?_
    filter_upwards [huK] with θ hθ
    rcases eq_or_ne (u θ) 0 with h0 | h0
    · simp [h0]
    rw [norm_mul, norm_div, norm_cis, one_div]
    gcongr
    exact hfar θ (hθ h0) z (mem_ball_self (half_pos hδ0))
  · exact hu.aestronglyMeasurable.mul (continuous_cis.measurable.div
      ((continuous_cis.measurable.sub_const z).pow_const 2)).aestronglyMeasurable
  · filter_upwards [huK] with θ hθ x hx
    rcases eq_or_ne (u θ) 0 with h0 | h0
    · simp [h0]
    rw [norm_mul, norm_div, norm_cis, one_div, norm_pow]
    gcongr
    exact hfar θ (hθ h0) x hx
  · filter_upwards [huK] with θ hθ x hx
    rcases eq_or_ne (u θ) 0 with h0 | h0
    · simpa [h0] using hasDerivAt_const x (0 : ℂ)
    have hne : cis θ - x ≠ 0 := by
      rw [← norm_pos_iff]
      exact (half_pos hδ0).trans_le (hfar θ (hθ h0) x hx)
    have := ((hasDerivAt_const x (cis θ)).div ((hasDerivAt_id x).const_sub (cis θ)) hne).const_mul
      (u θ)
    exact this.congr_deriv (by simp)

/-- The Cauchy integral over one period of a density that vanishes on the arc `(α, β)` is
holomorphic in the crossing domain. -/
private lemma differentiableAt_cauchy_arc {v : ℝ → ℂ} {α β : ℝ}
    (hv : IntervalIntegrable v volume α (α + 2 * π)) (h0 : ∀ᵐ θ, α < θ → θ < β → v θ = 0) {z : ℂ}
    (hz : z ∈ crossingDomain α β) :
    DifferentiableAt ℂ (fun x ↦ ∫ θ in α..α + 2 * π, v θ * (cis θ / (cis θ - x))) z := by
  have hαle : α ≤ α + 2 * π := by linarith [Real.pi_pos]
  set u : ℝ → ℂ := (Ici β).indicator v with hu
  have hae : ∀ᵐ θ, θ ∈ uIoc α (α + 2 * π) → v θ = u θ := by
    filter_upwards [h0] with θ hθ hmem
    rw [uIoc_of_le hαle] at hmem
    by_cases hβθ : β ≤ θ
    · rw [hu, indicator_of_mem (mem_Ici.2 hβθ)]
    · rw [hu, indicator_of_notMem (by simpa using hβθ)]
      exact hθ hmem.1 (not_le.1 hβθ)
  have hCu : (fun x ↦ ∫ θ in α..α + 2 * π, v θ * (cis θ / (cis θ - x)))
      = fun x ↦ ∫ θ in Ioc α (α + 2 * π), u θ * (cis θ / (cis θ - x)) := by
    funext x
    rw [← intervalIntegral.integral_of_le hαle]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with θ hθ hmem
    rw [hθ hmem]
  rw [hCu]
  have huint : Integrable u (volume.restrict (Ioc α (α + 2 * π))) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαle).1 hv).indicator measurableSet_Ici
  by_cases hβ : β ≤ α + 2 * π
  · refine differentiableAt_cauchy huint (K := cis '' Icc β (α + 2 * π))
      (isCompact_Icc.image continuous_cis).isClosed ((nonempty_Icc.2 hβ).image _) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ h0
      exact ⟨θ, ⟨mem_Ici.1 (mem_of_indicator_ne_zero h0), hθ.2⟩, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact hz.2 θ hθ rfl
  · have h0 : (fun x ↦ ∫ θ in Ioc α (α + 2 * π), u θ * (cis θ / (cis θ - x))) = fun _ ↦ 0 := by
      funext x
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have : θ ∉ Ici β := fun h ↦ hβ ((mem_Ici.1 h).trans hθ.2)
      simp [hu, indicator_of_notMem this]
    rw [h0]
    exact differentiableAt_const 0

/-- The Fourier coefficients of nonnegative index of a function with boundary coefficients are
bounded, so that the power series converges in the disc. -/
private lemma summable_coeff_mul_pow {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a)
    {x : ℂ} (hx : ‖x‖ < 1) : Summable fun n ↦ a n * x ^ n := by
  have hbdd : ∀ n, ‖a n‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖w θ‖ := by
    intro n
    rw [← hw.coeff_nat n, norm_mul, norm_inv]
    have : ‖(2 * π : ℂ)‖ = 2 * π := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg Real.two_pi_pos.le]
    rw [this]
    gcongr
    exact norm_intervalIntegral_coeff_le Real.two_pi_pos.le _
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖w θ‖)) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  gcongr
  exact hbdd n

/-- The coefficient `(2π)⁻¹ ∫ w θ e^{inθ} dθ`, that is, the Fourier coefficient of index `-n`. -/
private def negCoeff (w : ℝ → ℂ) (n : ℕ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, w θ * cis (n * θ)

private lemma negCoeff_zero {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a) :
    negCoeff w 0 = a 0 := by
  have := hw.coeff_nat 0
  simpa [negCoeff] using this

private lemma negCoeff_one {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a) :
    negCoeff w 1 = c := by
  have := hw.coeff_neg_one
  simpa [negCoeff] using this

private lemma negCoeff_of_two_le {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a)
    {n : ℕ} (hn : 2 ≤ n) : negCoeff w n = 0 := by
  simp only [negCoeff, hw.coeff_neg n hn, mul_zero]

/-- The function `θ ↦ w (s - θ)` is integrable on every interval. -/
private lemma intervalIntegrable_reflect {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ}
    (hw : HasBoundaryCoeff w c a) (s t u : ℝ) :
    IntervalIntegrable (fun θ ↦ w (s - θ)) volume t u := by
  simpa using
    (intervalIntegrable_of_hasBoundaryCoeff hw (s - t) (s - u)).comp_sub_left s

/-- The moments of the density `w θ - w (s - θ)`. -/
private lemma integral_density_mul_cis {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ}
    (hw : HasBoundaryCoeff w c a) (s α : ℝ) (k : ℤ) :
    ∫ θ in α..α + 2 * π, (w θ - w (s - θ)) * cis (k * θ)
      = (∫ θ in (0 : ℝ)..2 * π, w θ * cis (k * θ))
        - cis (k * s) * ∫ θ in (0 : ℝ)..2 * π, w θ * cis ((-k : ℤ) * θ) := by
  have hwint := intervalIntegrable_of_hasBoundaryCoeff hw
  have hwsint := intervalIntegrable_reflect hw s
  have hc : Continuous fun θ : ℝ ↦ cis (k * θ) :=
    continuous_cis.comp (continuous_const.mul continuous_id)
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub ((hwint _ _).mul_continuousOn hc.continuousOn)
    ((hwsint _ _).mul_continuousOn hc.continuousOn), integral_reflect hw.periodic]
  congr 1
  have hp : Function.Periodic (fun u ↦ w u * cis (k * u)) (2 * π) :=
    hw.periodic.mul (periodic_cis_int k)
  simpa using hp.intervalIntegral_add_eq α 0

/-- The moments of the density against the powers of `e^{-iθ}`. -/
private lemma moment_density_neg {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a)
    (s α : ℝ) (n : ℕ) :
    (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (w θ - w (s - θ)) * cis (-θ) ^ n
      = a n - cis (-(n * s)) * negCoeff w n := by
  have h1 : ∀ θ : ℝ, cis (-θ) ^ n = cis ((-n : ℤ) * θ) := by
    intro θ
    rw [cis_pow]
    push_cast
    ring_nf
  simp_rw [h1]
  rw [integral_density_mul_cis hw, mul_sub]
  congr 1
  · rw [← hw.coeff_nat n]
    push_cast
    simp only [neg_mul]
  · simp only [negCoeff, neg_neg]
    push_cast
    rw [neg_mul]
    ring

/-- The moments of the density against the powers of `e^{iθ}`. -/
private lemma moment_density_pos {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a)
    (s α : ℝ) (n : ℕ) :
    (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (w θ - w (s - θ)) * cis θ ^ n
      = negCoeff w n - cis (n * s) * a n := by
  have h1 : ∀ θ : ℝ, cis θ ^ n = cis ((n : ℤ) * θ) := by
    intro θ
    rw [cis_pow]
    push_cast
    ring_nf
  simp_rw [h1]
  rw [integral_density_mul_cis hw, mul_sub, ← hw.coeff_nat n]
  simp only [negCoeff]
  push_cast
  simp only [neg_mul]
  ring

/-- The Cauchy integral of the density inside the disc. -/
private lemma cauchy_density_of_norm_lt {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ}
    (hw : HasBoundaryCoeff w c a) (s α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (w θ - w (s - θ)) * (cis θ / (cis θ - z))
      = (∑' n, a n * z ^ n) - a 0 - c * cis (-s) * z := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = fun θ ↦ w θ - w (s - θ) := ⟨_, rfl⟩
  have hvint : IntervalIntegrable v volume α (α + 2 * π) := by
    rw [hv]
    exact (intervalIntegrable_of_hasBoundaryCoeff hw _ _).sub (intervalIntegrable_reflect hw _ _ _)
  change (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (fun θ ↦ w θ - w (s - θ)) θ * _ = _
  rw [← hv]
  have hcis : Continuous fun θ : ℝ ↦ cis (-θ) := continuous_cis.comp continuous_neg
  have h1 := (hasSum_integral_geometric hvint hcis (fun θ ↦ norm_cis _) hz).mul_left
    (2 * π : ℂ)⁻¹
  have hCz : (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, v θ * (cis θ / (cis θ - z))
      = (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, v θ * (1 - z * cis (-θ))⁻¹ := by
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h0 := cis_ne_zero θ
    simp only [cis_neg_eq_inv]
    congr 1
    rw [← div_eq_mul_inv, one_sub_div h0, inv_div]
  rw [← hCz] at h1
  have h2 := ((summable_coeff_mul_pow hw hz).hasSum.sub (hasSum_pi_single (0 : ℕ) (a 0))).sub
    (hasSum_pi_single (1 : ℕ) (c * cis (-s) * z))
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rw [mul_left_comm, hv, moment_density_neg hw]
  match n with
  | 0 => simp [negCoeff_zero hw, cis]
  | 1 =>
    simp only [negCoeff_one hw, Nat.cast_one, one_mul, pow_one, ne_eq, one_ne_zero,
      not_false_eq_true,
      Pi.single_eq_of_ne, sub_zero, Pi.single_eq_same]
    ring
  | n + 2 =>
    rw [negCoeff_of_two_le hw (by omega), Pi.single_eq_of_ne (by omega),
      Pi.single_eq_of_ne (by omega)]
    ring

/-- The Cauchy integral of the density outside the disc. -/
private lemma cauchy_density_of_one_lt_norm {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ}
    (hw : HasBoundaryCoeff w c a) (s α : ℝ) {z : ℂ} (hz : 1 < ‖z‖) :
    (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (w θ - w (s - θ)) * (cis θ / (cis θ - z))
      = (∑' n, a n * (cis s / z) ^ n) - a 0 - c / z := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℂ, v = fun θ ↦ w θ - w (s - θ) := ⟨_, rfl⟩
  have hvint : IntervalIntegrable v volume α (α + 2 * π) := by
    rw [hv]
    exact (intervalIntegrable_of_hasBoundaryCoeff hw _ _).sub (intervalIntegrable_reflect hw _ _ _)
  change (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (fun θ ↦ w θ - w (s - θ)) θ * _ = _
  rw [← hv]
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hzi : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have h1 := ((hasSum_integral_geometric hvint continuous_cis norm_cis hzi).mul_left
    (2 * π : ℂ)⁻¹)
  have h1' := (hasSum_nat_add_iff' 1).2 h1
  have hCz : (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, v θ * (cis θ / (cis θ - z)) =
      -((2 * π : ℂ)⁻¹ * (∫ θ in α..α + 2 * π, v θ * (1 - z⁻¹ * cis θ)⁻¹)
      - ∑ i ∈ Finset.range 1,
        (2 * π : ℂ)⁻¹ * (z⁻¹ ^ i * ∫ θ in α..α + 2 * π, v θ * cis θ ^ i)) := by
    simp only [Finset.sum_range_one, pow_zero, one_mul, mul_one]
    rw [← mul_sub, ← mul_neg, ← intervalIntegral.integral_sub _ hvint,
      ← intervalIntegral.integral_neg]
    · congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hne : cis θ - z ≠ 0 := by
        rw [sub_ne_zero]
        rintro rfl
        rw [norm_cis] at hz
        exact lt_irrefl _ hz
      have hne' : z - cis θ ≠ 0 := by
        rw [sub_ne_zero]
        exact (sub_ne_zero.1 hne).symm
      have : (1 - z⁻¹ * cis θ)⁻¹ = z / (z - cis θ) := by
        rw [inv_mul_eq_div, one_sub_div hz0, inv_div]
      simp only [this]
      field_simp
      ring
    · refine hvint.mul_continuousOn (Continuous.continuousOn ?_)
      refine (continuous_const.sub (continuous_const.mul continuous_cis)).inv₀ fun θ h ↦ ?_
      have h' : (1 : ℂ) - z⁻¹ * cis θ = 0 := h
      have : ‖z⁻¹ * cis θ‖ = 1 := by rw [← sub_eq_zero.1 h', norm_one]
      rw [norm_mul, norm_cis, mul_one] at this
      exact hzi.ne this
  have hx : ‖cis s / z‖ < 1 := by
    rw [norm_div, norm_cis, one_div, ← norm_inv]
    exact hzi
  have h := (hasSum_nat_add_iff' 1).2 (summable_coeff_mul_pow hw hx).hasSum
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  have h2 := h.sub (hasSum_pi_single (0 : ℕ) (c / z))
  rw [hCz]
  refine (h1'.neg.unique (h2.congr_fun fun n ↦ ?_))
  rw [mul_left_comm, hv, moment_density_pos hw, div_pow, cis_pow, inv_pow]
  match n with
  | 0 =>
    simp only [zero_add, negCoeff_one hw, pow_one, Nat.cast_one, one_mul, Pi.single_eq_same]
    ring
  | n + 1 =>
    rw [negCoeff_of_two_le hw (by omega), Pi.single_eq_of_ne (by omega)]
    ring

/-- Analytic continuation across an arc, for square integrable boundary values. -/
theorem exists_crossing {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a) {s α β : ℝ}
    (hglue : ∀ᵐ θ, θ ∈ Ioo α β → w (s - θ) = w θ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain α β) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = laurentMap c a z) ∧
      ∀ z, 1 < ‖z‖ → G z = laurentMap c a (cis s / z) := by
  have hvint : IntervalIntegrable (fun θ ↦ w θ - w (s - θ)) volume α (α + 2 * π) :=
    (intervalIntegrable_of_hasBoundaryCoeff hw _ _).sub (intervalIntegrable_reflect hw _ _ _)
  obtain ⟨C, hC⟩ : ∃ C : ℂ → ℂ, C = fun z ↦
      (2 * π : ℂ)⁻¹ * ∫ θ in α..α + 2 * π, (w θ - w (s - θ)) * (cis θ / (cis θ - z)) := ⟨_, rfl⟩
  refine ⟨fun z ↦ C z + c / z + a 0 + c * cis (-s) * z, ?_, ?_, ?_⟩
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hCd : DifferentiableAt ℂ C z := by
      rw [hC]
      refine (differentiableAt_cauchy_arc hvint (β := β) ?_ hz).const_mul _
      filter_upwards [hglue] with θ hθ h1 h2
      simp only [hθ ⟨h1, h2⟩, sub_self]
    exact ((hCd.add ((differentiableAt_const c).div differentiableAt_id hz.1)).add_const
      (a 0)).add (differentiableAt_id.const_mul _)
  · rintro z ⟨hz, -⟩
    simp only [hC, cauchy_density_of_norm_lt hw s α (mem_ball_zero_iff.1 hz), laurentMap]
    ring
  · intro z hz
    have h4 : c / (cis s / z) = c * cis (-s) * z := by
      rw [cis_neg_eq_inv]
      field_simp [cis_ne_zero s]
    simp only [hC, cauchy_density_of_one_lt_norm hw s α hz, laurentMap, h4]
    ring

namespace HasSimplePole

variable {F : ℂ → ℂ} {c : ℂ}

/-- A function with a simple pole at the origin is analytic on the punctured disc. -/
lemma analyticAt (h : HasSimplePole F c) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    AnalyticAt ℂ F z := by
  obtain ⟨_, f, hf, hF⟩ := h
  have hd : DifferentiableOn ℂ (fun z ↦ c / z + f z) (ball 0 1 \ {0}) :=
    ((differentiableOn_const c).div differentiableOn_id
      fun z (hz : z ∈ ball (0 : ℂ) 1 \ {0}) ↦ hz.2).add
      (hf.mono sdiff_subset)
  have ho : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  exact (hd.congr hF).analyticAt (ho.mem_nhds ⟨mem_ball_zero_iff.2 h1, h0⟩)

/-- A function with a simple pole at the origin is not constant near any point of the punctured
disc. -/
lemma not_eventually_const (h : HasSimplePole F c) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1)
    (a : ℂ) : ¬ ∀ᶠ x in 𝓝 z, F x = a := by
  intro hc
  obtain ⟨hc0, f, hf, hF⟩ := h
  have hA : AnalyticOnNhd ℂ (fun x ↦ c + x * f x) (ball 0 1) :=
    ((differentiableOn_const c).add (differentiableOn_id.mul hf)).analyticOnNhd isOpen_ball
  have hB : AnalyticOnNhd ℂ (fun x : ℂ ↦ x * a) (ball 0 1) :=
    (differentiableOn_id.mul_const a).analyticOnNhd isOpen_ball
  have hz : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
  have he : (fun x ↦ c + x * f x) =ᶠ[𝓝 z] fun x ↦ x * a := by
    filter_upwards [hc, isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds h0] with x h2 h3 h4
    have h5 := hF x ⟨h3, h4⟩
    rw [h2] at h5
    rw [h5, mul_add, mul_div_cancel₀ _ h4]
  have := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_ball 0 1).isPreconnected hz he
    (mem_ball_self one_pos)
  exact hc0 (by simpa using this)

end HasSimplePole

private lemma integral_cis_int (j : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, cis (j * θ) = if j = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hj
  · subst hj
    simp [cis]
  have hjI : (j : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hj) I_ne_zero
  have : (fun θ : ℝ ↦ cis (j * θ)) = fun θ : ℝ ↦ cexp ((j : ℂ) * I * θ) := by
    funext θ
    unfold cis
    push_cast
    ring_nf
  rw [this, integral_exp_mul_complex hjI]
  have h1 : cexp ((j : ℂ) * I * (2 * π : ℝ)) = 1 := by
    have := exp_int_mul_two_pi_mul_I j
    rw [← this]
    push_cast
    ring_nf
  push_cast at h1
  simp [h1]

/-- The Fourier integrals of `c / z + h z` on the circle of radius `r < 1`, when `h` is the sum
of `∑ p_n z^n` in the disc. -/
private lemma integral_circle_mul_cis {F h : ℂ → ℂ} {c : ℂ} {p : ℕ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hFh : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = c / z + h z)
    (hTay : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ p n * z ^ n) (h z)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, F (r * cis θ) * cis (k * θ)
      = (if k = 1 then c / r * (2 * π) else 0)
        + ∑' n : ℕ, if (n : ℤ) = -k then p n * r ^ n * (2 * π) else 0 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hmem : ∀ θ, (r : ℂ) * cis θ ∈ ball (0 : ℂ) 1 \ {0} := by
    intro θ
    refine ⟨?_, mul_ne_zero hr0 (cis_ne_zero θ)⟩
    rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  have hck : Continuous fun θ : ℝ ↦ cis (k * θ) :=
    continuous_cis.comp (continuous_const.mul continuous_id)
  have hsumr : Summable fun n ↦ ‖p n‖ * r ^ n := by
    have := (hTay r (by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2)).summable.norm
    refine this.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr.1.le]
  have hS : HasSum (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..2 * π, p n * r ^ n * cis (((n : ℤ) + k) * θ))
      (∫ θ in (0 : ℝ)..2 * π, h (r * cis θ) * cis (k * θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ ‖p n‖ * r ^ n) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · exact (continuous_const.mul (continuous_cis.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · refine ae_of_all _ fun θ _ ↦ le_of_eq ?_
      rw [norm_mul, norm_mul, norm_cis, mul_one, norm_pow, Complex.norm_of_nonneg hr.1.le]
    · exact ae_of_all _ fun _ _ ↦ hsumr
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun θ _ ↦ ?_
      refine ((hTay _ (hmem θ).1).mul_right (cis (k * θ))).congr_fun fun n ↦ ?_
      have : cis (((n : ℤ) + k) * θ) = cis θ ^ n * cis (k * θ) := by
        rw [cis_pow, ← cis_add]
        congr 1
        push_cast
        ring
      rw [this, mul_pow]
      ring
  have hhc : Continuous fun θ : ℝ ↦ h (r * cis θ) :=
    hh.continuousOn.comp_continuous (continuous_const.mul continuous_cis) fun θ ↦ (hmem θ).1
  have hsplit : ∀ θ : ℝ, F (r * cis θ) * cis (k * θ)
      = c / r * cis (((k - 1 : ℤ)) * θ) + h (r * cis θ) * cis (k * θ) := by
    intro θ
    have : cis (((k - 1 : ℤ)) * θ) = cis (k * θ) / cis θ := by
      rw [← cis_sub]
      congr 1
      push_cast
      ring
    rw [this, hFh _ (hmem θ)]
    have := cis_ne_zero θ
    field_simp
  simp_rw [hsplit]
  have hc1 : Continuous fun θ : ℝ ↦ c / r * cis (((k - 1 : ℤ)) * θ) :=
    continuous_const.mul (continuous_cis.comp (continuous_const.mul continuous_id))
  have hc2 : Continuous fun θ : ℝ ↦ h (r * cis θ) * cis (k * θ) := hhc.mul hck
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cis_int, ← hS.tsum_eq]
  congr 1
  · simp only [sub_eq_zero, mul_ite, mul_zero]
  · refine tsum_congr fun n ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have e' : ∀ θ : ℝ, cis ((((n : ℤ) : ℝ) + k) * θ) = cis ((((n : ℤ) + k : ℤ) : ℝ) * θ) := by
      intro θ
      push_cast
      ring_nf
    simp_rw [e', integral_cis_int, add_eq_zero_iff_eq_neg, mul_ite, mul_zero]

/-- The Fourier integrals of a function continuous up to the circle are the limits of those on the
smaller circles. -/
private lemma tendsto_integral_circle_mul_cis {F : ℂ → ℂ}
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (k : ℤ) :
    Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..2 * π, F (r * cis θ) * cis (k * θ))
      (𝓝[<] 1) (𝓝 (∫ θ in (0 : ℝ)..2 * π, F (cis θ) * cis (k * θ))) := by
  set A : Set ℂ := closedBall 0 1 \ ball 0 (1 / 2)
  have hAsub : A ⊆ closedBall 0 1 \ {0} := by
    refine sdiff_subset_sdiff_right ?_
    rintro x rfl
    exact mem_ball_self (by norm_num)
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuousOn (hcont.mono hAsub)
  have hmem : ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ θ, (r : ℂ) * cis θ ∈ A := by
    intro r hr θ
    have hn : ‖(r : ℂ) * cis θ‖ = r := by
      rw [norm_mul, norm_cis, mul_one, Complex.norm_of_nonneg (by linarith [hr.1])]
    refine ⟨mem_closedBall_zero_iff.2 (hn.le.trans hr.2.le), fun h' ↦ ?_⟩
    rw [mem_ball_zero_iff, hn] at h'
    exact lt_asymm h' hr.1
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hck : Continuous fun θ : ℝ ↦ cis (k * θ) :=
    continuous_cis.comp (continuous_const.mul continuous_id)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
  · filter_upwards [hev] with r hr
    exact (((hcont.mono hAsub).comp_continuous (continuous_const.mul continuous_cis)
      (hmem r hr)).mul hck).aestronglyMeasurable
  · filter_upwards [hev] with r hr
    refine ae_of_all _ fun θ _ ↦ ?_
    rw [norm_mul, norm_cis, mul_one]
    exact hM _ (hmem r hr θ)
  · refine Tendsto.mul_const _ ?_
    have h1 : cis θ ∈ closedBall (0 : ℂ) 1 \ {0} :=
      ⟨mem_closedBall_zero_iff.2 (norm_cis θ).le, cis_ne_zero θ⟩
    refine (hcont _ h1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun r : ℝ ↦ (r : ℂ) * cis θ) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * cis θ)) :=
        (Complex.continuous_ofReal.tendsto 1).mul_const _
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with r hr
      exact hAsub (hmem r hr θ)

/-- The Fourier integrals of the boundary values of `c / z + ∑ p_n z^n`. -/
private lemma integral_boundary_mul_cis {F h : ℂ → ℂ} {c : ℂ} {p : ℕ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hFh : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = c / z + h z)
    (hTay : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ p n * z ^ n) (h z))
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, F (cis θ) * cis (k * θ)
      = (if k = 1 then c * (2 * π) else 0)
        + ∑' n : ℕ, if (n : ℤ) = -k then p n * (2 * π) else 0 := by
  refine tendsto_nhds_unique (tendsto_integral_circle_mul_cis hcont k) ?_
  have hof : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using this
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine Tendsto.congr' (f₁ := fun r : ℝ ↦ (if k = 1 then c / r * (2 * π) else 0)
    + ∑' n : ℕ, if (n : ℤ) = -k then p n * r ^ n * (2 * π) else 0) ?_ ?_
  · filter_upwards [hev] with r h'
    exact (integral_circle_mul_cis hh hFh hTay h' k).symm
  refine Tendsto.add ?_ ?_
  · split_ifs
    · have := ((tendsto_const_nhds (x := c)).div hof one_ne_zero).mul_const (2 * π : ℂ)
      rwa [div_one] at this
    · exact tendsto_const_nhds
  · -- the series has at most one term
    have hone : ∀ f : ℕ → ℂ, (∑' n : ℕ, if (n : ℤ) = -k then f n else 0)
        = if k ≤ 0 then f (-k).toNat else 0 := by
      intro f
      split_ifs with hk
      · rw [tsum_eq_single (-k).toNat]
        · rw [ite_eq_left (by omega)]
        · intro n hn
          rw [ite_eq_right (by omega)]
      · have : ∀ n : ℕ, (n : ℤ) ≠ -k := fun n ↦ by omega
        simp [this]
    simp only [hone]
    split_ifs
    · have := (((hof.pow (-k).toNat).const_mul (p (-k).toNat)).mul_const (2 * π : ℂ))
      rwa [one_pow, mul_one] at this
    · exact tendsto_const_nhds

/-- A function with a simple pole which is continuous on the closed disc without the origin has
boundary values with the Fourier series given by its Laurent expansion. -/
theorem hasBoundaryCoeff_of_continuousOn {F : ℂ → ℂ} {c : ℂ} (hF : HasSimplePole F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) :
    ∃ a, HasBoundaryCoeff (fun θ ↦ F (cis θ)) c a ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = laurentMap c a z := by
  obtain ⟨-, h, hh, hFh⟩ := hF
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℂ, p = fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 :=
    ⟨_, rfl⟩
  have hTay : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ p n * z ^ n) (h z) := by
    intro z hz
    refine (Complex.hasSum_taylorSeries_on_ball hh hz).congr_fun fun n ↦ ?_
    simp only [hp, sub_zero, smul_eq_mul]
    ring
  have h2π : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hcoeff := integral_boundary_mul_cis hh hFh hTay hcont
  have hcoeffp : ∀ m : ℕ, (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, F (cis θ) * cis (-(m * θ))
      = p m := by
    intro m
    have e : ∀ θ : ℝ, cis (-(m * θ)) = cis (((-m : ℤ)) * θ) := by
      intro θ
      push_cast
      rw [neg_mul]
    simp_rw [e]
    rw [hcoeff, ite_eq_right (by omega), zero_add, tsum_eq_single m]
    · rw [ite_eq_left (by omega), mul_comm (p m), inv_mul_cancel_left₀ h2π]
    · intro n hn
      rw [ite_eq_right (by omega)]
  have hwc : Continuous fun θ : ℝ ↦ F (cis θ) :=
    hcont.comp_continuous continuous_cis fun θ ↦
      ⟨mem_closedBall_zero_iff.2 (norm_cis θ).le, cis_ne_zero θ⟩
  refine ⟨p, ⟨fun θ ↦ by simp only [cis_add_two_pi], ?_, hcoeffp, ?_, ?_⟩, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_bound_of_continuousOn
      hwc.continuousOn
    refine MemLp.of_bound hwc.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hM θ (Ioc_subset_Icc_self hθ)
  · have e : ∀ θ : ℝ, cis θ = cis (((1 : ℤ)) * θ) := by simp
    have := hcoeff 1
    simp_rw [← e] at this
    rw [this]
    have : ∀ n : ℕ, (n : ℤ) ≠ -1 := fun n ↦ by omega
    simp only [this, ite_true, ite_false, tsum_zero, add_zero]
    rw [mul_comm c, inv_mul_cancel_left₀ h2π]
  · intro m hm
    have e : ∀ θ : ℝ, cis (m * θ) = cis (((m : ℤ)) * θ) := by simp
    simp_rw [e]
    have h0 : ∀ n : ℕ, (n : ℤ) ≠ -(m : ℤ) := fun n ↦ by omega
    rw [hcoeff, ite_eq_right (by omega), zero_add]
    simp only [h0, ite_false, tsum_zero]
  · intro z hz
    rw [hFh z hz, laurentMap, (hTay z hz.1).tsum_eq]

/-- Analytic continuation across an arc, for continuous boundary values. -/
theorem exists_crossing_of_continuousOn {F : ℂ → ℂ} {c : ℂ} (hF : HasSimplePole F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {s α β : ℝ}
    (hglue : ∀ θ ∈ Ioo α β, F (cis (s - θ)) = F (cis θ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain α β) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain α β, G z = F z) ∧
      ∀ z ∈ crossingDomain α β, 1 ≤ ‖z‖ → G z = F (cis s / z) := by
  obtain ⟨a, ha, hFa⟩ := hasBoundaryCoeff_of_continuousOn hF hcont
  obtain ⟨G, hG, hin, hout⟩ := exists_crossing ha (s := s) (α := α) (β := β)
    (ae_of_all _ fun θ hθ ↦ hglue θ hθ)
  have hGc : ∀ z ∈ crossingDomain α β, ContinuousAt G z := fun z hz ↦
    (hG.continuousOn).continuousAt ((isOpen_crossingDomain α β).mem_nhds hz)
  have hin' : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain α β, G z = F z := by
    rintro z ⟨hz1, hz⟩
    have hz0 : z ≠ 0 := hz.1
    have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 \ {0} := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      refine ⟨?_, mul_ne_zero (by exact_mod_cast hr.1.ne') hz0⟩
      rw [mem_closedBall_zero_iff] at hz1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_right hr.1.le hz1).trans_lt hr.2
    have h1 := (hGc z hz).tendsto.comp
      (tendsto_ofReal_mul z (l := 𝓝[<] 1) nhdsWithin_le_nhds)
    have h2 : Tendsto (fun r : ℝ ↦ F (r * z)) (𝓝[<] 1) (𝓝 (F z)) := by
      refine (hcont z ⟨hz1, hz0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_ofReal_mul z nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [hev] with r hr
      exact ⟨ball_subset_closedBall hr.1, hr.2⟩
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hev] with r hr
    rw [Function.comp_apply, hin _ hr, hFa _ hr]
  refine ⟨G, hG, hin', fun z hz hz1 ↦ ?_⟩
  have hz0 : z ≠ 0 := hz.1
  have hmem : ∀ y : ℂ, 1 < ‖y‖ → cis s / y ∈ ball (0 : ℂ) 1 \ {0} := by
    intro y hy
    have hy0 : y ≠ 0 := norm_pos_iff.1 (one_pos.trans hy)
    refine ⟨?_, div_ne_zero (cis_ne_zero s) hy0⟩
    rw [mem_ball_zero_iff, norm_div, norm_cis, one_div]
    exact inv_lt_one_of_one_lt₀ hy
  have hout' : ∀ y : ℂ, 1 < ‖y‖ → G y = F (cis s / y) := fun y hy ↦ by
    rw [hout y hy, hFa _ (hmem y hy)]
  rcases hz1.lt_or_eq with h | h
  · exact hout' z h
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < ‖(r : ℂ) * z‖ := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    rwa [norm_mul, Complex.norm_of_nonneg (zero_le_one.trans hr.le), ← h, mul_one]
  have h1 := (hGc z hz).tendsto.comp
      (tendsto_ofReal_mul z (l := 𝓝[>] 1) nhdsWithin_le_nhds)
  have h2 : Tendsto (fun r : ℝ ↦ F (cis s / (r * z))) (𝓝[>] 1) (𝓝 (F (cis s / z))) := by
    have hmem' : cis s / z ∈ closedBall (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, div_ne_zero (cis_ne_zero s) hz0⟩
      rw [mem_closedBall_zero_iff, norm_div, norm_cis, ← h, div_one]
    refine (hcont _ hmem').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_const_nhds.div (tendsto_ofReal_mul z nhdsWithin_le_nhds) hz0
    · filter_upwards [hev] with r hr
      exact ⟨ball_subset_closedBall (hmem _ hr).1, (hmem _ hr).2⟩
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hev] with r hr
  rw [Function.comp_apply, hout' _ hr]

/-- The same for a function which is holomorphic in the disc, without a pole. -/
theorem exists_crossing_of_differentiableOn {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hcont : ContinuousOn H (closedBall 0 1)) {s α β : ℝ}
    (hglue : ∀ θ ∈ Ioo α β, H (cis (s - θ)) = H (cis θ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain α β) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain α β, G z = H z) ∧
      ∀ z ∈ crossingDomain α β, 1 ≤ ‖z‖ → G z = H (cis s / z) := by
  set F : ℂ → ℂ := fun z ↦ H z + z⁻¹ + cis (-s) * z with hF
  have hFp : HasSimplePole F 1 := by
    refine ⟨one_ne_zero, fun z ↦ H z + cis (-s) * z, hH.add (differentiableOn_id.const_mul _),
      fun z _ ↦ ?_⟩
    simp only [hF, one_div]
    ring
  have hFc : ContinuousOn F (closedBall 0 1 \ {0}) :=
    ((hcont.mono sdiff_subset).add (continuousOn_inv₀.mono fun z hz ↦ hz.2)).add
      (continuousOn_const.mul continuousOn_id)
  have hFg : ∀ θ ∈ Ioo α β, F (cis (s - θ)) = F (cis θ) := by
    intro θ hθ
    have h1 : (cis (s - θ))⁻¹ = cis (-s) * cis θ := by
      rw [← cis_neg_eq_inv, ← cis_add]
      congr 1
      ring
    have h2 : cis (-s) * cis (s - θ) = (cis θ)⁻¹ := by
      rw [← cis_neg_eq_inv, ← cis_add]
      congr 1
      ring
    simp only [hF, hglue θ hθ, h1, h2]
    ring
  obtain ⟨G, hG, hin, hout⟩ := exists_crossing_of_continuousOn hFp hFc hFg
  refine ⟨fun z ↦ G z - z⁻¹ - cis (-s) * z, ?_, fun z hz ↦ ?_, fun z hz hz1 ↦ ?_⟩
  · exact (hG.sub (differentiableOn_inv.mono fun z hz ↦ hz.1)).sub
      (differentiableOn_id.const_mul _)
  · simp only [hin z hz, hF]
    ring
  · have hz0 : z ≠ 0 := hz.1
    have h1 : (cis s / z)⁻¹ = cis s⁻¹ * 0 + cis (-s) * z := by
      rw [mul_zero, zero_add, cis_neg_eq_inv, inv_div, div_eq_inv_mul]
    have h2 : cis (-s) * (cis s / z) = z⁻¹ := by
      rw [cis_neg_eq_inv]
      field_simp [cis_ne_zero s]
    rw [mul_zero, zero_add] at h1
    simp only [hout z hz hz1, hF, h1, h2]
    ring

end PolyaTchebotarev
