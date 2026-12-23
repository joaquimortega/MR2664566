/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# The domains of Proposition 5.4

The map `φ` sends the punctured disc of radius `R³` onto the complement, in the Riemann sphere, of a
segment contained in `(0, 1)` (`phi_bijOn`); the extremal continuum of the six points contains
`[0, 1]` (`segment_subset`); and the domain `D` of the paper is obtained with a cube root
(`exists_cube_root`).

See `blueprint/M27_SixPoints.md`.

## Implementation notes

For `segment_subset` the images of `(0, 1)` and of `(-1, 0)` under the exterior map `F` are not
computed, and the monotonicity of `F` there is not needed. A point `x ∈ (0, 1)` outside `K` is
`F r` with `r` real; by the intermediate value theorem, between `r` and the pole `F` takes the
value `1` (if `r > 0`) or `0` (if `r < 0`), which is impossible since `0, 1 ∈ K`.

The paper assumes `R > 4` in one place (p. 165) and `R > 1` in another (p. 167); `R > 2` is what is
needed for `-8` to lie in the disc of radius `R³`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The map `u ↦ u + u⁻¹` is injective in the unit disc without the origin. -/
private lemma injOn_add_inv : InjOn (fun u : ℂ ↦ u + u⁻¹) (ball 0 1 \ {0}) := by
  rintro u ⟨hu, hu0⟩ v ⟨hv, hv0⟩ h
  rw [mem_ball_zero_iff] at hu hv
  rw [mem_singleton_iff] at hu0 hv0
  have h1 : (u - v) * (u * v - 1) = 0 := by
    have h2 : u + u⁻¹ = v + v⁻¹ := h
    field_simp at h2
    linear_combination h2
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · have h3 : ‖u * v‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hu
    rw [sub_eq_zero.1 h2, norm_one] at h3
    exact absurd h3 (lt_irrefl _)

/-- The map `u ↦ u + u⁻¹` takes the punctured disc onto the complement of the segment
`[-2, 2]`. -/
private lemma image_add_inv :
    (fun u : ℂ ↦ u + u⁻¹) '' (ball 0 1 \ {0}) = ((fun x : ℝ ↦ (x : ℂ)) '' Icc (-2) 2)ᶜ := by
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩ ⟨x, hx, h⟩
    rw [mem_ball_zero_iff] at hu
    rw [mem_singleton_iff] at hu0
    have hr1 : normSq u < 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) hu two_ne_zero
    have him : u.im * (1 - (normSq u)⁻¹) = 0 := by
      have h1 := congrArg Complex.im h
      simp only [ofReal_im, add_im, inv_im] at h1
      rw [h1]
      ring
    have hui : u.im = 0 := by
      refine (mul_eq_zero.1 him).resolve_right fun h1 ↦ ?_
      exact hr1.ne (inv_eq_one.1 (sub_eq_zero.1 h1).symm)
    have hure : (u.re : ℂ) = u := Complex.ext rfl (by simp [hui])
    have hx' : x = u.re + u.re⁻¹ := by
      apply ofReal_injective
      rw [ofReal_add, ofReal_inv, hure]
      exact h
    have ht0 : u.re ≠ 0 := fun h0 ↦ hu0 (by rw [← hure, h0, ofReal_zero])
    have ht1 : |u.re| < 1 := (abs_re_le_norm u).trans_lt hu
    have h2 : |x| ≤ 2 := abs_le.2 hx
    have h3 : x * u.re = u.re ^ 2 + 1 := by
      rw [hx']
      field_simp
    have h4 : |x| * |u.re| = |u.re| ^ 2 + 1 := by
      rw [← abs_mul, h3, sq_abs, abs_of_nonneg (by positivity)]
    have h5 : 0 < (1 - |u.re|) ^ 2 := pow_pos (sub_pos.2 ht1) 2
    nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg u.re)]
  · intro v hv
    obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (v ^ 2 - 4)
    set a : ℂ := (v + w) / 2 with ha
    set b : ℂ := (v - w) / 2 with hb
    have hab : a * b = 1 := by
      rw [ha, hb]
      linear_combination hw / 4
    have hsum : a + b = v := by
      rw [ha, hb]
      ring
    have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
    have hn : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hab, norm_one]
    rcases lt_trichotomy ‖a‖ 1 with h | h | h
    · refine ⟨a, ⟨mem_ball_zero_iff.2 h, ha0⟩, ?_⟩
      change a + a⁻¹ = v
      rw [inv_eq_of_mul_eq_one_right hab, hsum]
    · refine absurd ?_ hv
      have hbc : b = starRingEnd ℂ a := by
        rw [← inv_eq_of_mul_eq_one_right hab, inv_eq_conj h]
      refine ⟨2 * a.re, abs_le.1 ?_, ?_⟩
      · rw [abs_mul, abs_two]
        linarith [abs_re_le_norm a]
      · change ((2 * a.re : ℝ) : ℂ) = v
        rw [← hsum, hbc, add_conj]
    · have hb1 : ‖b‖ < 1 := by
        by_contra! h1
        exact (one_lt_mul_of_lt_of_le h h1).ne' hn
      refine ⟨b, ⟨mem_ball_zero_iff.2 hb1, hb0⟩, ?_⟩
      change b + b⁻¹ = v
      rw [inv_eq_of_mul_eq_one_left hab, add_comm, hsum]

/-- `ψ z = 2 - (u + u⁻¹)` with `u = z / R³`. -/
private lemma psi_eq {R : ℝ} (hR : R ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    psi R z = 2 - (z / R ^ 3 + (z / R ^ 3)⁻¹) := by
  have h1 : z / (R : ℂ) ^ 3 ≠ 0 := div_ne_zero hz (pow_ne_zero 3 (ofReal_ne_zero.2 hR))
  unfold psi koebe
  generalize z / (R : ℂ) ^ 3 = u at h1 ⊢
  rw [neg_div, one_div_div]
  field_simp
  ring

/-- The value of `ψ` at a real point. -/
private lemma psi_ofReal {R : ℝ} (hR : R ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    psi R x = ((2 - (x / R ^ 3 + (x / R ^ 3)⁻¹) : ℝ) : ℂ) := by
  rw [psi_eq hR (ofReal_ne_zero.2 hx)]
  push_cast
  rfl

/-- `φ` is a conformal map of the disc of radius `R³` onto the complement, in the Riemann sphere, of
a segment contained in `(0, 1)`. -/
theorem phi_bijOn {R : ℝ} (hR : 2 < R) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
      BijOn (phi R) (ball 0 (R ^ 3) \ {0}) ((fun x : ℝ ↦ (x : ℂ)) '' Icc s t)ᶜ := by
  have hR0 : R ≠ 0 := (two_pos.trans hR).ne'
  have hR3 : 8 < R ^ 3 := by
    have := pow_lt_pow_left₀ hR zero_le_two three_ne_zero
    linarith
  have hR30 : 0 < R ^ 3 := by positivity
  set p₁ : ℝ := 2 - (1 / R ^ 3 + (1 / R ^ 3)⁻¹) with hp₁
  set p₈ : ℝ := 2 - (-8 / R ^ 3 + (-8 / R ^ 3)⁻¹) with hp₈
  have h1 : psi R 1 = p₁ := by
    rw [← ofReal_one, psi_ofReal hR0 one_ne_zero]
  have h8 : psi R (-8) = p₈ := by
    rw [show (-8 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num, psi_ofReal hR0 (by norm_num)]
  have hp1 : p₁ < 0 := by
    have : 0 < 1 / R ^ 3 := by positivity
    rw [hp₁, one_div, inv_inv]
    rw [one_div] at this
    linarith
  have hp8 : 4 < p₈ := by
    have hx0 : 0 < 8 / R ^ 3 := by positivity
    have hx1 : 8 / R ^ 3 < 1 := (div_lt_one hR30).2 hR3
    have h2 : 2 < 8 / R ^ 3 + (8 / R ^ 3)⁻¹ := by
      generalize 8 / R ^ 3 = x at hx0 hx1
      have h3 : 0 < (1 - x) ^ 2 / x := div_pos (pow_pos (sub_pos.2 hx1) 2) hx0
      have h4 : (1 - x) ^ 2 / x = x + x⁻¹ - 2 := by
        field_simp
        ring
      linarith
    rw [hp₈, neg_div, inv_neg]
    linarith
  set μ : ℝ := p₈ - p₁
  have hμ : 0 < μ := by linarith
  have hμ0 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hphi : ∀ z, phi R z = (psi R z - p₁) / μ := fun z ↦ by
    rw [phi, h1, h8, ← ofReal_sub, norm_real, Real.norm_of_nonneg hμ.le]
  refine ⟨-p₁ / μ, (4 - p₁) / μ, div_pos (neg_pos.2 hp1) hμ,
    (div_lt_div_iff_of_pos_right hμ).2 (by linarith), (div_lt_one hμ).2 (by linarith), ?_⟩
  have hR3c : (R : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (ofReal_ne_zero.2 hR0)
  have hdiv : ∀ z ∈ ball (0 : ℂ) (R ^ 3) \ {0}, z / (R : ℂ) ^ 3 ∈ ball (0 : ℂ) 1 \ {0} := by
    rintro z ⟨hz, hz0⟩
    refine ⟨?_, div_ne_zero hz0 hR3c⟩
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_div, norm_pow, norm_real, Real.norm_of_nonneg (two_pos.trans hR).le,
      div_lt_one hR30]
  have hmem : ∀ z ∈ ball (0 : ℂ) (R ^ 3) \ {0}, ∀ x : ℝ, phi R z = x →
      z / (R : ℂ) ^ 3 + (z / (R : ℂ) ^ 3)⁻¹ = ((2 - p₁ - μ * x : ℝ) : ℂ) := by
    intro z hz x h
    rw [hphi, div_eq_iff hμ0, psi_eq hR0 hz.2] at h
    push_cast
    linear_combination -h
  refine ⟨fun z hz ↦ ?_, fun z hz w hw h ↦ ?_, fun v hv ↦ ?_⟩
  · rintro ⟨x, hx, h⟩
    have h2 := image_add_inv.subset (mem_image_of_mem _ (hdiv z hz))
    refine h2 ⟨2 - p₁ - μ * x, ?_, (hmem z hz x h.symm).symm⟩
    have h3 := (div_le_iff₀' hμ).1 hx.1
    have h4 := (le_div_iff₀' hμ).1 hx.2
    constructor <;> linarith
  · rw [hphi, hphi, div_left_inj₀ hμ0, sub_left_inj, psi_eq hR0 hz.2, psi_eq hR0 hw.2,
      sub_right_inj] at h
    exact (div_left_inj₀ hR3c).1 (injOn_add_inv (hdiv z hz) (hdiv w hw) h)
  · have h2 : 2 - p₁ - μ * v ∈ ((fun x : ℝ ↦ (x : ℂ)) '' Icc (-2) 2)ᶜ := by
      rintro ⟨x, hx, h⟩
      refine hv ⟨(2 - p₁ - x) / μ, ⟨?_, ?_⟩, ?_⟩
      · exact (div_le_div_iff_of_pos_right hμ).2 (by linarith [hx.2])
      · exact (div_le_div_iff_of_pos_right hμ).2 (by linarith [hx.1])
      · change (((2 - p₁ - x) / μ : ℝ) : ℂ) = v
        have h' : (x : ℂ) = 2 - p₁ - μ * v := h
        push_cast
        rw [h', div_eq_iff hμ0]
        ring
    obtain ⟨u, ⟨hu, hu0⟩, h3⟩ := image_add_inv.symm.subset h2
    have hz : (R : ℂ) ^ 3 * u ∈ ball (0 : ℂ) (R ^ 3) \ {0} := by
      refine ⟨?_, mul_ne_zero hR3c hu0⟩
      rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (two_pos.trans hR).le]
      exact mul_lt_of_lt_one_right hR30 hu
    refine ⟨_, hz, ?_⟩
    rw [hphi, div_eq_iff hμ0, psi_eq hR0 hz.2, mul_div_cancel_left₀ u hR3c]
    change u + u⁻¹ = _ at h3
    rw [h3]
    ring

/-- `φ` commutes with the complex conjugation. -/
private lemma phi_conj (R : ℝ) (z : ℂ) :
    phi R (starRingEnd ℂ z) = starRingEnd ℂ (phi R z) := by
  have hpsi : ∀ w, psi R (starRingEnd ℂ w) = starRingEnd ℂ (psi R w) := fun w ↦ by
    simp [psi, koebe]
  have h1 : starRingEnd ℂ (psi R 1) = psi R 1 := by rw [← hpsi, map_one]
  simp [phi, hpsi, h1]

/-- The six points are symmetric with respect to the real axis. -/
private lemma image_conj_sixPoints (R : ℝ) (z₁ z₂ : ℂ) :
    starRingEnd ℂ '' sixPoints R z₁ z₂ = sixPoints R z₁ z₂ := by
  have h : ∀ w, starRingEnd ℂ (phi R (starRingEnd ℂ w)) = phi R w := fun w ↦ by
    rw [phi_conj, conj_conj]
  simp only [sixPoints, image_insert_eq, image_singleton, map_zero, map_one, h, ← phi_conj]
  rw [pair_comm (phi R z₂), insert_comm (phi R (starRingEnd ℂ z₁)),
    insert_comm (phi R (starRingEnd ℂ z₁))]

/-- A real function on the punctured disc with a simple pole of positive residue takes on `(0, ρ]`
all the values above its value at `ρ`. -/
private lemma exists_eq_of_le_of_tendsto {g : ℝ → ℝ} {ρ y : ℝ} (hρ : 0 < ρ)
    (hg : ContinuousOn g (Ioc 0 ρ)) (hlim : Tendsto g (𝓝[>] 0) atTop) (hy : g ρ ≤ y) :
    ∃ r ∈ Ioc 0 ρ, g r = y := by
  obtain ⟨r₀, hr₀, hr₀ρ⟩ := ((hlim.eventually_ge_atTop y).and (Ioc_mem_nhdsGT hρ)).exists
  have hsub : Icc r₀ ρ ⊆ Ioc 0 ρ := fun x hx ↦ ⟨hr₀ρ.1.trans_le hx.1, hx.2⟩
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc' hr₀ρ.2 (hg.mono hsub) ⟨hy, hr₀⟩
  exact ⟨r, hsub hr, h⟩

/-- The extremal continuum of a finite set which is symmetric with respect to the real axis is
symmetric. -/
private lemma image_conj_of_isExtremalContinuum {E K : Set ℂ} (hfin : E.Finite) (hne : E.Nonempty)
    (hEc : starRingEnd ℂ '' E = E) (hK : IsExtremalContinuum E K) : starRingEnd ℂ '' K = K := by
  have himg : ∀ L : Set ℂ, IsContinuum L → IsContinuum (starRingEnd ℂ '' L) := fun L hL ↦
    ⟨hL.isCompact.image continuous_conj, hL.isConnected.image _ continuous_conj.continuousOn⟩
  have hconj : IsExtremalContinuum E (starRingEnd ℂ '' K) := by
    refine ⟨himg K hK.isContinuum, hEc.symm.subset.trans (image_mono hK.subset),
      fun L hL hEL ↦ ?_⟩
    rw [logCapacity_image_conj]
    exact hK.logCapacity_le L hL hEL
  exact hconj.unique hfin hne hK

/-- The punctured unit disc is symmetric with respect to the real axis. -/
private lemma conj_mem_punctured {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    starRingEnd ℂ z ∈ ball (0 : ℂ) 1 \ {0} := by
  refine ⟨?_, (map_ne_zero _).2 hz.2⟩
  rw [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
  exact hz.1

/-- An exterior map with positive residue whose omitted set is symmetric with respect to the real
axis commutes with the conjugation. -/
private lemma apply_conj_of_image_conj_omitted {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : IsExteriorMap F c) (hsymm : starRingEnd ℂ '' omitted F = omitted F) :
    ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F (starRingEnd ℂ z) = starRingEnd ℂ (F z) := by
  -- `F` commutes with the conjugation
  set G : ℂ → ℂ := fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z))
  obtain ⟨-, h, hh, hFh⟩ := hF.hasSimplePole
  set h' : ℂ → ℂ := fun z ↦ starRingEnd ℂ (h (starRingEnd ℂ z))
  have hh' : DifferentiableOn ℂ h' (ball 0 1) := by
    intro z hz
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by
      rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]
    have h1 := (hh.differentiableAt (isOpen_ball.mem_nhds hz')).conj_conj
    rw [conj_conj] at h1
    exact h1.differentiableWithinAt
  have hGh : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = c / z + h' z := fun z hz ↦ by
    simp only [G, h', hFh _ (conj_mem_punctured hz), map_add, map_div₀, conj_ofReal, conj_conj]
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hG : IsExteriorMap G c := by
    refine ⟨⟨hc0, h', hh', hGh⟩, fun z hz w hw hzw ↦ ?_⟩
    exact (starRingEnd ℂ).injective
      (hF.injOn (conj_mem_punctured hz) (conj_mem_punctured hw) ((starRingEnd ℂ).injective hzw))
  have hGO : omitted G = omitted F := by
    have h1 : G '' (ball 0 1 \ {0}) = starRingEnd ℂ '' (F '' (ball 0 1 \ {0})) := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_image_of_mem _ (mem_image_of_mem _ (conj_mem_punctured hz))
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨starRingEnd ℂ z, conj_mem_punctured hz, ?_⟩
        simp only [G, conj_conj]
    have h2 : Function.Bijective (starRingEnd ℂ) :=
      Function.Involutive.bijective fun z ↦ conj_conj z
    rw [omitted, omitted, h1, ← image_compl_eq h2, ← omitted, hsymm]
  obtain ⟨u, hunorm, hu⟩ := hF.exists_rotation hG hGO
  have hmemD : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)) self_mem_nhdsWithin
  have hu1 : u = 1 := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hunorm]; exact one_ne_zero)
    have hmul : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hhc : ContinuousAt h 0 :=
      (hh.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    have hh'c : ContinuousAt h' 0 :=
      (hh'.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    have huz : Tendsto (fun z ↦ h (u * z)) (𝓝[≠] 0) (𝓝 (h 0)) := by
      refine hhc.tendsto.comp ?_
      simpa using hmul.const_mul u
    have h1 : Tendsto (fun z ↦ (c : ℂ) + z * h' z) (𝓝[≠] 0) (𝓝 (c + 0 * h' 0)) :=
      (hmul.mul (hh'c.tendsto.mono_left nhdsWithin_le_nhds)).const_add _
    have h2 : Tendsto (fun z ↦ (c : ℂ) / u + z * h (u * z)) (𝓝[≠] 0) (𝓝 (c / u + 0 * h 0)) :=
      (hmul.mul huz).const_add _
    rw [zero_mul, add_zero] at h1 h2
    have h3 : (c : ℂ) = c / u := by
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [hmemD] with z hz
      have hz0 : z ≠ 0 := hz.2
      have huzD : u * z ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, mul_ne_zero hu0 hz0⟩
        rw [mem_ball_zero_iff, norm_mul, hunorm, one_mul, ← mem_ball_zero_iff]
        exact hz.1
      have h4 := hu z hz
      rw [hGh z hz, hFh _ huzD] at h4
      calc (c : ℂ) + z * h' z = z * (c / z + h' z) := by field_simp
        _ = z * (c / (u * z) + h (u * z)) := by rw [h4]
        _ = c / u + z * h (u * z) := by field_simp
    rw [eq_div_iff hu0] at h3
    exact mul_left_cancel₀ hc0 (h3.trans (mul_one _).symm)
  intro z hz
  have h1 := hu z hz
  rw [hu1, one_mul] at h1
  rw [← h1]
  simp only [G, conj_conj]

/-- A symmetric exterior map with positive residue which takes a value `x ∈ (0, 1)` on the
punctured disc also takes the value `0` or the value `1` there. -/
private lemma exists_apply_eq_zero_or_one {F : ℂ → ℂ} {c x : ℝ} (hc : 0 < c)
    (hF : IsExteriorMap F c)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    (hx : x ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) (hzx : F z = x) :
    ∃ w ∈ ball (0 : ℂ) 1 \ {0}, F w = 0 ∨ F w = 1 := by
  obtain ⟨-, h, hh, hFh⟩ := hF.hasSimplePole
  -- the values of `F` on the real axis
  set g : ℝ → ℝ := fun r ↦ (F r).re
  have hmemR : ∀ r : ℝ, r ≠ 0 → |r| < 1 → (r : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := fun r hr0 hr1 ↦
    ⟨by rwa [mem_ball_zero_iff, norm_real, Real.norm_eq_abs], ofReal_ne_zero.2 hr0⟩
  have hreal : ∀ r : ℝ, r ≠ 0 → |r| < 1 → F r = g r := fun r hr0 hr1 ↦ by
    refine (conj_eq_iff_re.1 ?_).symm
    rw [← hsymm _ (hmemR r hr0 hr1), conj_ofReal]
  have hcont : ∀ s : Set ℝ, (∀ r ∈ s, r ≠ 0 ∧ |r| < 1) → ContinuousOn g s := by
    intro s hs
    refine continuous_re.comp_continuousOn (hF.differentiableOn.continuousOn.comp
      continuous_ofReal.continuousOn fun r hr ↦ hmemR r (hs r hr).1 (hs r hr).2)
  have hgh : ∀ r : ℝ, r ≠ 0 → |r| < 1 → g r = c * r⁻¹ + (h r).re := fun r hr0 hr1 ↦ by
    simp only [g, hFh _ (hmemR r hr0 hr1), add_re, ← ofReal_div, ofReal_re]
    rw [div_eq_mul_inv]
  have hhre : Tendsto (fun r : ℝ ↦ (h r).re) (𝓝 0) (𝓝 (h 0).re) := by
    have h1 : ContinuousAt h ((0 : ℝ) : ℂ) := by
      rw [ofReal_zero]
      exact (hh.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    have h2 := continuous_re.continuousAt.comp (h1.comp continuous_ofReal.continuousAt)
    simpa only [ContinuousAt, Function.comp_def, ofReal_zero] using h2
  have hsmall : ∀ᶠ r : ℝ in 𝓝 0, |r| < 1 := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with r hr
    rwa [mem_ball_zero_iff] at hr
  have hright : Tendsto g (𝓝[>] 0) atTop := by
    refine ((tendsto_inv_nhdsGT_zero.const_mul_atTop hc).atTop_add
      (hhre.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall] with r hr0 hr1
    exact (hgh r (ne_of_gt hr0) hr1).symm
  have hleft : Tendsto (fun r ↦ -g (-r)) (𝓝[>] 0) atTop := by
    have hn : Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    refine ((tendsto_inv_nhdsGT_zero.const_mul_atTop hc).atTop_add
      ((hhre.comp hn).neg.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall] with r hr0 hr1
    rw [hgh (-r) (neg_ne_zero.2 (ne_of_gt hr0)) (by rwa [abs_neg]), inv_neg]
    simp only [Function.comp_apply]
    ring
  have hzr : (z.re : ℂ) = z := by
    refine conj_eq_iff_re.1 (hF.injOn (conj_mem_punctured hz) hz ?_)
    rw [hsymm z hz, hzx, conj_ofReal]
  set r := z.re
  have hr0 : r ≠ 0 := fun h0 ↦ hz.2 (by rw [← hzr, h0, ofReal_zero, mem_singleton_iff])
  have hr1 : |r| < 1 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.1)
  have hgr : g r = x := by simp only [g, hzr, hzx, ofReal_re]
  rcases hr0.lt_or_gt with hneg | hpos
  · have hrn : 0 < -r := neg_pos.2 hneg
    have h1 : ∀ s ∈ Ioc 0 (-r), -s ≠ 0 ∧ |(-s)| < 1 := fun s hs ↦ by
      refine ⟨neg_ne_zero.2 hs.1.ne', ?_⟩
      rw [abs_neg, abs_of_pos hs.1]
      exact hs.2.trans_lt ((neg_le_abs r).trans_lt hr1)
    obtain ⟨s, hs, hs0⟩ := exists_eq_of_le_of_tendsto (y := 0) hrn
      ((hcont _ (forall_mem_image.2 h1)).comp continuous_neg.continuousOn
        (mapsTo_image _ _)).neg hleft (by
        change -g (- -r) ≤ 0
        rw [neg_neg, hgr]
        exact neg_nonpos.2 hx.1.le)
    refine ⟨_, hmemR _ (h1 s hs).1 (h1 s hs).2, Or.inl ?_⟩
    rw [hreal _ (h1 s hs).1 (h1 s hs).2, show g (-s) = 0 from neg_eq_zero.1 hs0, ofReal_zero]
  · have h1 : ∀ s ∈ Ioc 0 r, s ≠ 0 ∧ |s| < 1 := fun s hs ↦ by
      refine ⟨hs.1.ne', ?_⟩
      rw [abs_of_pos hs.1]
      exact hs.2.trans_lt ((le_abs_self r).trans_lt hr1)
    obtain ⟨s, hs, hs1⟩ := exists_eq_of_le_of_tendsto (y := 1) hpos (hcont _ h1) hright
      (by rw [hgr]; exact hx.2.le)
    refine ⟨_, hmemR _ (h1 s hs).1 (h1 s hs).2, Or.inr ?_⟩
    rw [hreal _ (h1 s hs).1 (h1 s hs).2, hs1, ofReal_one]

/-- An extremal continuum which is symmetric with respect to the real axis and contains `0` and `1`
contains the segment between them. -/
theorem segment_subset {R : ℝ} {z₁ z₂ : ℂ} {K : Set ℂ}
    (hK : IsExtremalContinuum (sixPoints R z₁ z₂) K) : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ K := by
  set E := sixPoints R z₁ z₂ with hEdef
  have hfin : E.Finite := by
    rw [hEdef, sixPoints]
    exact Set.toFinite _
  have h0E : (0 : ℂ) ∈ E := mem_insert _ _
  have h1E : (1 : ℂ) ∈ E := mem_insert_of_mem _ (mem_insert _ _)
  have hnt : E.Nontrivial := ⟨0, h0E, 1, h1E, zero_ne_one⟩
  have hKc : starRingEnd ℂ '' K = K :=
    image_conj_of_isExtremalContinuum hfin ⟨0, h0E⟩ (image_conj_sixPoints R z₁ z₂) hK
  obtain ⟨F, c, hc, hF, hFK, -⟩ := hK.exists_isExteriorMap hnt
  obtain ⟨hKF, -⟩ := hK.exists_isExteriorWelding hfin hnt hF hFK
  have hsymm := apply_conj_of_image_conj_omitted hc hF (hKF ▸ hKc)
  have hKomit : ∀ w ∈ E, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z ≠ w := fun w hw z hz hzw ↦
    (hKF ▸ hK.subset hw : w ∈ omitted F) ⟨z, hz, hzw⟩
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [ofReal_zero]
    exact hK.subset h0E
  rcases hx.2.eq_or_lt with rfl | hx1
  · rw [ofReal_one]
    exact hK.subset h1E
  rw [hKF]
  rintro ⟨z, hz, hzx⟩
  obtain ⟨w, hw, h0 | h1⟩ := exists_apply_eq_zero_or_one hc hF hsymm ⟨hx0, hx1⟩ hz hzx
  exacts [hKomit 0 h0E w hw h0, hKomit 1 h1E w hw h1]

/-- The unit disc is mapped into itself by `z ↦ z ^ n`, `n ≠ 0`. -/
theorem mapsTo_pow_ball {n : ℕ} (hn : n ≠ 0) :
    MapsTo (fun z : ℂ ↦ z ^ n) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz hn

/-- The cube root of a conformal map onto a domain with `ω D = D`. -/
theorem exists_cube_root {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hinj : InjOn g (ball 0 1)) (h0 : g 0 = 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z ^ 3 = g (z ^ 3) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set g₁ := dslope g 0
  have hg₁ : DifferentiableOn ℂ g₁ (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hg
  have hfac : ∀ z, z * g₁ z = g z := fun z ↦ by
    have := sub_smul_dslope g 0 z
    rwa [sub_zero, h0, sub_zero] at this
  have hg₁0 : ∀ z ∈ ball (0 : ℂ) 1, g₁ z ≠ 0 := by
    intro z hz h
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [show g₁ 0 = deriv g 0 from dslope_same g 0] at h
      exact TauCeti.deriv_ne_zero_of_injOn hg isOpen_ball hinj h00 h
    · refine hz0 (hinj hz h00 ?_)
      rw [h0, ← hfac, h, mul_zero]
  obtain ⟨L, hL⟩ := ((hg₁.deriv isOpen_ball).div hg₁ hg₁0).isExactOn_ball
  set q := fun z ↦ g₁ z * cexp (-L z)
  have hq : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt q 0 z := by
    intro z hz
    have h1 := (hg₁.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    refine (h1.mul (hL z hz).neg.cexp).congr_deriv ?_
    have := hg₁0 z hz
    rw [Pi.div_apply]
    field_simp
    ring
  have hqc : ∀ z ∈ ball (0 : ℂ) 1, q z = q 0 := fun z hz ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
      (fun w hw ↦ (hq w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hq w hw).deriv) hz h00
  have hq0 : q 0 ≠ 0 := mul_ne_zero (hg₁0 0 h00) (exp_ne_zero _)
  set k := fun z ↦ cexp ((L z + log (q 0)) / 3)
  have hk : ∀ z ∈ ball (0 : ℂ) 1, k z ^ 3 = g₁ z := by
    intro z hz
    rw [← exp_natCast_mul, show ((3 : ℕ) : ℂ) * ((L z + log (q 0)) / 3) = L z + log (q 0) by
      push_cast; ring, exp_add, exp_log hq0, ← hqc z hz]
    change cexp (L z) * (g₁ z * cexp (-L z)) = g₁ z
    rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hcube : MapsTo (fun z : ℂ ↦ z ^ 3) (ball 0 1) (ball 0 1) :=
    mapsTo_pow_ball three_ne_zero
  have hf3 : ∀ z ∈ ball (0 : ℂ) 1, (z * k (z ^ 3)) ^ 3 = g (z ^ 3) := fun z hz ↦ by
    rw [mul_pow, hk _ (hcube hz), hfac]
  refine ⟨fun z ↦ z * k (z ^ 3), ?_, fun z hz w hw h ↦ ?_, zero_mul _, hf3⟩
  · have hkd : DifferentiableOn ℂ k (ball 0 1) := fun z hz ↦
      (((hL z hz).differentiableAt.add_const _).div_const 3).cexp.differentiableWithinAt
    exact differentiableOn_id.mul (hkd.comp (differentiableOn_id.pow 3) hcube)
  · change z * k (z ^ 3) = w * k (w ^ 3) at h
    have h3 : z ^ 3 = w ^ 3 := hinj (hcube hz) (hcube hw) (by rw [← hf3 z hz, ← hf3 w hw, h])
    rw [h3] at h
    exact mul_right_cancel₀ (exp_ne_zero _) h

end PolyaTchebotarev
