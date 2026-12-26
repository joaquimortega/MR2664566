/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.Fold

/-!
# A conformal map of the half disc onto the disc

For `T > 0` the rational function
`halfDiscMap μ T ζ = e^{iμ} (2iζ + T (ζ² + 1)) / (2iζ - T (ζ² + 1))` is a homeomorphism of the
closed upper half disc onto the closed disc, conformal in the interior. On the half circle
`halfDiscMap μ T (cis φ) = cis (halfDiscArg μ T φ)`, with
`halfDiscArg μ T φ = μ - 2 arctan (T cos φ)`, and the segment `[-1, 1]` goes to the rest of the
circle.

* `halfDiscMap_cis`, `norm_halfDiscMap_ofReal`: the values on the boundary;
* `exists_halfDiscInv`: the inverse map.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter
open scoped Real Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The closed upper half disc. -/
def closedHalfDisc : Set ℂ := {ζ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im}

/-- The open upper half disc. -/
def openHalfDisc : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ 0 < ζ.im}

/-- The map of the half disc onto the disc. -/
def halfDiscMap (μ T : ℝ) (ζ : ℂ) : ℂ :=
  cis μ * ((2 * I * ζ + T * (ζ ^ 2 + 1)) / (2 * I * ζ - T * (ζ ^ 2 + 1)))

/-- The argument of `halfDiscMap μ T` on the half circle. -/
def halfDiscArg (μ T φ : ℝ) : ℝ := μ - 2 * Real.arctan (T * Real.cos φ)

variable {μ T : ℝ}

/-- `|2iζ + T(ζ² + 1)|² - |2iζ - T(ζ² + 1)|²`: the sign of `|halfDiscMap μ T ζ| - 1`. -/
private lemma normSq_sub_normSq (T : ℝ) (ζ : ℂ) :
    normSq (2 * I * ζ + T * (ζ ^ 2 + 1)) - normSq (2 * I * ζ - T * (ζ ^ 2 + 1)) =
      -(8 * T * (ζ.im * (1 - normSq ζ))) := by
  simp [normSq_apply, pow_two]
  ring

/-- The denominator does not vanish on the closed half disc. -/
theorem halfDiscMap_den_ne_zero (hT : 0 < T) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc) :
    2 * I * ζ - T * (ζ ^ 2 + 1) ≠ 0 := by
  intro h
  have h1 := normSq_sub_normSq T ζ
  rw [h, map_zero, sub_zero, sub_eq_zero.1 h, ← two_mul, ← sub_eq_zero.1 h] at h1
  have h2 : 0 ≤ 1 - normSq ζ := by
    rw [normSq_eq_norm_sq]
    nlinarith [hζ.1, norm_nonneg ζ]
  have h3 : normSq (2 * (2 * I * ζ)) = 0 := by
    refine le_antisymm ?_ (normSq_nonneg _)
    rw [h1]
    have := mul_nonneg hT.le (mul_nonneg hζ.2 h2)
    linarith
  have h4 : ζ = 0 := by simpa using h3
  rw [h4] at h
  simp [hT.ne'] at h

/-- `1 + i tan θ` and `1 - i tan θ` in terms of `cis`. -/
private lemma one_add_mul_I_eq (x : ℝ) :
    (1 : ℂ) + x * I = (√(1 + x ^ 2) : ℝ) * cis (Real.arctan x) := by
  have h : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [cis, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  have h' : ((√(1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  push_cast
  field_simp

/-- The Cayley transform of a real number. -/
private lemma cayley_ofReal (x : ℝ) : (I + x) / (I - x) = cis (-(2 * Real.arctan x)) := by
  have h1 : I - x ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  rw [div_eq_iff h1]
  have h2 := one_add_mul_I_eq x
  have h3 := one_add_mul_I_eq (-x)
  rw [neg_sq, Real.arctan_neg] at h3
  have h4 : cis (-(2 * Real.arctan x)) * cis (Real.arctan x) = cis (-Real.arctan x) := by
    rw [← cis_add]
    ring_nf
  have h5 : I + x = I * (1 + ((-x : ℝ) : ℂ) * I) := by
    push_cast
    linear_combination (x : ℂ) * I_sq
  have h6 : I - x = I * (1 + (x : ℂ) * I) := by linear_combination -(x : ℂ) * I_sq
  rw [h5, h6, h2, h3, ← h4]
  ring

/-- The values on the circle. -/
theorem halfDiscMap_cis (φ : ℝ) :
    halfDiscMap μ T (cis φ) = cis (halfDiscArg μ T φ) := by
  have h0 : cis φ ≠ 0 := cis_ne_zero φ
  have hsq : cis φ ^ 2 + 1 = 2 * (Real.cos φ : ℂ) * cis φ := by
    have h1 : cis φ * cis (-φ) = 1 := by
      rw [← cis_add, add_neg_cancel, cis]
      simp
    have h2 : 2 * (Real.cos φ : ℂ) = cis φ + cis (-φ) := by
      rw [ofReal_cos, Complex.two_cos, cis, cis, ofReal_neg]
    rw [h2]
    linear_combination -h1
  have hnum : 2 * I * cis φ + T * (cis φ ^ 2 + 1) =
      2 * cis φ * (I + ((T * Real.cos φ : ℝ) : ℂ)) := by
    rw [hsq]
    push_cast
    ring
  have hden : 2 * I * cis φ - T * (cis φ ^ 2 + 1) =
      2 * cis φ * (I - ((T * Real.cos φ : ℝ) : ℂ)) := by
    rw [hsq]
    push_cast
    ring
  rw [halfDiscMap, hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero h0),
    cayley_ofReal, ← cis_add, halfDiscArg, ← sub_eq_add_neg]

/-- The norm of `halfDiscMap μ T ζ` as a quotient. -/
private lemma norm_halfDiscMap (μ T : ℝ) (ζ : ℂ) :
    ‖halfDiscMap μ T ζ‖ =
      ‖2 * I * ζ + T * (ζ ^ 2 + 1)‖ / ‖2 * I * ζ - T * (ζ ^ 2 + 1)‖ := by
  rw [halfDiscMap, norm_mul, norm_cis, one_mul, norm_div]

/-- The diameter goes to the circle. -/
theorem norm_halfDiscMap_ofReal (hT : 0 < T) (x : ℝ) : ‖halfDiscMap μ T x‖ = 1 := by
  have h1 := normSq_sub_normSq T x
  rw [ofReal_im, zero_mul, mul_zero, neg_zero, sub_eq_zero, normSq_eq_norm_sq,
    normSq_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h1
  have h2 : 2 * I * x - T * ((x : ℂ) ^ 2 + 1) ≠ 0 := by
    intro h
    have h3 : -(T * (x ^ 2 + 1)) = 0 := by simpa [pow_two] using congrArg Complex.re h
    have : 0 < T * (x ^ 2 + 1) := by positivity
    linarith
  rw [norm_halfDiscMap, h1, div_self (norm_ne_zero_iff.2 h2)]

/-- The closed half disc goes into the closed disc. -/
private lemma norm_halfDiscMap_le (μ : ℝ) (hT : 0 < T) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc) :
    ‖halfDiscMap μ T ζ‖ ≤ 1 := by
  have h1 := normSq_sub_normSq T ζ
  have h2 : 0 ≤ 1 - normSq ζ := by
    rw [normSq_eq_norm_sq]
    nlinarith [hζ.1, norm_nonneg ζ]
  have h3 := mul_nonneg hT.le (mul_nonneg hζ.2 h2)
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h1
  rw [norm_halfDiscMap, div_le_one (norm_pos_iff.2 (halfDiscMap_den_ne_zero hT hζ)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith

/-- The open half disc goes into the open disc. -/
private lemma norm_halfDiscMap_lt (μ : ℝ) (hT : 0 < T) {ζ : ℂ} (hζ : ζ ∈ openHalfDisc) :
    ‖halfDiscMap μ T ζ‖ < 1 := by
  have h1 := normSq_sub_normSq T ζ
  have h2 : 0 < 1 - normSq ζ := by
    rw [normSq_eq_norm_sq]
    nlinarith [hζ.1, norm_nonneg ζ]
  have h3 := mul_pos hT (mul_pos hζ.2 h2)
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h1
  have h4 : ζ ∈ closedHalfDisc := ⟨hζ.1.le, hζ.2.le⟩
  rw [norm_halfDiscMap, div_lt_one (norm_pos_iff.2 (halfDiscMap_den_ne_zero hT h4)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith

/-- `halfDiscMap μ T` is injective on the closed half disc. -/
private lemma injOn_halfDiscMap (μ : ℝ) (hT : 0 < T) : InjOn (halfDiscMap μ T) closedHalfDisc := by
  intro ζ hζ ξ hξ h
  have hμ : cis μ ≠ 0 := cis_ne_zero μ
  have h1 := mul_left_cancel₀ hμ h
  rw [div_eq_div_iff (halfDiscMap_den_ne_zero hT hζ) (halfDiscMap_den_ne_zero hT hξ)] at h1
  have h2 : (4 * I * T) * ((ξ - ζ) * (ζ * ξ - 1)) = 0 := by linear_combination -h1
  have h3 : (4 * I * T : ℂ) ≠ 0 := by simp [hT.ne']
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3) with h4 | h4
  · exact (sub_eq_zero.1 h4).symm
  have h5 : ζ * ξ = 1 := sub_eq_zero.1 h4
  have h6 : ‖ζ‖ * ‖ξ‖ = 1 := by rw [← norm_mul, h5, norm_one]
  have h7 : ‖ζ‖ = 1 := le_antisymm hζ.1 (by
    have := mul_le_mul_of_nonneg_left hξ.1 (norm_nonneg ζ)
    linarith)
  have h8 : ξ = starRingEnd ℂ ζ := by
    rw [← inv_eq_of_mul_eq_one_right h5, inv_def, normSq_eq_norm_sq, h7]
    simp
  have h9 : ζ.im = 0 := by
    have := hξ.2
    rw [h8, conj_im] at this
    linarith [hζ.2]
  rw [h8, conj_eq_iff_im.2 h9]

/-- A root of `ζ² + 1 = 2cζ` in the closed half disc, if `Im c ≤ 0`. -/
private lemma exists_root_mem_closedHalfDisc {c : ℂ} (hc : c.im ≤ 0) :
    ∃ ζ ∈ closedHalfDisc, ζ ^ 2 + 1 = 2 * c * ζ := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 1) two_pos
  obtain ⟨r, r', hrr, hsum, hle⟩ : ∃ r r' : ℂ, r * r' = 1 ∧ r + r' = 2 * c ∧ ‖r‖ ≤ ‖r'‖ := by
    have h1 : (c + d) * (c - d) = 1 := by linear_combination -hd
    rcases le_total ‖c + d‖ ‖c - d‖ with h | h
    · exact ⟨c + d, c - d, h1, by ring, h⟩
    · exact ⟨c - d, c + d, by rw [mul_comm, h1], by ring, h⟩
  have hn : ‖r‖ * ‖r'‖ = 1 := by rw [← norm_mul, hrr, norm_one]
  have hr1 : ‖r‖ ≤ 1 := by nlinarith [norm_nonneg r]
  have hroot : ∀ x y : ℂ, x * y = 1 → x + y = 2 * c → x ^ 2 + 1 = 2 * c * x :=
    fun x y h1 h2 ↦ by linear_combination x * h2 - h1
  rcases le_or_gt 0 r.im with him | him
  · exact ⟨r, ⟨hr1, him⟩, hroot r r' hrr hsum⟩
  have hr0 : r ≠ 0 := left_ne_zero_of_mul_eq_one hrr
  have hr' : r' = r⁻¹ := (inv_eq_of_mul_eq_one_right hrr).symm
  have him' : r'.im = -r.im / normSq r := by rw [hr', inv_im]
  have hN : 0 < normSq r := normSq_pos.2 hr0
  have hr'im : 0 ≤ r'.im := by
    rw [him']
    exact div_nonneg (by linarith) hN.le
  refine ⟨r', ⟨?_, hr'im⟩, hroot r' r (by rw [mul_comm, hrr]) (by rw [add_comm, hsum])⟩
  have hsumim : r.im + r'.im ≤ 0 := by
    rw [← add_im, hsum, mul_im]
    norm_num
    linarith
  have h1 : 1 ≤ normSq r := by
    rw [him', ← le_sub_iff_add_le', zero_sub, div_le_iff₀ hN] at hsumim
    nlinarith
  rw [normSq_eq_norm_sq] at h1
  have h2 : ‖r‖ = 1 := le_antisymm hr1 (by nlinarith [norm_nonneg r])
  rw [h2, one_mul] at hn
  exact hn.le

/-- `halfDiscMap μ T` maps the closed half disc onto the closed disc. -/
private lemma surjOn_halfDiscMap (μ : ℝ) (hT : 0 < T) :
    SurjOn (halfDiscMap μ T) closedHalfDisc (closedBall 0 1) := by
  intro w hw
  have hμ : cis μ ≠ 0 := cis_ne_zero μ
  obtain ⟨v, rfl⟩ : ∃ v, w = cis μ * v := ⟨w / cis μ, (mul_div_cancel₀ w hμ).symm⟩
  have hv : ‖v‖ ≤ 1 := by simpa [norm_cis] using hw
  rcases eq_or_ne v (-1) with rfl | hv1
  · refine ⟨0, ⟨by simp, by simp⟩, ?_⟩
    have : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    simp [halfDiscMap, this]
  have hv2 : 1 + v ≠ 0 := fun h ↦ hv1 (by linear_combination h)
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  set c : ℂ := I * ((v - 1) / (v + 1)) / T with hc
  have hcim : c.im ≤ 0 := by
    have h1 : ((v - 1) / (v + 1)).re ≤ 0 := by
      rw [div_re, ← add_div]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
      have h2 : normSq v ≤ 1 := by
        rw [normSq_eq_norm_sq]
        nlinarith [norm_nonneg v]
      rw [normSq_apply] at h2
      simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
      nlinarith
    rw [hc, div_ofReal_im, I_mul_im]
    exact div_nonpos_of_nonpos_of_nonneg h1 hT.le
  obtain ⟨ζ, hζ, hroot⟩ := exists_root_mem_closedHalfDisc hcim
  refine ⟨ζ, hζ, ?_⟩
  rw [halfDiscMap]
  congr 1
  rw [div_eq_iff (halfDiscMap_den_ne_zero hT hζ), hroot, hc]
  have hv3 : v + 1 ≠ 0 := by rwa [add_comm]
  field_simp
  ring

/-- The diameter goes to the arc between `halfDiscArg μ T π` and `halfDiscArg μ T 0 + 2π`. -/
theorem exists_halfDiscMap_ofReal_eq (hT : 0 < T) {θ : ℝ}
    (hθ : θ ∈ Icc (μ + 2 * Real.arctan T) (μ - 2 * Real.arctan T + 2 * π)) :
    ∃ x ∈ Icc (-1 : ℝ) 1, halfDiscMap μ T x = cis θ := by
  obtain ⟨ζ, hζ, h⟩ := surjOn_halfDiscMap μ hT (show cis θ ∈ closedBall 0 1 by simp [norm_cis])
  have hre : ∀ x : ℝ, ‖(x : ℂ)‖ ≤ 1 → x ∈ Icc (-1 : ℝ) 1 := fun x hx ↦ by
    rwa [norm_real, Real.norm_eq_abs, abs_le] at hx
  rcases hζ.2.eq_or_lt with him | him
  · have h1 : (ζ.re : ℂ) = ζ := Complex.ext rfl (by simpa using him)
    exact ⟨ζ.re, hre _ (by rw [h1]; exact hζ.1), by rw [h1, h]⟩
  have hn : ‖ζ‖ = 1 := by
    refine le_antisymm hζ.1 (not_lt.1 fun hlt ↦ ?_)
    have := norm_halfDiscMap_lt μ hT ⟨hlt, him⟩
    rw [h, norm_cis] at this
    exact lt_irrefl _ this
  have hζφ : cis ζ.arg = ζ := by
    have := norm_mul_exp_arg_mul_I ζ
    rwa [hn, ofReal_one, one_mul] at this
  set φ := ζ.arg with hφ
  rw [← hζφ, halfDiscMap_cis, cis_eq_cis_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [halfDiscArg] at hk
  set a := Real.arctan T
  have ha : a < π / 2 := Real.arctan_lt_pi_div_two T
  have ha0 : 0 < a := Real.arctan_pos.2 hT
  have hmono : ∀ y ∈ Icc (-1 : ℝ) 1, -a ≤ Real.arctan (T * y) ∧ Real.arctan (T * y) ≤ a := by
    intro y hy
    rw [← Real.arctan_neg]
    exact ⟨Real.arctan_strictMono.monotone (by nlinarith [hy.1]),
      Real.arctan_strictMono.monotone (by nlinarith [hy.2])⟩
  have hb := hmono _ ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
  -- `θ - halfDiscArg μ T φ = -k·2π` lies in `[0, 2π]`
  have h4 : θ = μ - 2 * Real.arctan (T * Real.cos φ) - k * (2 * π) := by linarith
  have h5 : (0 : ℤ) ≤ -k := by
    by_contra h6
    have h7 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
    nlinarith [hθ.1, hb.1, Real.pi_gt_three]
  have h8 : -k ≤ 1 := by
    by_contra h6
    have h7 : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
    nlinarith [hθ.2, hb.2, Real.pi_gt_three]
  rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
    have h9 : θ = μ + 2 * a := by
      rw [Int.cast_zero, zero_mul, sub_zero] at h4
      linarith [hθ.1, hb.1]
    have h10 := halfDiscMap_cis (μ := μ) (T := T) π
    have h11 : cis π = -1 := by rw [cis, exp_pi_mul_I]
    rw [h11, halfDiscArg, Real.cos_pi, mul_neg_one, Real.arctan_neg] at h10
    rw [ofReal_neg, ofReal_one, h10, h9]
    ring_nf
    rfl
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    have h9 : θ = μ - 2 * a + 2 * π := by
      push_cast at h4
      linarith [hθ.2, hb.2]
    have h10 := halfDiscMap_cis (μ := μ) (T := T) 0
    have h11 : cis 0 = 1 := by simp [cis]
    rw [h11, halfDiscArg, Real.cos_zero, mul_one] at h10
    rw [ofReal_one, h10, h9, cis_add_two_pi]

/-- The derivative of `halfDiscMap μ T` does not vanish in the open half disc. -/
private lemma hasDerivAt_halfDiscMap (μ : ℝ) (hT : 0 < T) {ζ : ℂ} (hζ : ζ ∈ openHalfDisc) :
    ∃ d ≠ 0, HasDerivAt (halfDiscMap μ T) d ζ := by
  have hden := halfDiscMap_den_ne_zero hT (show ζ ∈ closedHalfDisc from ⟨hζ.1.le, hζ.2.le⟩)
  have hμ : cis μ ≠ 0 := cis_ne_zero μ
  have h1 : HasDerivAt (fun z : ℂ ↦ 2 * I * z) (2 * I) ζ := by
    simpa using (hasDerivAt_id ζ).const_mul (2 * I)
  have h2 : HasDerivAt (fun z : ℂ ↦ (T : ℂ) * (z ^ 2 + 1)) (T * (2 * ζ)) ζ := by
    simpa using ((hasDerivAt_pow 2 ζ).add_const 1).const_mul (T : ℂ)
  have h3 := (((h1.add h2).div (h1.sub h2) hden).const_mul (cis μ))
  refine ⟨_, ?_, h3⟩
  refine mul_ne_zero hμ (div_ne_zero ?_ (pow_ne_zero 2 hden))
  have h4 : (2 * I + T * (2 * ζ)) * (2 * I * ζ - T * (ζ ^ 2 + 1)) -
      (2 * I * ζ + T * (ζ ^ 2 + 1)) * (2 * I - T * (2 * ζ)) = 4 * I * T * (ζ ^ 2 - 1) := by
    ring
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [h4]
  refine mul_ne_zero (by simp [hT.ne']) (sub_ne_zero.2 fun h ↦ ?_)
  have h5 : ‖ζ‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
  nlinarith [hζ.1, norm_nonneg ζ]

/-- The inverse of `halfDiscMap μ T` on the closed half disc. -/
theorem exists_halfDiscInv (μ : ℝ) (hT : 0 < T) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ DifferentiableOn ℂ E (ball 0 1) ∧
      MapsTo E (ball 0 1) openHalfDisc ∧ MapsTo E (closedBall 0 1) closedHalfDisc ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, halfDiscMap μ T (E z) = z) ∧
      (∀ ζ ∈ closedHalfDisc, halfDiscMap μ T ζ ∈ closedBall 0 1 ∧ E (halfDiscMap μ T ζ) = ζ) ∧
      ∀ ζ ∈ openHalfDisc, halfDiscMap μ T ζ ∈ ball 0 1 := by
  set f := halfDiscMap μ T with hf
  set E := Function.invFunOn f closedHalfDisc
  have hsurj := surjOn_halfDiscMap μ hT
  have hinj := injOn_halfDiscMap μ hT
  have hEm : MapsTo E (closedBall 0 1) closedHalfDisc := hsurj.mapsTo_invFunOn
  have hfE : ∀ z ∈ closedBall (0 : ℂ) 1, f (E z) = z := fun z hz ↦ hsurj.rightInvOn_invFunOn hz
  have hEf : ∀ ζ ∈ closedHalfDisc, f ζ ∈ closedBall 0 1 ∧ E (f ζ) = ζ := fun ζ hζ ↦
    ⟨mem_closedBall_zero_iff.2 (norm_halfDiscMap_le μ hT hζ), hinj.leftInvOn_invFunOn hζ⟩
  have hK : IsCompact closedHalfDisc := by
    have : closedHalfDisc = closedBall 0 1 ∩ {ζ : ℂ | 0 ≤ ζ.im} := by
      ext ζ
      simp [closedHalfDisc]
    rw [this]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_im)
  have hfc : ContinuousOn f closedHalfDisc := by
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun ζ hζ ↦
      halfDiscMap_den_ne_zero hT hζ) <;> fun_prop
  have hEc : ContinuousOn E (closedBall 0 1) := by
    refine continuousOn_iff_isClosed.2 fun t ht ↦ ⟨f '' (closedHalfDisc ∩ t),
      ((hK.inter_right ht).image_of_continuousOn (hfc.mono inter_subset_left)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hzt, hz⟩
      exact ⟨⟨E z, ⟨hEm hz, hzt⟩, hfE z hz⟩, hz⟩
    · rintro ⟨⟨ζ, ⟨hζ, hζt⟩, rfl⟩, hz⟩
      exact ⟨by rwa [mem_preimage, (hEf ζ hζ).2], hz⟩
  have hEo : MapsTo E (ball 0 1) openHalfDisc := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h1 := hEm hz'
    have h2 := hfE z hz'
    rw [mem_ball_zero_iff] at hz
    refine ⟨h1.1.lt_of_ne fun h ↦ ?_, h1.2.lt_of_ne fun h ↦ ?_⟩
    · have h3 : cis (E z).arg = E z := by
        have := norm_mul_exp_arg_mul_I (E z)
        rwa [h, ofReal_one, one_mul] at this
      rw [← h2, hf, ← h3, halfDiscMap_cis, norm_cis] at hz
      exact lt_irrefl _ hz
    · have h3 : ((E z).re : ℂ) = E z := Complex.ext rfl (by simpa using h)
      rw [← h2, hf, ← h3, norm_halfDiscMap_ofReal hT] at hz
      exact lt_irrefl _ hz
  refine ⟨E, hEc, fun z hz ↦ ?_, hEo, hEm, hfE, hEf,
    fun ζ hζ ↦ mem_ball_zero_iff.2 (norm_halfDiscMap_lt μ hT hζ)⟩
  obtain ⟨d, hd, hder⟩ := hasDerivAt_halfDiscMap μ hT (hEo hz)
  have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  refine (HasDerivAt.of_local_left_inverse (hEc.continuousAt hnhds) hder hd ?_).differentiableAt
    |>.differentiableWithinAt
  filter_upwards [hnhds] with w hw using hfE w hw

end PolyaTchebotarev
