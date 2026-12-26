/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.Defs
public import PolyaTchebotarev.Gluing.FoldExtension
public import PolyaTchebotarev.Gluing.HalfDisc

/-!
# The fold given by an identification of the half circle

Let `s` be a bi-Lipschitz identification of two adjacent arcs of lengths `ℓ` and `m`, `ℓ + m < 2π`.
With `μ = α + (ℓ - m) / 2` and `T = tan ((ℓ + m) / 4)` the function `halfDiscArg μ T` is an
increasing map of `[0, π]` onto `[α - m, α + ℓ]`. The identification becomes a decreasing involution
of `[0, π]`, and with its mirror image it gives a fold of the circle that commutes with the
conjugation (`exists_isFold_halfCircle`).

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {ℓ m : ℝ} {s : ℝ → ℝ}

/-- `arctan` of the parameter `T = tan ((ℓ + m) / 4)`. -/
theorem IsArcIdentification.arctan_tan (hs : IsArcIdentification ℓ m s) (hℓm : ℓ + m < 2 * π) :
    0 < Real.tan ((ℓ + m) / 4) ∧ 2 * Real.arctan (Real.tan ((ℓ + m) / 4)) = (ℓ + m) / 2 := by
  have hℓ := hs.length_pos
  have hm : 0 ≤ m := by
    rw [← hs.map_length, ← hs.map_zero]
    exact hs.strictMonoOn.monotoneOn (left_mem_Icc.2 hℓ.le) (right_mem_Icc.2 hℓ.le) hℓ.le
  have h1 : 0 < (ℓ + m) / 4 := by linarith
  have h2 : (ℓ + m) / 4 < π / 2 := by linarith
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2, ?_⟩
  rw [Real.arctan_tan (by linarith [Real.pi_pos]) h2]
  ring

/-- If `g` decreases and `g x + K x` increases on `A`, then `g` is `K`-Lipschitz on `A`. -/
private lemma abs_sub_le_of_antitoneOn {g : ℝ → ℝ} {K : ℝ} {A : Set ℝ} (hanti : AntitoneOn g A)
    (hmono : MonotoneOn (fun x ↦ g x + K * x) A) {u v : ℝ} (hu : u ∈ A) (hv : v ∈ A) :
    |g u - g v| ≤ K * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]
    exact this hv hu (le_of_not_ge huv)
  have h1 := hanti hu hv huv
  have h2 := hmono hu hv huv
  simp only at h2
  rw [abs_of_nonneg (sub_nonneg.2 h1), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  linarith

/-- `arctan` is `1`-Lipschitz. -/
private lemma abs_arctan_sub_arctan_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have h1 : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_arctan, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith
  simpa [Real.dist_eq] using h1.dist_le_mul a b

/-- The Lipschitz constant of `tan` on `[-A, A]`. -/
private lemma abs_tan_sub_tan_le {A a b : ℝ} (hA : A < π / 2) (ha : a ∈ Icc (-A) A)
    (hb : b ∈ Icc (-A) A) : |Real.tan a - Real.tan b| ≤ 1 / Real.cos A ^ 2 * |a - b| := by
  have hA0 : 0 ≤ A := by linarith [ha.1, ha.2]
  have hsub : Icc (-A) A ⊆ Ioo (-(π / 2)) (π / 2) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcA := Real.cos_pos_of_mem_Ioo (hsub ⟨by linarith, le_refl A⟩)
  have hder : ∀ x ∈ Icc (-A) A, ‖deriv Real.tan x‖ ≤ 1 / Real.cos A ^ 2 := by
    intro x hx
    have h1 := Real.cos_pos_of_mem_Ioo (hsub hx)
    have h2 : Real.cos A ≤ Real.cos x := by
      rw [← Real.cos_abs x]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos])
        (abs_le.2 hx)
    rw [Real.deriv_tan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (pow_pos hcA 2) (pow_le_pow_left₀ hcA.le h2 2)
  have h := (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (Real.hasDerivAt_tan
      (Real.cos_pos_of_mem_Ioo (hsub hx)).ne').differentiableAt) hder hb ha
  simpa only [Real.norm_eq_abs] using h

/-! ### The coordinate `x ↦ μ - 2 arctan (T x)` -/

/-- The coordinate of the arguments by `[-1, 1]`; `halfDiscArg μ T φ = coord μ T (cos φ)`. -/
private def coord (μ T x : ℝ) : ℝ := μ - 2 * Real.arctan (T * x)

/-- The inverse of `coord μ T`. -/
private def coordInv (μ T u : ℝ) : ℝ := Real.tan ((μ - u) / 2) / T

variable {μ T : ℝ}

/-- `coordInv` is a left inverse of `coord`. -/
private lemma coordInv_coord (hT : T ≠ 0) (x : ℝ) : coordInv μ T (coord μ T x) = x := by
  have e : (μ - (μ - 2 * Real.arctan (T * x))) / 2 = Real.arctan (T * x) := by ring
  rw [coordInv, coord, e, Real.tan_arctan, mul_div_cancel_left₀ x hT]

/-- `(μ - u) / 2` for `u` in the image of `coord μ T`. -/
private lemma half_sub_mem {u : ℝ}
    (hu : u ∈ Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T)) :
    (μ - u) / 2 ∈ Icc (-Real.arctan T) (Real.arctan T) ∧
      (μ - u) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have h1 := Real.arctan_lt_pi_div_two T
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hu.1, hu.2]

/-- `coordInv` is a right inverse of `coord` on the interval of arguments. -/
private lemma coord_coordInv (hT : T ≠ 0) {u : ℝ}
    (hu : u ∈ Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T)) :
    coord μ T (coordInv μ T u) = u := by
  have h := (half_sub_mem hu).2
  rw [coord, coordInv, mul_div_cancel₀ _ hT, Real.arctan_tan h.1 h.2]
  ring

/-- `coord` maps `[-1, 1]` into the interval of arguments. -/
private lemma mapsTo_coord (hT : 0 < T) : MapsTo (coord μ T) (Icc (-1) 1)
    (Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T)) := fun x hx ↦ by
  have h1 : Real.arctan (T * x) ≤ Real.arctan T :=
    Real.arctan_strictMono.monotone (by nlinarith [hx.2])
  have h2 : -Real.arctan T ≤ Real.arctan (T * x) := by
    rw [← Real.arctan_neg]
    exact Real.arctan_strictMono.monotone (by nlinarith [hx.1])
  exact ⟨by rw [coord]; linarith, by rw [coord]; linarith⟩

/-- `coordInv` maps the interval of arguments into `[-1, 1]`. -/
private lemma mapsTo_coordInv (hT : 0 < T) : MapsTo (coordInv μ T)
    (Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T)) (Icc (-1) 1) := fun u hu ↦ by
  obtain ⟨h1, h2⟩ := half_sub_mem hu
  have hA0 : 0 < Real.arctan T := Real.arctan_pos.2 hT
  have hA2 := Real.arctan_lt_pi_div_two T
  have htan : Real.tan (Real.arctan T) = T := Real.tan_arctan T
  have hA : Real.arctan T ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, hA2⟩
  have hA' : -Real.arctan T ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have h3 : Real.tan ((μ - u) / 2) ≤ T :=
    (Real.strictMonoOn_tan.monotoneOn h2 hA h1.2).trans_eq htan
  have h4 : -T ≤ Real.tan ((μ - u) / 2) := by
    have := Real.strictMonoOn_tan.monotoneOn hA' h2 h1.1
    rwa [Real.tan_neg, htan] at this
  exact ⟨(le_div_iff₀ hT).2 (by linarith), (div_le_one hT).2 h3⟩

/-- `coord` is decreasing. -/
private lemma antitone_coord (hT : 0 < T) : Antitone (coord μ T) := fun x y hxy ↦ by
  have := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left hxy hT.le)
  simp only [coord]
  linarith

/-- `coordInv` is decreasing on the interval of arguments. -/
private lemma antitoneOn_coordInv (hT : 0 < T) : AntitoneOn (coordInv μ T)
    (Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T)) := fun u hu v hv huv ↦
  div_le_div_of_nonneg_right
    (Real.strictMonoOn_tan.monotoneOn (half_sub_mem hv).2 (half_sub_mem hu).2 (by linarith)) hT.le

/-- `coord` is `2T`-Lipschitz. -/
private lemma abs_coord_sub_le (hT : 0 < T) (x y : ℝ) :
    |coord μ T x - coord μ T y| ≤ 2 * T * |x - y| := by
  have e : coord μ T x - coord μ T y = 2 * (Real.arctan (T * y) - Real.arctan (T * x)) := by
    rw [coord, coord]
    ring
  have h1 := abs_arctan_sub_arctan_le (T * y) (T * x)
  rw [← mul_sub, abs_mul, abs_of_pos hT, abs_sub_comm y] at h1
  rw [e, abs_mul, abs_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 two_pos.le

/-- The Lipschitz constant of `coordInv` on the interval of arguments. -/
private lemma abs_coordInv_sub_le (hT : 0 < T) {u v : ℝ}
    (hu : u ∈ Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T))
    (hv : v ∈ Icc (μ - 2 * Real.arctan T) (μ + 2 * Real.arctan T)) :
    |coordInv μ T u - coordInv μ T v| ≤ (1 + T ^ 2) / (2 * T) * |u - v| := by
  have h1 := abs_tan_sub_tan_le (Real.arctan_lt_pi_div_two T) (half_sub_mem hu).1
    (half_sub_mem hv).1
  have e : (μ - u) / 2 - (μ - v) / 2 = (v - u) / 2 := by ring
  rw [e, abs_div, abs_two, abs_sub_comm v, Real.cos_sq_arctan, one_div_one_div] at h1
  rw [coordInv, coordInv, div_sub_div_same, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- In the coordinate `x ↦ μ - 2 arctan (T x)`, a decreasing bi-Lipschitz map of `[-1, 1]` onto
`[α - m, α + ℓ]`, the identification becomes a decreasing bi-Lipschitz involution `t` of
`[-1, 1]`. -/
private lemma exists_involution (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) (α : ℝ) :
    ∃ (t : ℝ → ℝ) (Λ : ℝ), 0 < Λ ∧ MapsTo t (Icc (-1) 1) (Icc (-1) 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, t (t x) = x) ∧ AntitoneOn t (Icc (-1) 1) ∧ t 1 = -1 ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |t x - t y| ≤ Λ * |x - y|) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc 0 ℓ,
        coord (α + (ℓ - m) / 2) (Real.tan ((ℓ + m) / 4)) y = α + x →
          coord (α + (ℓ - m) / 2) (Real.tan ((ℓ + m) / 4)) (t y) = α - s x := by
  obtain ⟨g, K, hK, hgR, hgm, hgmaps, hginv, hganti, hgmono⟩ := hs.exists_fold_period hL α
  obtain ⟨hT, h2A⟩ := hs.arctan_tan hℓm
  set T := Real.tan ((ℓ + m) / 4)
  set μ := α + (ℓ - m) / 2 with hμ
  have hlo : μ - 2 * Real.arctan T = α - m := by rw [hμ]; linarith
  have hhi : μ + 2 * Real.arctan T = α + ℓ := by rw [hμ]; linarith
  have hhm := mapsTo_coord (μ := μ) hT
  have hkm := mapsTo_coordInv (μ := μ) hT
  have hhk := fun u ↦ coord_coordInv (μ := μ) (u := u) hT.ne'
  have hkh := coordInv_coord (μ := μ) hT.ne'
  rw [hlo, hhi] at hhm hkm hhk
  refine ⟨fun x ↦ coordInv μ T (g (coord μ T x)), K * (1 + T ^ 2) + 1, by positivity,
    fun x hx ↦ hkm (hgmaps (hhm hx)), fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_,
    fun x hx y hy ↦ ?_, fun y hy x hx h ↦ ?_⟩
  · simp only [hhk _ (hgmaps (hhm hx)), hginv _ (hhm hx), hkh]
  · have h1 := hganti (hhm hy) (hhm hx) (antitone_coord hT hxy)
    have h2 := antitoneOn_coordInv (μ := μ) hT
    rw [hlo, hhi] at h2
    exact h2 (hgmaps (hhm hx)) (hgmaps (hhm hy)) h1
  · have e : coord μ T 1 = α - m := by rw [coord, mul_one, hlo]
    have e' : α + ℓ = coord μ T (-1) := by
      rw [coord, mul_neg_one, Real.arctan_neg]
      linarith
    simp only [e, hgm]
    rw [e', hkh]
  · have hk := abs_coordInv_sub_le (μ := μ) hT (u := g (coord μ T x)) (v := g (coord μ T y))
    rw [hlo, hhi] at hk
    refine (hk (hgmaps (hhm hx)) (hgmaps (hhm hy))).trans ?_
    have h1 := (abs_sub_le_of_antitoneOn hganti hgmono (hhm hx) (hhm hy)).trans
      (mul_le_mul_of_nonneg_left (abs_coord_sub_le hT x y) hK)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have e : (1 + T ^ 2) / (2 * T) * (K * (2 * T * |x - y|)) = K * (1 + T ^ 2) * |x - y| := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · have h1 := hhk _ (hgmaps (hhm hy))
    rw [h, hgR x hx] at h1
    simpa only [h, hgR x hx] using h1

/-- The half angle inequalities for a bi-Lipschitz involution of `[-1, 1]`. -/
private lemma le_cos_sin_half {Λ φ φ' : ℝ} (hΛ : 0 < Λ) (hφ' : φ' ∈ Icc 0 π)
    (h1 : 1 - Real.cos φ ≤ Λ * (1 + Real.cos φ'))
    (h2 : 1 + Real.cos φ ≤ Λ * (1 - Real.cos φ')) :
    Real.sin (φ / 2) ≤ √Λ * Real.cos (φ' / 2) ∧ Real.cos (φ / 2) ≤ √Λ * Real.sin (φ' / 2) := by
  have hp := Real.pi_pos
  have hc : ∀ a : ℝ, Real.cos a = 2 * Real.cos (a / 2) ^ 2 - 1 := fun a ↦ by
    rw [← Real.cos_two_mul]
    ring_nf
  have key : ∀ a b : ℝ, 0 ≤ b → a ^ 2 ≤ Λ * b ^ 2 → a ≤ √Λ * b := fun a b hb h ↦ by
    have h3 : (√Λ * b) ^ 2 = Λ * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hΛ.le]
    exact (le_abs_self a).trans (abs_le_of_sq_le_sq (h3 ▸ h) (by positivity))
  rw [hc φ, hc φ'] at h1 h2
  have s1 := Real.sin_sq_add_cos_sq (φ / 2)
  have s2 := Real.sin_sq_add_cos_sq (φ' / 2)
  have e1 : Real.cos (φ' / 2) ^ 2 = 1 - Real.sin (φ' / 2) ^ 2 := by linarith
  refine ⟨key _ _ ?_ ?_, key _ _ ?_ ?_⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩
  · have e : Real.sin (φ / 2) ^ 2 = 1 - Real.cos (φ / 2) ^ 2 := by linarith
    rw [e]
    linarith
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ'.1]) (by linarith [hφ'.2])
  · rw [e1] at h2
    linarith

/-- `arccos ∘ t ∘ cos` is Lipschitz if `t` is a bi-Lipschitz involution of `[-1, 1]`. -/
private lemma abs_sub_le_of_cos {t : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (htm : MapsTo t (Icc (-1) 1) (Icc (-1) 1)) (htt : ∀ x ∈ Icc (-1 : ℝ) 1, t (t x) = x)
    (ht1 : t 1 = -1) (hlip : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |t x - t y| ≤ Λ * |x - y|) {φ ψ φ' ψ' : ℝ} (hφ : φ ∈ Icc 0 π) (hψ : ψ ∈ Icc 0 π)
    (hφ' : φ' ∈ Icc 0 π) (hψ' : ψ' ∈ Icc 0 π) (eφ : Real.cos φ' = t (Real.cos φ))
    (eψ : Real.cos ψ' = t (Real.cos ψ)) : |φ' - ψ'| ≤ π / 2 * Λ ^ 2 * |φ - ψ| := by
  have hp := Real.pi_pos
  have h1m : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have htm1 : t (-1) = 1 := by rw [← ht1, htt 1 h1m]
  have hcos : ∀ a : ℝ, Real.cos a ∈ Icc (-1 : ℝ) 1 := fun a ↦
    ⟨Real.neg_one_le_cos a, Real.cos_le_one a⟩
  have half : ∀ a a', a' ∈ Icc 0 π → Real.cos a' = t (Real.cos a) →
      Real.sin (a / 2) ≤ √Λ * Real.cos (a' / 2) ∧ Real.cos (a / 2) ≤ √Λ * Real.sin (a' / 2) := by
    intro a a' ha' e
    have hx := hcos a
    have hy := htm hx
    refine le_cos_sin_half hΛ ha' ?_ ?_ <;> rw [e]
    · have h := hlip _ hy _ hm1
      rw [htt _ hx, htm1, abs_sub_comm, abs_of_nonneg (by linarith [hx.2]),
        abs_of_nonneg (by linarith [hy.1])] at h
      linarith
    · have h := hlip _ hy _ h1m
      rw [htt _ hx, ht1, abs_sub_comm (t _), abs_of_nonneg (by linarith [hx.1]),
        abs_of_nonneg (by linarith [hy.2])] at h
      linarith
  obtain ⟨a1, a2⟩ := half φ φ' hφ' eφ
  obtain ⟨b1, b2⟩ := half ψ ψ' hψ' eψ
  have hs0 : ∀ a ∈ Icc 0 π, 0 ≤ Real.sin (a / 2) ∧ 0 ≤ Real.cos (a / 2) := fun a ha ↦
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2]),
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
  have hsum : Real.sin ((φ + ψ) / 2) ≤ Λ * Real.sin ((φ' + ψ') / 2) := by
    have h1 := mul_le_mul a1 b2 (hs0 ψ hψ).2 (mul_nonneg (Real.sqrt_nonneg _) (hs0 φ' hφ').2)
    have h2 := mul_le_mul a2 b1 (hs0 ψ hψ).1 (mul_nonneg (Real.sqrt_nonneg _) (hs0 φ' hφ').1)
    have hsq := Real.mul_self_sqrt hΛ.le
    rw [add_div, add_div, Real.sin_add, Real.sin_add]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    linear_combination (Real.cos (φ' / 2) * Real.sin (ψ' / 2) +
      Real.sin (φ' / 2) * Real.cos (ψ' / 2)) * hsq
  rcases (show 0 ≤ Real.sin ((φ + ψ) / 2) from Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hφ.1, hψ.1]) (by linarith [hφ.2, hψ.2])).eq_or_lt with h0 | h0
  · have h1 : φ = ψ := by
      rcases le_or_gt ((φ + ψ) / 2) 0 with h | h
      · linarith [hφ.1, hψ.1]
      rcases lt_or_ge ((φ + ψ) / 2) π with h' | h'
      · exact absurd h0.symm (Real.sin_pos_of_pos_of_lt_pi h h').ne'
      · linarith [hφ.2, hψ.2]
    have h2 : φ' = ψ' := Real.injOn_cos hφ' hψ' (by rw [eφ, eψ, h1])
    simp [h1, h2]
  -- compare `cos φ' - cos ψ'` with `cos φ - cos ψ`
  have habs : ∀ a b, a ∈ Icc 0 π → b ∈ Icc 0 π →
      |Real.cos a - Real.cos b| = 2 * Real.sin ((a + b) / 2) * Real.sin (|a - b| / 2) := by
    intro a b ha hb
    have h1 : 0 ≤ Real.sin ((a + b) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [ha.1, hb.1]) (by linarith [ha.2, hb.2])
    have h2 : |Real.sin ((a - b) / 2)| = Real.sin (|a - b| / 2) := by
      have h3 : |a - b| ≤ π := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_div, abs_two]; linarith),
        abs_div, abs_two]
    rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg h1, h2]
  have hD : ∀ a b, a ∈ Icc 0 π → b ∈ Icc 0 π → |a - b| / 2 ∈ Icc 0 (π / 2) := fun a b ha hb ↦ by
    have h3 : |a - b| ≤ π := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    exact ⟨by positivity, by linarith⟩
  have hD' := hD φ' ψ' hφ' hψ'
  have hsin' : 0 ≤ Real.sin (|φ' - ψ'| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hD'.1 (by linarith [hD'.2])
  have h3 := hlip _ (hcos φ) _ (hcos ψ)
  rw [← eφ, ← eψ, habs _ _ hφ' hψ', habs _ _ hφ hψ] at h3
  have h4 : Real.sin (|φ' - ψ'| / 2) ≤ Λ ^ 2 * Real.sin (|φ - ψ| / 2) := by
    refine le_of_mul_le_mul_left ?_ h0
    have h5 := mul_le_mul_of_nonneg_right hsum hsin'
    have h6 := mul_le_mul_of_nonneg_left h3 hΛ.le
    nlinarith
  have h7 := Real.mul_le_sin hD'.1 hD'.2
  have h8 := Real.sin_le (hD φ ψ hφ hψ).1
  have h9 := h7.trans (h4.trans (mul_le_mul_of_nonneg_left h8 (sq_nonneg Λ)))
  have e : 2 / π * (|φ' - ψ'| / 2) = |φ' - ψ'| / π := by ring
  rw [e, div_le_iff₀ hp] at h9
  refine h9.trans (le_of_eq ?_)
  ring

/-- A function with `σ (x + 2π) = σ x - 2π` that is `σ₀` on `[0, π]` and `2π - σ₀ (-x)` on
`[-π, 0]`, with `σ₀` an involution of `[0, π]`, is an involution with `σ (-φ) = 2π - σ φ`. -/
private lemma involutive_and_odd {σ σ₀ : ℝ → ℝ} (hm : MapsTo σ₀ (Icc 0 π) (Icc 0 π))
    (hinv : ∀ x ∈ Icc 0 π, σ₀ (σ₀ x) = x) (hper : ∀ x, σ (x + 2 * π) = σ x - 2 * π)
    (hσR : ∀ x ∈ Icc 0 π, σ x = σ₀ x) (hσL : ∀ y ∈ Icc 0 π, σ (-y) = 2 * π - σ₀ y) :
    (∀ x, σ (σ x) = x) ∧ ∀ φ, σ (-φ) = 2 * π - σ φ := by
  have hneg : ∀ x ∈ Icc (-π) 0, -x ∈ Icc 0 π := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hσL' : ∀ x ∈ Icc (-π) 0, σ x = 2 * π - σ₀ (-x) := fun x hx ↦ by
    rw [← hσL _ (hneg x hx), neg_neg]
  have hshift : ∀ (n : ℤ) (x : ℝ), σ (x + n * (2 * π)) = σ x - n * (2 * π) := fun n x ↦ by
    have h1 : Function.Periodic (fun x ↦ σ x + x) (2 * π) := fun x ↦ by
      simp only [hper]
      ring
    have h2 := h1.int_mul n x
    linarith
  have hred : ∀ x, ∃ (n : ℤ) (y : ℝ), y ∈ Icc (-π) π ∧ x = y + n * (2 * π) := fun x ↦ by
    have h1 := toIocMod_mem_Ioc Real.two_pi_pos (-π) x
    rw [show -π + 2 * π = π by ring] at h1
    refine ⟨toIocDiv Real.two_pi_pos (-π) x, _, Ioc_subset_Icc_self h1, ?_⟩
    rw [← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]
  refine ⟨fun x ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨n, y, hy, rfl⟩ := hred x
    have h1 : σ (σ y) = y := by
      rcases le_total 0 y with h | h
      · have hy' : y ∈ Icc 0 π := ⟨h, hy.2⟩
        rw [hσR y hy', hσR _ (hm hy'), hinv y hy']
      · have hy' := hneg y ⟨hy.1, h⟩
        have e : σ y = -σ₀ (-y) + ((1 : ℤ) : ℝ) * (2 * π) := by
          rw [hσL' y ⟨hy.1, h⟩, Int.cast_one]
          ring
        rw [e, hshift, hσL _ (hm hy'), hinv _ hy', Int.cast_one]
        ring
    have e : σ y - n * (2 * π) = σ y + ((-n : ℤ) : ℝ) * (2 * π) := by
      push_cast
      ring
    rw [hshift, e, hshift, h1]
    push_cast
    ring
  · obtain ⟨n, y, hy, rfl⟩ := hred φ
    have h1 : σ (-y) = 2 * π - σ y := by
      rcases le_total 0 y with h | h
      · rw [hσL y ⟨h, hy.2⟩, hσR y ⟨h, hy.2⟩]
      · rw [hσR _ (hneg y ⟨hy.1, h⟩), hσL' y ⟨hy.1, h⟩]
        ring
    have e : -(y + n * (2 * π)) = -y + ((-n : ℤ) : ℝ) * (2 * π) := by
      push_cast
      ring
    rw [e, hshift, hshift, h1]
    push_cast
    ring

/-- The extension of a decreasing Lipschitz involution of `[0, π]` with `σ₀ 0 = π` by the symmetry
`σ (-φ) = 2π - σ φ` and the period is a fold. -/
private lemma exists_isFold_of_half {σ₀ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : MapsTo σ₀ (Icc 0 π) (Icc 0 π)) (hinv : ∀ x ∈ Icc 0 π, σ₀ (σ₀ x) = x)
    (hanti : AntitoneOn σ₀ (Icc 0 π)) (h0 : σ₀ 0 = π)
    (hmono : MonotoneOn (fun x ↦ σ₀ x + C * x) (Icc 0 π)) :
    ∃ (σ : ℝ → ℝ) (L : ℝ≥0), IsFold σ L ∧ (∀ x ∈ Icc 0 π, σ x = σ₀ x) ∧
      ∀ φ, σ (-φ) = 2 * π - σ φ := by
  have hpi := Real.pi_pos
  have h0m : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, hpi.le⟩
  have hπm : π ∈ Icc 0 π := ⟨hpi.le, le_rfl⟩
  have hπ : σ₀ π = 0 := by rw [← h0, hinv 0 h0m]
  set g : ℝ → ℝ := fun x ↦ if 0 ≤ x then σ₀ x else 2 * π - σ₀ (-x) with hg
  have hR : ∀ x ∈ Icc 0 π, g x = σ₀ x := fun x hx ↦ by simp only [hg, hx.1, ite_true]
  have hLf : ∀ y ∈ Icc 0 π, g (-y) = 2 * π - σ₀ y := fun y hy ↦ by
    rcases hy.1.eq_or_lt with rfl | h
    · rw [neg_zero, hR 0 h0m, h0]
      ring
    · have : ¬0 ≤ -y := by linarith
      simp only [hg, this, ite_false, neg_neg]
  have hend : -π + 2 * π = π := by ring
  have hU : Icc (-π) 0 ∪ Icc 0 π = Icc (-π) (-π + 2 * π) := by
    rw [hend, Icc_union_Icc_eq_Icc (by linarith) hpi.le]
  have hG : IsGreatest (Icc (-π) 0) (0 : ℝ) := isGreatest_Icc (by linarith)
  have hLe : IsLeast (Icc 0 π) (0 : ℝ) := isLeast_Icc hpi.le
  have hneg : ∀ x ∈ Icc (-π) 0, -x ∈ Icc 0 π := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hgL : ∀ x ∈ Icc (-π) 0, g x = 2 * π - σ₀ (-x) := fun x hx ↦ by
    rw [← hLf _ (hneg x hx), neg_neg]
  have hganti : AntitoneOn g (Icc (-π) (-π + 2 * π)) := by
    refine hU ▸ AntitoneOn.union_right ?_ ?_ hG hLe
    · intro x hx y hy h
      have := hanti (hneg y hy) (hneg x hx) (neg_le_neg h)
      rw [hgL x hx, hgL y hy]
      linarith
    · intro x hx y hy h
      rw [hR x hx, hR y hy]
      exact hanti hx hy h
  have hgmono : MonotoneOn (fun x ↦ g x + C * x) (Icc (-π) (-π + 2 * π)) := by
    refine hU ▸ MonotoneOn.union_right ?_ ?_ hG hLe
    · intro x hx y hy h
      have := hmono (hneg y hy) (hneg x hx) (neg_le_neg h)
      simp only [mul_neg] at this
      simp only [hgL x hx, hgL y hy]
      linarith
    · intro x hx y hy h
      simpa only [hR x hx, hR y hy] using hmono hx hy h
  obtain ⟨σ, hlip, hanti', hper, hIcc⟩ := exists_antitone_lipschitz_extension (g := g)
    (a := -π) hC (by rw [hend, hR π hπm, hπ, hLf π hπm, hπ]; ring) hganti hgmono
  rw [hend] at hIcc
  have hσR : ∀ x ∈ Icc 0 π, σ x = σ₀ x := fun x hx ↦ by
    rw [hIcc ⟨by linarith [hx.1], hx.2⟩, hR x hx]
  have hσL : ∀ y ∈ Icc 0 π, σ (-y) = 2 * π - σ₀ y := fun y hy ↦ by
    rw [hIcc ⟨by linarith [hy.2], by linarith [hy.1]⟩, hLf y hy]
  obtain ⟨hinv', hodd⟩ := involutive_and_odd hm hinv hper hσR hσL
  exact ⟨σ, C.toNNReal, ⟨hlip, hanti', hper, hinv'⟩, hσR, hodd⟩

/-- The identification of the arcs, transported to the half circle and extended by symmetry, is a
fold `σ`: it preserves the closed half circles, `σ (-φ) = 2π - σ φ`, and in the coordinate
`halfDiscArg` it is the identification `α + x ~ α - s x`. -/
theorem exists_isFold_halfCircle (hs : IsArcIdentification ℓ m s) (hL : IsBiLipschitzOn s (Icc 0 ℓ))
    (hℓm : ℓ + m < 2 * π) (α : ℝ) :
    ∃ (σ : ℝ → ℝ) (L : ℝ≥0), IsFold σ L ∧ MapsTo σ (Icc 0 π) (Icc 0 π) ∧ σ 0 = π ∧
      (∀ φ, σ (-φ) = 2 * π - σ φ) ∧
      ∀ φ ∈ Icc 0 π, ∀ x ∈ Icc 0 ℓ,
        halfDiscArg (α + (ℓ - m) / 2) (Real.tan ((ℓ + m) / 4)) φ = α + x →
          halfDiscArg (α + (ℓ - m) / 2) (Real.tan ((ℓ + m) / 4)) (σ φ) = α - s x := by
  obtain ⟨t, Λ, hΛ, htm, htt, hta, ht1, hlip, hrel⟩ := exists_involution hs hL hℓm α
  have hcos : ∀ a : ℝ, Real.cos a ∈ Icc (-1 : ℝ) 1 := fun a ↦
    ⟨Real.neg_one_le_cos a, Real.cos_le_one a⟩
  set σ₀ : ℝ → ℝ := fun φ ↦ Real.arccos (t (Real.cos φ)) with hσ₀
  have hm₀ : MapsTo σ₀ (Icc 0 π) (Icc 0 π) := fun φ _ ↦
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hc : ∀ φ, Real.cos (σ₀ φ) = t (Real.cos φ) := fun φ ↦
    Real.cos_arccos (htm (hcos φ)).1 (htm (hcos φ)).2
  have hinv : ∀ φ ∈ Icc 0 π, σ₀ (σ₀ φ) = φ := fun φ hφ ↦ by
    change Real.arccos (t (Real.cos (σ₀ φ))) = φ
    rw [hc, htt _ (hcos φ), Real.arccos_cos hφ.1 hφ.2]
  have hanti : AntitoneOn σ₀ (Icc 0 π) := fun a ha b hb hab ↦ by
    have h1 := Real.strictAntiOn_cos.antitoneOn ha hb hab
    exact Real.antitone_arccos (hta (hcos b) (hcos a) h1)
  have h0 : σ₀ 0 = π := by simp only [hσ₀, Real.cos_zero, ht1, Real.arccos_neg_one]
  have hmono : MonotoneOn (fun x ↦ σ₀ x + π / 2 * Λ ^ 2 * x) (Icc 0 π) := fun a ha b hb hab ↦ by
    have h1 := abs_sub_le_of_cos hΛ htm htt ht1 hlip ha hb (hm₀ ha) (hm₀ hb) (hc a) (hc b)
    rw [abs_of_nonneg (sub_nonneg.2 (hanti ha hb hab)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hab)] at h1
    simp only
    linarith
  obtain ⟨σ, L, hfold, heq, hodd⟩ :=
    exists_isFold_of_half (by positivity) hm₀ hinv hanti h0 hmono
  refine ⟨σ, L, hfold, fun φ hφ ↦ heq φ hφ ▸ hm₀ hφ, ?_, hodd, fun φ hφ x hx h ↦ ?_⟩
  · rw [heq 0 ⟨le_rfl, Real.pi_pos.le⟩, h0]
  · rw [halfDiscArg] at h ⊢
    rw [heq φ hφ, hc]
    exact hrel _ (hcos φ) x hx h

end PolyaTchebotarev
