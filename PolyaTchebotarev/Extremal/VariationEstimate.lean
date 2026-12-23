/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.VariationMoved

/-!
# The estimate of the first order

The point `ζ_ε z = Ψ (F z + ε ρ (F z))` satisfies `ζ_ε z = z (1 + ε Φ z) + O(‖ε‖²)`, with
`Φ = ρ (F z) / (z F' z)`, and therefore `s₁ (ζ_ε z) - s₂ z = O(‖ε‖²)`: steps 3 and 4 of
`blueprint/M10_Variation.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The real part of the logarithm to the first order. -/
theorem abs_log_norm_one_add_sub_re_le {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    |Real.log ‖1 + x‖ - x.re| ≤ ‖x‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := x) (by linarith)
  have h2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h3 : ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 ≤ ‖x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖x‖)
    linarith
  have h4 := (abs_re_le_norm (Complex.log (1 + x) - x)).trans (h.trans h3)
  rwa [sub_re, log_re] at h4

/-- A function holomorphic in a disc is Lipschitz in the smaller closed discs. -/
theorem exists_lipschitz_closedBall {f : ℂ → ℂ} {R s : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (hs : s < R) : ∃ L ≥ 0, ∀ x ∈ closedBall (0 : ℂ) s, ∀ y ∈ closedBall (0 : ℂ) s,
      ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have han : AnalyticOnNhd ℂ f (ball 0 R) := hf.analyticOnNhd isOpen_ball
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn
    (han.deriv.continuousOn.mono (closedBall_subset_ball hs))
  refine ⟨max L 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  exact (convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_deriv_le
    (fun v hv ↦ (han v (closedBall_subset_ball hs hv)).differentiableAt)
    (fun v hv ↦ (hL v hv).trans (le_max_left _ _)) hx hy

/-- The estimate of the first order at one point: if `ζ = z (1 + x)` with `x = ε Φ + O(‖ε‖²)` and
`Φ = P z + Q z`, then `-log ‖ζ‖ + Re (ε P ζ) + Re (ε̄ Qs ζ)` differs from
`-log ‖z‖ - Re (ε Q z) + Re (ε̄ Qs z)` by `O(‖ε‖²)`. -/
private lemma abs_first_order_le {P Q Qs : ℂ → ℂ} {z ζ x ε Φ : ℂ} {X K L LP LQ : ℝ}
    (hz : z ≠ 0) (hζ : ζ = z * (1 + x)) (hx : ‖x‖ ≤ ‖ε‖ * X) (hx2 : ‖x‖ ≤ 1 / 2)
    (he : ‖x - ε * Φ‖ ≤ K * ‖ε‖ ^ 2) (hΦ : Φ = P z + Q z) (hζz : ‖ζ - z‖ ≤ L * ‖ε‖)
    (hLP : 0 ≤ LP) (hP : ‖P ζ - P z‖ ≤ LP * ‖ζ - z‖)
    (hLQ : 0 ≤ LQ) (hQs : ‖Qs ζ - Qs z‖ ≤ LQ * ‖ζ - z‖) :
    |(-Real.log ‖ζ‖ + (ε * P ζ).re + (conj ε * Qs ζ).re)
        - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)|
      ≤ (X ^ 2 + K + (LP + LQ) * L) * ‖ε‖ ^ 2 := by
  have h1x : (1 : ℂ) + x ≠ 0 := by
    intro h0
    have : x = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hx2
    norm_num at hx2
  have hlog : Real.log ‖ζ‖ = Real.log ‖z‖ + Real.log ‖1 + x‖ := by
    rw [hζ, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 h1x)]
  have hlip : ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → ‖f ζ - f z‖ ≤ M * ‖ζ - z‖ →
      ∀ η : ℂ, ‖η‖ = ‖ε‖ → |(η * (f ζ - f z)).re| ≤ M * L * ‖ε‖ ^ 2 := by
    intro f M hM hf η hη
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, hη, show M * L * ‖ε‖ ^ 2 = ‖ε‖ * (M * (L * ‖ε‖)) by ring]
    exact mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hζz hM))
      (norm_nonneg _)
  have hA := hlip P LP hLP hP ε rfl
  have hB := hlip Qs LQ hLQ hQs (conj ε) (RCLike.norm_conj ε)
  have hL : |Real.log ‖1 + x‖ - x.re| ≤ X ^ 2 * ‖ε‖ ^ 2 := by
    refine (abs_log_norm_one_add_sub_re_le hx2).trans ?_
    rw [← mul_pow, mul_comm X]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hE : |(x - ε * Φ).re| ≤ K * ‖ε‖ ^ 2 := (abs_re_le_norm _).trans he
  have hxre : x.re = (ε * P z).re + (ε * Q z).re + (x - ε * Φ).re := by
    rw [hΦ, mul_add, sub_re, add_re]
    ring
  have hdiff : (-Real.log ‖ζ‖ + (ε * P ζ).re + (conj ε * Qs ζ).re)
        - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)
      = -(Real.log ‖1 + x‖ - x.re) - (x - ε * Φ).re + (ε * (P ζ - P z)).re
        + (conj ε * (Qs ζ - Qs z)).re := by
    simp only [hlog, mul_sub, sub_re] at hxre ⊢
    linear_combination -hxre
  rw [hdiff]
  rw [abs_le] at hA hB hL hE ⊢
  constructor <;> nlinarith only [hA.1, hA.2, hB.1, hB.2, hL.1, hL.2, hE.1, hE.2]

/-- The error of the first order in the point `ζ = Ψ (F z + ε ρ (F z))`, from Taylor's formula
for `Ψ` at `F z`. -/
private lemma norm_div_sub_mul_le {d z ζ ε w : ℂ} {C M t : ℝ} (hd : d ≠ 0) (ht : 0 < t)
    (hz : t ≤ ‖z‖) (hC : 0 ≤ C) (hw : ‖w‖ ≤ M)
    (h : ‖ζ - z - d⁻¹ * (ε * w)‖ ≤ C * ‖ε * w‖ ^ 2) :
    ‖(ζ - z) / z - ε * (w / (z * d))‖ ≤ C * M ^ 2 / t * ‖ε‖ ^ 2 := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (ht.trans_le hz)
  have e : (ζ - z) / z - ε * (w / (z * d)) = (ζ - z - d⁻¹ * (ε * w)) / z := by
    field_simp
  have h1 : ‖ε * w‖ ≤ ‖ε‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have h2 := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hC)
  rw [e, norm_div, show C * M ^ 2 / t * ‖ε‖ ^ 2 = C * (‖ε‖ * M) ^ 2 / t by ring]
  exact div_le_div₀ (mul_nonneg hC (sq_nonneg _)) h2 ht hz

/-- Taylor's formula of order two for the inverse of `F` at the values `F z`, uniformly in the
annulus `t₁ ≤ ‖z‖ ≤ t₂`. -/
private lemma exists_taylor_extInv {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : t₂ < 1) :
    ∃ δ₁ > 0, ∃ C₁ ≥ 0, ∀ z, t₁ ≤ ‖z‖ → ‖z‖ ≤ t₂ → ∀ h : ℂ, ‖h‖ ≤ δ₁ →
      F z + h ∈ (omitted F)ᶜ ∧ ‖extInv F (F z + h) - z‖ ≤ C₁ * ‖h‖ ∧
        ‖extInv F (F z + h) - z - (deriv F z)⁻¹ * h‖ ≤ C₁ * ‖h‖ ^ 2 := by
  set B : Set ℂ := {z | t₁ ≤ ‖z‖ ∧ ‖z‖ ≤ t₂}
  have hBc : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) t₂).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun w hw ↦ mem_closedBall_zero_iff.2 hw.2
  have hBD : B ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 (hz.2.trans_lt ht₂), norm_pos_iff.1 (ht₁.trans_le hz.1)⟩
  have hAc : IsCompact (F '' B) :=
    hBc.image_of_continuousOn (hF.differentiableOn.continuousOn.mono hBD)
  have hAΩ : F '' B ⊆ (omitted F)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact apply_mem_compl_omitted (hBD hz)
  obtain ⟨δ₁, hδ₁, C₁, hC₁, htay⟩ := exists_taylor_bound (isOpen_compl_omitted hF)
    (differentiableOn_extInv hF) hAc hAΩ
  refine ⟨δ₁, hδ₁, C₁, hC₁, fun z hz1 hz2 h hh ↦ ?_⟩
  have hzB : z ∈ B := ⟨hz1, hz2⟩
  obtain ⟨h1, h2, h3⟩ := htay _ (mem_image_of_mem F hzB) h hh
  rw [extInv_apply hF (hBD hzB)] at h2
  rw [extInv_apply hF (hBD hzB),
    (hasDerivAt_extInv hF (apply_mem_compl_omitted (hBD hzB))).deriv,
    extInv_apply hF (hBD hzB)] at h3
  exact ⟨h1, h2, h3⟩

/-- **The estimate of the first order**, uniformly in the annulus `t₁ ≤ ‖z‖ ≤ t₂`. -/
theorem exists_variation_estimate {F P Q Qs ρ : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    {r' t₁ t₂ t₃ r M : ℝ} (hr' : r' < t₁) (ht₁ : 0 < t₁) (ht₂ : t₂ < t₃) (ht₃ : t₃ < r)
    (hr : r < 1) (hr'0 : 0 < r') (hr'lt : r' < 1)
    (hρc : ContinuousOn (fun z ↦ ρ (F z) / (z * deriv F z)) {z | t₁ ≤ ‖z‖ ∧ ‖z‖ ≤ t₂})
    (hρM : ∀ z, t₁ ≤ ‖z‖ → ‖z‖ ≤ t₂ → ‖ρ (F z)‖ ≤ M) (hM : 0 ≤ M)
    (hP : DifferentiableOn ℂ P (ball 0 r)) (hQs : DifferentiableOn ℂ Qs (ball 0 r'⁻¹))
    (hsplit : ∀ z, r' < ‖z‖ → ‖z‖ < r → ρ (F z) / (z * deriv F z) = P z + Q z) :
    ∃ δ₁ > 0, ∃ C₁ ≥ 0, ∃ C ≥ 0,
      (∀ z, t₁ ≤ ‖z‖ → ‖z‖ ≤ t₂ → ∀ h : ℂ, ‖h‖ ≤ δ₁ →
        F z + h ∈ (omitted F)ᶜ ∧ ‖extInv F (F z + h) - z‖ ≤ C₁ * ‖h‖) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z, t₁ ≤ ‖z‖ → ‖z‖ ≤ t₂ →
        ‖extInv F (moveMap ρ ε (F z)) - z‖ ≤ t₃ - t₂ →
        |(-Real.log ‖extInv F (moveMap ρ ε (F z))‖
              + (ε * P (extInv F (moveMap ρ ε (F z)))).re
              + (conj ε * Qs (extInv F (moveMap ρ ε (F z)))).re)
            - (-Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re)| ≤ C * ‖ε‖ ^ 2 := by
  set B : Set ℂ := {z | t₁ ≤ ‖z‖ ∧ ‖z‖ ≤ t₂}
  have hBc : IsCompact B :=
    (isCompact_closedBall (0 : ℂ) t₂).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun w hw ↦ mem_closedBall_zero_iff.2 hw.2
  have ht21 : t₂ < 1 := ht₂.trans (ht₃.trans hr)
  have hBD : B ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 (hz.2.trans_lt ht21), norm_pos_iff.1 (ht₁.trans_le hz.1)⟩
  obtain ⟨δ₁, hδ₁, C₁, hC₁, htay⟩ := exists_taylor_extInv hF ht₁ ht21
  obtain ⟨MΦ, hMΦ⟩ := hBc.exists_bound_of_continuousOn hρc
  have hr'1 : t₃ < r'⁻¹ := by
    have : 1 < r'⁻¹ := (one_lt_inv₀ hr'0).2 hr'lt
    linarith
  obtain ⟨LP, hLP, hLPb⟩ := exists_lipschitz_closedBall hP ht₃
  obtain ⟨LQ, hLQ, hLQb⟩ := exists_lipschitz_closedBall hQs hr'1
  set X : ℝ := max MΦ 0 + C₁ * M ^ 2 / t₁ with hX
  set C : ℝ := X ^ 2 + C₁ * M ^ 2 / t₁ + (LP + LQ) * (C₁ * M)
  refine ⟨δ₁, hδ₁, C₁, hC₁, C, by positivity, fun z hz1 hz2 h hh ↦
    ⟨(htay z hz1 hz2 h hh).1, (htay z hz1 hz2 h hh).2.1⟩, ?_⟩
  filter_upwards [eventually_norm_mul_lt M hδ₁, eventually_norm_mul_lt 1 one_pos,
    eventually_norm_mul_lt X (show (0 : ℝ) < 1 / 2 by norm_num)]
    with ε hε1 hε2 hε3 z hz1 hz2 hζz
  rw [mul_one] at hε2
  have hzB : z ∈ B := ⟨hz1, hz2⟩
  have hzD := hBD hzB
  have hz0 : z ≠ 0 := hzD.2
  set h : ℂ := ε * ρ (F z) with hh
  have hhn : ‖h‖ ≤ ‖ε‖ * M := by
    rw [hh, norm_mul]
    exact mul_le_mul_of_nonneg_left (hρM z hz1 hz2) (norm_nonneg _)
  obtain ⟨-, h2, h3⟩ := htay z hz1 hz2 h (hhn.trans hε1.le)
  have hmove : moveMap ρ ε (F z) = F z + h := rfl
  rw [hmove] at hζz ⊢
  set ζ := extInv F (F z + h)
  set Φ : ℂ := ρ (F z) / (z * deriv F z)
  set x : ℂ := (ζ - z) / z with hx
  have hζx : ζ = z * (1 + x) := by
    rw [hx]
    field_simp
    ring
  have hez : ‖x - ε * Φ‖ ≤ C₁ * M ^ 2 / t₁ * ‖ε‖ ^ 2 :=
    norm_div_sub_mul_le (hF.deriv_ne_zero hzD) ht₁ hz1 hC₁ (hρM z hz1 hz2) h3
  have hxn : ‖x‖ ≤ ‖ε‖ * X := by
    refine (norm_le_norm_add_norm_sub' x (ε * Φ)).trans ?_
    have h4 : ‖ε * Φ‖ ≤ ‖ε‖ * max MΦ 0 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hMΦ z hzB).trans (le_max_left _ _)) (norm_nonneg _)
    have h5 : C₁ * M ^ 2 / t₁ * ‖ε‖ ^ 2 ≤ C₁ * M ^ 2 / t₁ * ‖ε‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sq]
      exact mul_le_of_le_one_left (norm_nonneg _) hε2.le
    rw [hX, mul_add, mul_comm ‖ε‖ (C₁ * M ^ 2 / t₁)]
    exact add_le_add h4 (hez.trans h5)
  have hx2 : ‖x‖ ≤ 1 / 2 := hxn.trans hε3.le
  have hzt₃ : z ∈ closedBall (0 : ℂ) t₃ := mem_closedBall_zero_iff.2 (hz2.trans ht₂.le)
  have hζt₃ : ζ ∈ closedBall (0 : ℂ) t₃ := by
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' ζ z
    linarith
  have hζzn : ‖ζ - z‖ ≤ C₁ * M * ‖ε‖ := by
    refine h2.trans ?_
    rw [mul_assoc, mul_comm M]
    exact mul_le_mul_of_nonneg_left hhn hC₁
  exact abs_first_order_le hz0 hζx hxn hx2 hez
    (hsplit z (hr'.trans_le hz1) (hz2.trans_lt (ht₂.trans ht₃))) hζzn
    hLP (hLPb z hzt₃ ζ hζt₃) hLQ (hLQb z hzt₃ ζ hζt₃)

end PolyaTchebotarev
