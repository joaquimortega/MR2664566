/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# The comparison of two harmonic functions

The maximum principle comparison of two harmonic functions, one in a disc and one in an annulus
that reaches the unit circle (`variation_comparison`). It gives the inequality for the first
variation of the capacity: step 5 of `blueprint/M10_Variation.md`, stated for abstract functions.
-/

open Complex Metric Set Filter MeasureTheory InnerProductSpace
open scoped Real Topology ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- **The maximum principle up to the unit circle.** Let `u` be harmonic in `r₀ ≤ ‖z‖ < 1`, with
`u ≤ s` there, where `s` is continuous near the unit circle and equal to `b` on it. If `u ≤ M` on
the circle of radius `r₀` and `b ≤ M`, then `u ≤ M` in the annulus. -/
private lemma le_of_harmonicAt_annulus {u s : ℂ → ℝ} {D : Set ℂ} {r₀ b M : ℝ} (hD : IsOpen D)
    (hDs : sphere (0 : ℂ) 1 ⊆ D) (hs : ContinuousOn s D) (hsb : ∀ z, ‖z‖ = 1 → s z = b)
    (hu : ∀ z, r₀ ≤ ‖z‖ → ‖z‖ < 1 → HarmonicAt u z)
    (hus : ∀ z, r₀ ≤ ‖z‖ → ‖z‖ < 1 → u z ≤ s z)
    (hinner : ∀ z, ‖z‖ = r₀ → u z ≤ M) (hb : b ≤ M) {z : ℂ} (hz : r₀ ≤ ‖z‖) (hz1 : ‖z‖ < 1) :
    u z ≤ M := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hopen : IsOpen (D ∩ s ⁻¹' Iio (b + η)) := hs.isOpen_inter_preimage hD isOpen_Iio
  have hsub : sphere (0 : ℂ) 1 ⊆ D ∩ s ⁻¹' Iio (b + η) := by
    intro w hw
    refine ⟨hDs hw, ?_⟩
    rw [mem_preimage, hsb w (mem_sphere_zero_iff_norm.1 hw), mem_Iio]
    linarith
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hopen hsub
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt hz1 (max_lt (sub_lt_self 1 hδ) zero_lt_one))
  obtain ⟨hzt, ht'⟩ := max_lt_iff.1 ht
  obtain ⟨hδt, ht0⟩ := max_lt_iff.1 ht'
  set K : Set ℂ := {w | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ t}
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) t).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      fun w hw ↦ mem_closedBall_zero_iff.2 hw.2
  have hKharm : ∀ w ∈ K, HarmonicAt u w := fun w hw ↦ hu w hw.1 (hw.2.trans_lt ht1)
  have hzK : z ∈ K := ⟨hz, hzt.le⟩
  obtain ⟨x, hx, hxmax⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd (f := u)
    (K := K) hKc ⟨z, hzK⟩ (fun w hw ↦ (hKharm w hw).1.continuousAt.continuousWithinAt)
    fun w hw ↦ hKharm w (interior_subset hw)
  have hxK : x ∈ K := hKc.isClosed.frontier_subset hx
  have hxb : ‖x‖ = r₀ ∨ ‖x‖ = t := by
    by_contra h
    rw [not_or] at h
    refine hx.2 (mem_interior.2 ⟨{w | r₀ < ‖w‖ ∧ ‖w‖ < t}, fun w hw ↦ ⟨hw.1.le, hw.2.le⟩,
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const),
      lt_of_le_of_ne hxK.1 (Ne.symm h.1), lt_of_le_of_ne hxK.2 h.2⟩)
  refine (hxmax hzK).trans ?_
  rcases hxb with h | h
  · linarith [hinner x h]
  · have hx0 : x ≠ 0 := norm_pos_iff.1 (h ▸ ht0)
    have hxt : x ∈ thickening δ (sphere (0 : ℂ) 1) := by
      rw [mem_thickening_iff]
      refine ⟨(‖x‖ : ℂ)⁻¹ * x, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
      · have e : x - (‖x‖ : ℂ)⁻¹ * x = ((1 - t⁻¹ : ℝ) : ℂ) * x := by
          rw [h]
          push_cast
          ring
        have e2 : (1 - t⁻¹) * t = t - 1 := by
          rw [sub_mul, one_mul, inv_mul_cancel₀ ht0.ne']
        rw [dist_eq_norm, e, norm_mul, norm_real, Real.norm_eq_abs, h]
        rw [← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0, e2, abs_sub_comm,
          abs_of_pos (sub_pos.2 ht1)]
        linarith
    have h2 : s x < b + η := (hδsub hxt).2
    linarith [hus x hxK.1 (hxK.2.trans_lt ht1)]

/-- The function `-log ‖z‖ - Re (ε Q z) + Re (ε̄ Qs z) + k (log ‖z‖ - l)` is harmonic where `Q`
and `Qs` are holomorphic and `z ≠ 0`. -/
private lemma harmonicAt_of_eq_log_re {Q Qs : ℂ → ℂ} {s : ℂ → ℝ} {ε z : ℂ} {r' R k l : ℝ}
    (hQ : DifferentiableOn ℂ Q {z | r' < ‖z‖}) (hQs : DifferentiableOn ℂ Qs (ball 0 R))
    (hs : ∀ z, s z = -Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re + k * (Real.log ‖z‖ - l))
    (hz : r' < ‖z‖) (hz0 : z ≠ 0) (hzR : ‖z‖ < R) : HarmonicAt s z := by
  have hlog : HarmonicAt (fun w : ℂ ↦ Real.log ‖w‖) z :=
    (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz0
  have h2 : HarmonicAt (fun w ↦ (ε * Q w).re) z :=
    ((hQ.const_mul ε).analyticAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)).harmonicAt_re
  have h3 : HarmonicAt (fun w ↦ (conj ε * Qs w).re) z :=
    ((hQs.const_mul (conj ε)).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR))).harmonicAt_re
  have h4 := (hlog.sub (harmonicAt_const (x := z) l)).const_smul (c := k)
  have := ((hlog.neg.sub h2).add h3).add h4
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ ?_)).1 this
  simp [hs]

/-- The second harmonic function of the variation, `s₂ + log ‖χ‖`, is bounded in the annulus
`r₀ ≤ ‖z‖ < 1` by its value at a point of the inner circle or by the value of `s₂` on the unit
circle. -/
private lemma exists_norm_eq_forall_le_max {Q Qs χ : ℂ → ℂ} {s₂ : ℂ → ℝ} {ε : ℂ}
    {r' t₁ r₀ R₂ a l : ℝ} (hr₀ : 0 < r₀) (h01 : r₀ < 1) (hr' : r' < r₀) (ht₁ : t₁ < r₀)
    (hR₂ : 1 < R₂) (hQ : DifferentiableOn ℂ Q {z | r' < ‖z‖})
    (hQs : DifferentiableOn ℂ Qs (ball 0 R₂)) (hconj : ∀ z, ‖z‖ = 1 → Qs z = conj (Q z))
    (hχ : DifferentiableOn ℂ χ {z | t₁ < ‖z‖ ∧ ‖z‖ < 1})
    (hχ0 : ∀ z, t₁ < ‖z‖ → ‖z‖ < 1 → χ z ≠ 0) (hχ1 : ∀ z, t₁ < ‖z‖ → ‖z‖ < 1 → ‖χ z‖ < 1)
    (hs₂ : ∀ z, s₂ z = -Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re
      + a * ‖ε‖ ^ 2 * (Real.log ‖z‖ - l)) :
    ∃ w₀ : ℂ, ‖w₀‖ = r₀ ∧ ∀ z, r₀ ≤ ‖z‖ → ‖z‖ < 1 →
      s₂ z + Real.log ‖χ z‖
        ≤ max (s₂ w₀ + Real.log ‖χ w₀‖) (a * ‖ε‖ ^ 2 * (-l)) := by
  set u₂ : ℂ → ℝ := fun z ↦ s₂ z + Real.log ‖χ z‖
  -- the domain of `s₂`
  set D : Set ℂ := {z | r' < ‖z‖ ∧ 0 < ‖z‖ ∧ ‖z‖ < R₂}
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hharm₂ : ∀ z ∈ D, HarmonicAt s₂ z := fun z hz ↦
    harmonicAt_of_eq_log_re hQ hQs hs₂ hz.1 (norm_pos_iff.1 hz.2.1) hz.2.2
  have hharmu₂ : ∀ z, r₀ ≤ ‖z‖ → ‖z‖ < 1 → HarmonicAt u₂ z := by
    intro z hz hz1
    have htz : t₁ < ‖z‖ := ht₁.trans_le hz
    have hAo : IsOpen {z : ℂ | t₁ < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    refine (hharm₂ z ⟨hr'.trans_le hz, hr₀.trans_le hz, hz1.trans hR₂⟩).add ?_
    exact (hχ.analyticAt (hAo.mem_nhds ⟨htz, hz1⟩)).harmonicAt_log_norm (hχ0 z htz hz1)
  -- the maximum of `u₂` on the inner circle
  obtain ⟨w₀, hw₀, hw₀max⟩ := (isCompact_sphere (0 : ℂ) r₀).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hr₀.le) (f := u₂) fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm] at hz
      exact (hharmu₂ z hz.ge (hz ▸ h01)).1.continuousAt.continuousWithinAt
  -- on the unit circle `s₂` is constant
  have hs₂one : ∀ z, ‖z‖ = 1 → s₂ z = a * ‖ε‖ ^ 2 * (-l) := by
    intro z hz
    have : (conj ε * Qs z).re = (ε * Q z).re := by
      rw [hconj z hz, ← map_mul, conj_re]
    rw [hs₂, hz, this, Real.log_one]
    ring
  have hsphD : sphere (0 : ℂ) 1 ⊆ D := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨hw ▸ hr'.trans (h01), hw ▸ one_pos, hw ▸ hR₂⟩
  refine ⟨w₀, mem_sphere_zero_iff_norm.1 hw₀, fun z hz hz1 ↦ ?_⟩
  refine le_of_harmonicAt_annulus hDo hsphD
    (fun w hw ↦ (hharm₂ w hw).1.continuousAt.continuousWithinAt) hs₂one hharmu₂
    (fun w hw hw1 ↦ ?_) (fun w hw ↦ (hw₀max (mem_sphere_zero_iff_norm.2 hw)).trans
      (le_max_left _ _)) (le_max_right _ _) hz hz1
  have : Real.log ‖χ w‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) (hχ1 w (ht₁.trans_le hw) hw1).le
  change s₂ w + Real.log ‖χ w‖ ≤ s₂ w
  linarith

/-- **Comparison of the two harmonic functions.** `G` stands for `ψ z / z` and `χ` for the function
`Ψ_ε ∘ V_ε ∘ F` of the variation. -/
theorem variation_comparison {P Q Qs G χ : ℂ → ℂ} {ε : ℂ} {r' t₁ r₀ r₁ R₁ R₂ R₃ a l : ℝ}
    (hr₀ : 0 < r₀) (h01 : r₀ < r₁) (h1 : r₁ < 1) (hr' : r' < r₀) (ht₁ : t₁ < r₀)
    (hR₁ : r₁ < R₁) (hR₂ : 1 < R₂) (hR₃ : r₁ < R₃) (hε : ε ≠ 0)
    (hP : DifferentiableOn ℂ P (ball 0 R₁)) (hQ : DifferentiableOn ℂ Q {z | r' < ‖z‖})
    (hQs : DifferentiableOn ℂ Qs (ball 0 R₂)) (hQs0 : Qs 0 = 0)
    (hconj : ∀ z, ‖z‖ = 1 → Qs z = conj (Q z))
    (hG : DifferentiableOn ℂ G (ball 0 R₃)) (hG0 : ∀ z ∈ ball (0 : ℂ) R₃, G z ≠ 0)
    (hχ : DifferentiableOn ℂ χ {z | t₁ < ‖z‖ ∧ ‖z‖ < 1})
    (hχ0 : ∀ z, t₁ < ‖z‖ → ‖z‖ < 1 → χ z ≠ 0)
    (hχ1 : ∀ z, t₁ < ‖z‖ → ‖z‖ < 1 → ‖χ z‖ < 1)
    {s₁ s₂ : ℂ → ℝ}
    (hs₁ : ∀ z, s₁ z = -Real.log ‖z‖ + (ε * P z).re + (conj ε * Qs z).re)
    (hs₂ : ∀ z, s₂ z = -Real.log ‖z‖ - (ε * Q z).re + (conj ε * Qs z).re
      + a * ‖ε‖ ^ 2 * (Real.log ‖z‖ - l))
    (hnear : ∀ z, ‖z‖ = r₀ → ∃ ζ : ℂ, ζ ≠ 0 ∧ ‖ζ‖ < r₁ ∧ s₂ z ≤ s₁ ζ - ‖ε‖ ^ 2 ∧
      Real.log ‖ζ * G ζ‖ = Real.log ‖χ z‖)
    (hfar : ∀ z, ‖z‖ = r₁ → ∃ z' : ℂ, r₀ ≤ ‖z'‖ ∧ ‖z'‖ < 1 ∧ s₁ z + ‖ε‖ ^ 2 ≤ s₂ z' ∧
      Real.log ‖z * G z‖ = Real.log ‖χ z'‖) :
    Real.log ‖G 0‖ + (ε * P 0).re ≤ a * ‖ε‖ ^ 2 * (-l) := by
  have hr₁ : 0 < r₁ := hr₀.trans h01
  have he : 0 < ‖ε‖ ^ 2 := by
    have := norm_pos_iff.2 hε
    positivity
  set u₁ : ℂ → ℝ := fun z ↦ Real.log ‖G z‖ + (ε * P z).re + (conj ε * Qs z).re with hu₁
  set u₂ : ℂ → ℝ := fun z ↦ s₂ z + Real.log ‖χ z‖
  have hu₁s : ∀ z, z ≠ 0 → ‖z‖ < R₃ → u₁ z = s₁ z + Real.log ‖z * G z‖ := by
    intro z hz hzR
    have hGz := hG0 z (mem_ball_zero_iff.2 hzR)
    rw [hs₁, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hGz)]
    simp only [hu₁]
    ring
  -- harmonicity of `u₁`
  have hharm₁ : ∀ z ∈ closedBall (0 : ℂ) r₁, HarmonicAt u₁ z := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := mem_ball_zero_iff.2 (hz.trans_lt hR₁)
    have hz₂ : z ∈ ball (0 : ℂ) R₂ := mem_ball_zero_iff.2 (by linarith)
    have hz₃ : z ∈ ball (0 : ℂ) R₃ := mem_ball_zero_iff.2 (hz.trans_lt hR₃)
    refine (((hG.analyticAt (isOpen_ball.mem_nhds hz₃)).harmonicAt_log_norm (hG0 z hz₃)).add
      ?_).add ?_
    · exact ((hP.const_mul ε).analyticAt (isOpen_ball.mem_nhds hz₁)).harmonicAt_re
    · exact ((hQs.const_mul (conj ε)).analyticAt (isOpen_ball.mem_nhds hz₂)).harmonicAt_re
  -- the bound of `u₂` in the annulus
  obtain ⟨w₀, hw₀, hbound⟩ := exists_norm_eq_forall_le_max hr₀ (h01.trans h1) hr' ht₁ hR₂ hQ
    hQs hconj hχ hχ0 hχ1 hs₂
  set M := max (u₂ w₀) (a * ‖ε‖ ^ 2 * (-l)) with hM
  -- the maximum of `u₁`
  obtain ⟨x, hx, hxmax⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd (f := u₁)
    (K := closedBall (0 : ℂ) r₁) (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hr₁.le⟩
    (fun w hw ↦ (hharm₁ w hw).1.continuousAt.continuousWithinAt)
    fun w hw ↦ hharm₁ w (interior_subset hw)
  rw [frontier_closedBall _ hr₁.ne'] at hx
  have hxn : ‖x‖ = r₁ := mem_sphere_zero_iff_norm.1 hx
  -- the two inequalities
  have key₁ : u₁ x ≤ M - ‖ε‖ ^ 2 := by
    obtain ⟨z', hz', hz'1, hle, hlog⟩ := hfar x hxn
    have h1 := hu₁s x (norm_pos_iff.1 (hxn ▸ hr₁)) (hxn ▸ hR₃)
    have h2 : s₂ z' + Real.log ‖χ z'‖ ≤ M := hbound z' hz' hz'1
    linarith
  have key₂ : u₂ w₀ ≤ u₁ x - ‖ε‖ ^ 2 := by
    obtain ⟨ζ, hζ0, hζ, hle, hlog⟩ := hnear w₀ hw₀
    have h1 := hu₁s ζ hζ0 (hζ.trans hR₃)
    have h2 : u₁ ζ ≤ u₁ x := hxmax (mem_closedBall_zero_iff.2 hζ.le)
    change s₂ w₀ + Real.log ‖χ w₀‖ ≤ u₁ x - ‖ε‖ ^ 2
    linarith
  have hfin : u₁ x ≤ a * ‖ε‖ ^ 2 * (-l) := by
    rcases max_cases (u₂ w₀) (a * ‖ε‖ ^ 2 * (-l)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [← hM] at h <;>
      linarith
  have h0 : u₁ 0 ≤ u₁ x := hxmax (mem_closedBall_self hr₁.le)
  have h00 : u₁ 0 = Real.log ‖G 0‖ + (ε * P 0).re := by simp [hu₁, hQs0]
  linarith

end PolyaTchebotarev
