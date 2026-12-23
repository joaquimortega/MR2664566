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

Step 5 of `blueprint/M10_Variation.md`, as a statement about abstract functions: two harmonic
functions, one in a disc and one in an annulus that reaches the unit circle, are compared by the
maximum principle.
-/

open Complex Metric Set Filter MeasureTheory InnerProductSpace
open scoped Real Topology ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The real part of a function holomorphic near a point is harmonic there. -/
theorem harmonicAt_re_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) : HarmonicAt (fun w ↦ (f w).re) z :=
  (hf.analyticAt (hU.mem_nhds hz)).harmonicAt_re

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
    · exact harmonicAt_re_of_differentiableOn (hP.const_mul ε) isOpen_ball hz₁
    · exact harmonicAt_re_of_differentiableOn (hQs.const_mul (conj ε)) isOpen_ball hz₂
  -- the domain of `s₂`
  set D : Set ℂ := {z | r' < ‖z‖ ∧ 0 < ‖z‖ ∧ ‖z‖ < R₂}
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hharm₂ : ∀ z ∈ D, HarmonicAt s₂ z := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 hz.2.1
    have hlog : HarmonicAt (fun w : ℂ ↦ Real.log ‖w‖) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz0
    have hsub : D ⊆ {w | r' < ‖w‖} := fun w hw ↦ hw.1
    have h2 : HarmonicAt (fun w ↦ (ε * Q w).re) z :=
      harmonicAt_re_of_differentiableOn ((hQ.mono hsub).const_mul ε) hDo hz
    have h3 : HarmonicAt (fun w ↦ (conj ε * Qs w).re) z :=
      harmonicAt_re_of_differentiableOn (hQs.const_mul (conj ε)) isOpen_ball
        (mem_ball_zero_iff.2 hz.2.2)
    have h4 := (hlog.sub (harmonicAt_const (x := z) l)).const_smul (c := a * ‖ε‖ ^ 2)
    have := ((hlog.neg.sub h2).add h3).add h4
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ ?_)).1 this
    simp [hs₂]
  have hharmu₂ : ∀ z, r₀ ≤ ‖z‖ → ‖z‖ < 1 → HarmonicAt u₂ z := by
    intro z hz hz1
    have htz : t₁ < ‖z‖ := ht₁.trans_le hz
    have hAo : IsOpen {z : ℂ | t₁ < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    refine (hharm₂ z ⟨hr'.trans_le hz, hr₀.trans_le hz, hz1.trans hR₂⟩).add ?_
    exact (hχ.analyticAt (hAo.mem_nhds ⟨htz, hz1⟩)).harmonicAt_log_norm (hχ0 z htz hz1)
  -- the maximum of `u₂` on the inner circle
  have hsph : ∀ z ∈ sphere (0 : ℂ) r₀, r₀ ≤ ‖z‖ ∧ ‖z‖ < 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz.ge, hz ▸ h01.trans h1⟩
  obtain ⟨w₀, hw₀, hw₀max⟩ := (isCompact_sphere (0 : ℂ) r₀).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 hr₀.le) (f := u₂) fun z hz ↦
      (hharmu₂ z (hsph z hz).1 (hsph z hz).2).1.continuousAt.continuousWithinAt
  set M := max (u₂ w₀) (a * ‖ε‖ ^ 2 * (-l)) with hM
  -- on the unit circle `s₂` is constant
  have hs₂one : ∀ z, ‖z‖ = 1 → s₂ z = a * ‖ε‖ ^ 2 * (-l) := by
    intro z hz
    have : (conj ε * Qs z).re = (ε * Q z).re := by
      rw [hconj z hz, ← map_mul, conj_re]
    rw [hs₂, hz, this, Real.log_one]
    ring
  have hbound : ∀ z, r₀ ≤ ‖z‖ → ‖z‖ < 1 → u₂ z ≤ M := by
    intro z hz hz1
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hopen : IsOpen (D ∩ s₂ ⁻¹' Iio (a * ‖ε‖ ^ 2 * (-l) + η)) :=
      ContinuousOn.isOpen_inter_preimage
        (fun w hw ↦ (hharm₂ w hw).1.continuousAt.continuousWithinAt) hDo isOpen_Iio
    have hsub : sphere (0 : ℂ) 1 ⊆ D ∩ s₂ ⁻¹' Iio (a * ‖ε‖ ^ 2 * (-l) + η) := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · linarith
      · rw [hw]
        exact one_pos
      · rwa [hw]
      · rw [mem_preimage, hs₂one w hw, mem_Iio]
        linarith
    obtain ⟨δ, hδ, hδsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hopen hsub
    obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hz1 (max_lt (sub_lt_self 1 hδ) zero_lt_one))
    obtain ⟨hzs, hs'⟩ := max_lt_iff.1 hs
    obtain ⟨hδs, hs0⟩ := max_lt_iff.1 hs'
    set K : Set ℂ := {w | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ s}
    have hKc : IsCompact K := by
      refine (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset ?_
        fun w hw ↦ mem_closedBall_zero_iff.2 hw.2
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hKharm : ∀ w ∈ K, HarmonicAt u₂ w := fun w hw ↦ hharmu₂ w hw.1 (hw.2.trans_lt hs1)
    have hzK : z ∈ K := ⟨hz, hzs.le⟩
    obtain ⟨x, hx, hxmax⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd (f := u₂)
      (K := K) hKc ⟨z, hzK⟩ (fun w hw ↦ (hKharm w hw).1.continuousAt.continuousWithinAt)
      fun w hw ↦ hKharm w (interior_subset hw)
    have hxK : x ∈ K := hKc.isClosed.frontier_subset hx
    have hxb : ‖x‖ = r₀ ∨ ‖x‖ = s := by
      by_contra h
      rw [not_or] at h
      refine hx.2 (mem_interior.2 ⟨{w | r₀ < ‖w‖ ∧ ‖w‖ < s}, fun w hw ↦ ⟨hw.1.le, hw.2.le⟩,
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const),
        lt_of_le_of_ne hxK.1 (Ne.symm h.1), lt_of_le_of_ne hxK.2 h.2⟩)
    refine (hxmax hzK).trans ?_
    rcases hxb with h | h
    · have h' : u₂ x ≤ u₂ w₀ := hw₀max (mem_sphere_zero_iff_norm.2 h)
      linarith [le_max_left (u₂ w₀) (a * ‖ε‖ ^ 2 * (-l))]
    · have hx0 : x ≠ 0 := norm_pos_iff.1 (h ▸ hs0)
      have hxt : x ∈ thickening δ (sphere (0 : ℂ) 1) := by
        rw [mem_thickening_iff]
        refine ⟨(‖x‖ : ℂ)⁻¹ * x, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, norm_real, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
        · have e : x - (‖x‖ : ℂ)⁻¹ * x = ((1 - s⁻¹ : ℝ) : ℂ) * x := by
            rw [h]
            push_cast
            ring
          have e2 : (1 - s⁻¹) * s = s - 1 := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hs0.ne']
          rw [dist_eq_norm, e, norm_mul, norm_real, Real.norm_eq_abs, h]
          rw [← abs_of_pos hs0, ← abs_mul, abs_of_pos hs0, e2, abs_sub_comm,
            abs_of_pos (sub_pos.2 hs1)]
          linarith
      have h2 : s₂ x < a * ‖ε‖ ^ 2 * (-l) + η := (hδsub hxt).2
      have h3 : Real.log ‖χ x‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg _)
          (hχ1 x (ht₁.trans_le hxK.1) (hxK.2.trans_lt hs1)).le
      change s₂ x + Real.log ‖χ x‖ ≤ M + η
      linarith [le_max_right (u₂ w₀) (a * ‖ε‖ ^ 2 * (-l))]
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
    obtain ⟨ζ, hζ0, hζ, hle, hlog⟩ := hnear w₀ (mem_sphere_zero_iff_norm.1 hw₀)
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
