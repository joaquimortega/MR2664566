/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Problems
public import PolyaTchebotarev.Extremal.VariationInequality
public import PolyaTchebotarev.Extremal.VariationSplitting

/-!
# The variation of the capacity

The first variation of the capacity of a continuum `K` when it is moved by the maps `w ↦ w + ε
ρ(w)`, `ρ` holomorphic in a neighbourhood of `K` and zero at the given points. This is the method of
inner variations of Goluzin.

The proof is divided in `VariationSplitting` (Laurent splitting), `VariationExterior` (the inverse
of an exterior map), `VariationMoved` (the moved continuum `K_ε`), `VariationEstimate` (the
estimate of the first order), `VariationComparison` (the two harmonic functions),
`VariationInequality` (the inequality `Re (ε B) ≤ C ‖ε‖²`) and this file.

See `blueprint/M10_Variation.md`.

## Implementation notes

* SIMPLIFICATION: the two harmonic functions are compared without the suprema `m₁`, `m₂` of the
  blueprint: the maximum of the first one on the disc of radius `r₁` and that of the second one on
  the circle of radius `r₀` suffice.
* The splitting of `Φ` is done with two Cauchy integrals on fixed circles.
* `E.Finite` is not needed. For `E = ∅` the hypothesis `hmin` cannot hold (take a point).
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial ComplexConjugate

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- If `Re (ε B) ≤ C ‖ε‖²` for all small `ε`, then `B = 0`. -/
theorem eq_zero_of_eventually_re_mul_le {B : ℂ} {C : ℝ}
    (h : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (ε * B).re ≤ C * ‖ε‖ ^ 2) : B = 0 := by
  by_contra hB
  have hBn : 0 < ‖B‖ ^ 2 := by
    have := norm_pos_iff.2 hB
    positivity
  have hlim : Tendsto (fun η : ℝ ↦ (η : ℂ) * conj B) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous (fun η : ℝ ↦ (η : ℂ) * conj B) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact mul_ne_zero (ofReal_ne_zero.2 hη.ne') ((map_ne_zero _).2 hB)
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η * C < 1 := by
    have : Tendsto (fun η : ℝ ↦ η * C) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const C
    exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos
  obtain ⟨η, ⟨h1, h2⟩, hη : 0 < η⟩ :=
    (((hlim.eventually h).and hsmall).and self_mem_nhdsWithin).exists
  have e1 : ((η : ℂ) * conj B * B).re = η * ‖B‖ ^ 2 := by
    rw [mul_assoc, conj_mul', ← ofReal_pow, ← ofReal_mul, ofReal_re]
  have e2 : ‖(η : ℂ) * conj B‖ = η * ‖B‖ := by
    rw [norm_mul, norm_real, RCLike.norm_conj, Real.norm_of_nonneg hη.le]
  rw [e1, e2] at h1
  have : η * ‖B‖ ^ 2 * (1 - η * C) ≤ 0 := by nlinarith only [h1]
  exact this.not_gt (mul_pos (mul_pos hη hBn) (sub_pos.2 h2))

/-- **Vanishing of the first variation.** Let `K` be a continuum that contains `E`, `F` the exterior
map of its unbounded complementary component, and suppose that no continuum that contains `E` has
smaller capacity. If `ρ` is holomorphic in a neighbourhood of `K` and vanishes on `E`, then the
integral of `ρ (F z) / (z² F' z)` along the circles near the unit circle is zero. -/
theorem circleIntegral_eq_zero_of_extremal {E K N : Set ℂ} (hK : IsContinuum K) (hE : E ⊆ K)
    {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c) (hFK : omitted F = TauCeti.filledHull K)
    (hmin : ∀ K', IsContinuum K' → E ⊆ K' → ‖c‖ ≤ logCapacity K') (hN : IsOpen N) (hKN : K ⊆ N)
    {ρ : ℂ → ℂ} (hρ : DifferentiableOn ℂ ρ N) (hρE : ∀ a ∈ E, ρ a = 0) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), (∮ z in C(0, t), ρ (F z) / (z ^ 2 * deriv F z)) = 0 := by
  have hKc := hK.isCompact
  -- the neighbourhood of `K` and the bounds of `ρ`
  obtain ⟨δ₀, hδ₀, hδ₀N⟩ := hKc.exists_cthickening_subset_open hN hKN
  set δ : ℝ := δ₀ / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have h3δ : cthickening (3 * δ) K ⊆ N := by
    rwa [show 3 * δ = δ₀ by rw [hδdef]; ring]
  have hρan : AnalyticOnNhd ℂ ρ N := hρ.analyticOnNhd hN
  have hρd : ∀ w ∈ cthickening (3 * δ) K, DifferentiableAt ℂ ρ w :=
    fun w hw ↦ (hρan w (h3δ hw)).differentiableAt
  obtain ⟨M₁, hM₁⟩ := (hKc.cthickening (r := 3 * δ)).exists_bound_of_continuousOn
    (hρan.continuousOn.mono h3δ)
  obtain ⟨M₂, hM₂⟩ := (hKc.cthickening (r := 3 * δ)).exists_bound_of_continuousOn
    (hρan.deriv.continuousOn.mono h3δ)
  set M : ℝ := max (max M₁ M₂) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hρM : ∀ w ∈ cthickening (3 * δ) K, ‖ρ w‖ ≤ M :=
    fun w hw ↦ (hM₁ w hw).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hρ'M : ∀ w ∈ cthickening (3 * δ) K, ‖deriv ρ w‖ ≤ M :=
    fun w hw ↦ (hM₂ w hw).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hδ3 : cthickening δ K ⊆ cthickening (3 * δ) K := cthickening_mono (by linarith) K
  -- the radius `t₀`
  obtain ⟨t₀, ht₀, hFt₀⟩ := hF.exists_forall_mem (U := thickening δ K) isOpen_thickening <| by
    rw [hFK]
    exact (frontier_filledHull_subset hK).trans (self_subset_thickening hδ K)
  have hFδ : ∀ z, t₀ < ‖z‖ → ‖z‖ < 1 → F z ∈ cthickening δ K :=
    fun z h1 h2 ↦ thickening_subset_cthickening δ K (hFt₀ z h1 h2)
  set A : Set ℂ := {z | t₀ < ‖z‖ ∧ ‖z‖ < 1}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hAD : A ⊆ ball (0 : ℂ) 1 \ {0} := fun z hz ↦
    ⟨mem_ball_zero_iff.2 hz.2, norm_pos_iff.1 (ht₀.1.trans hz.1)⟩
  set Φ : ℂ → ℂ := fun z ↦ ρ (F z) / (z * deriv F z) with hΦdef
  have hFan : AnalyticOnNhd ℂ F (ball 0 1 \ {0}) := hF.differentiableOn.analyticOnNhd hDo
  have hΦ : DifferentiableOn ℂ Φ A := by
    intro z hz
    have hzD := hAD hz
    have h1 : DifferentiableAt ℂ (fun z ↦ ρ (F z)) z :=
      DifferentiableAt.comp z (hρd _ (hδ3 (hFδ z hz.1 hz.2))) (hFan z hzD).differentiableAt
    have h2 : DifferentiableAt ℂ (fun z ↦ z * deriv F z) z :=
      differentiableAt_id.mul (hFan.deriv z hzD).differentiableAt
    exact (h1.div h2 (mul_ne_zero hzD.2 (hF.deriv_ne_zero hzD))).differentiableWithinAt
  -- the radii
  obtain ⟨d, hd, hd1⟩ : ∃ d > 0, t₀ + 8 * d = 1 :=
    ⟨(1 - t₀) / 8, by linarith [ht₀.2], by ring⟩
  have ht₀0 := ht₀.1
  obtain ⟨P, Q, Qs, hP, hQ, hQs, hQs0, hsplit, hconj, hP0⟩ :=
    exists_laurent_splitting (Φ := Φ) (t₀ := t₀) (r' := t₀ + d) (r := t₀ + 7 * d) ht₀0
      (by linarith) (by linarith) (by linarith) hΦ
  -- it is enough to show that the mean `P 0` of `Φ` vanishes
  suffices hB : P 0 = 0 by
    have hr : t₀ + 7 * d < 1 := by linarith
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    have hcirc : ∀ a b : ℝ, t₀ < a → a ≤ b → b < 1 →
        (∮ z in C(0, b), Φ z / z) = ∮ z in C(0, a), Φ z / z := by
      intro a b ha hab hb
      have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ A := by
        rintro w ⟨hw1, hw2⟩
        rw [mem_closedBall_zero_iff] at hw1
        rw [mem_ball_zero_iff, not_lt] at hw2
        exact ⟨ha.trans_le hw2, hw1.trans_lt hb⟩
      have hd' : DifferentiableOn ℂ (fun z ↦ Φ z / z) A :=
        hΦ.div differentiableOn_id fun z hz ↦ (hAD hz).2
      refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        (ht₀0.trans ha) hab countable_empty (hd'.continuousOn.mono hsub) fun w hw ↦ ?_
      exact hd'.differentiableAt (hAo.mem_nhds (hsub ⟨ball_subset_closedBall hw.1.1,
        fun h ↦ hw.1.2 (ball_subset_closedBall h)⟩))
    have h0 : (∮ z in C(0, t₀ + 7 * d), Φ z / z) = 0 := by
      rw [hB] at hP0
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      exact (mul_eq_zero.1 hP0.symm).resolve_left (inv_ne_zero h2pi)
    have ht0 : (∮ z in C(0, t), Φ z / z) = 0 := by
      rcases le_total t (t₀ + 7 * d) with h | h
      · rw [← hcirc t _ ht.1 h hr, h0]
      · rw [hcirc _ t (by linarith) h ht.2, h0]
    refine Eq.trans ?_ ht0
    refine circleIntegral.integral_congr (ht₀0.trans ht.1).le fun z _ ↦ ?_
    simp only [hΦdef, div_div]
    ring_nf
  obtain ⟨C, hC⟩ := exists_eventually_re_mul_le hK hE hF hFK hmin (hρan.continuousOn.mono h3δ)
    hρd hρM hρ'M hρE hδ hM ht₀.1 hd hd1 hFδ hP hQ hQs hQs0 hsplit hconj
  exact eq_zero_of_eventually_re_mul_le hC

end PolyaTchebotarev
