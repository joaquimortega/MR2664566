/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev
public import PolyaTchebotarev.Welding.Univalence

/-!
# Lemmas for Theorem 2.3 and Remark 2.4

Statements about welding maps (`IsWelding`) used for Theorem 2.3 and Remark 2.4 of the paper:

* a translate of a welding map is a welding map (`IsWelding.sub_const`);
* two welding maps which send the same cut point to infinity differ by an affine map
  (`IsWelding.exists_affine`), by the uniqueness of the glued map applied to `1 / (f - f 0)`;
* for `s = ±1` the map `z / (1 - s z)²` welds the two half circles (`isWelding_halfPartition`),
  which gives two welding maps of one partition that are not affine images of each other;
* the involution of a welding map is determined by the map (`IsWelding.cis_refl_eq`).
-/

open Complex Metric Set Filter
open scoped Real Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {n m : ℕ} {P : NestedPartition n} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}

/-- A translate of a welding map is a welding map. -/
lemma IsWelding.sub_const (h : IsWelding P f fb) (a : ℂ) :
    IsWelding P (fun z ↦ f z - a) (fun ζ ↦ (Homeomorph.addRight (-a)).onePointCongr (fb ζ)) where
  differentiableOn := h.differentiableOn.sub_const a
  injOn x hx y hy hxy := h.injOn hx hy (sub_left_injective hxy)
  continuousOn := (Homeomorph.addRight (-a)).onePointCongr.continuous.comp_continuousOn
    h.continuousOn
  eq_coe z hz := by
    rw [h.eq_coe z hz]
    exact congrArg _ (sub_eq_add_neg (f z) a).symm
  glue k θ hθ := by rw [h.glue k θ hθ]

/-- Two welding maps that send the same cut point to infinity differ by an affine map. -/
theorem IsWelding.exists_affine {g : ℂ → ℂ} {gb : ℂ → OnePoint ℂ} (hf : IsWelding P f fb)
    (hg : IsWelding P g gb) {k₀ : Fin (2 * n)} (hfk : fb (P.node k₀) = OnePoint.infty)
    (hgk : gb (P.node k₀) = OnePoint.infty) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = a * f z + b := by
  obtain ⟨F, hF, hFf, hFb⟩ := (hf.sub_const (f 0)).exists_isExteriorWelding (sub_self _)
  obtain ⟨G, hG, hGg, hGb⟩ := (hg.sub_const (g 0)).exists_isExteriorWelding (sub_self _)
  obtain ⟨b, hb⟩ := IsGluedMap.unique hF.isGluedMap hG.isGluedMap
  have hn : P.node k₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (P.norm_node k₀)
  have hF0 : F (P.node k₀) = 0 := (hFb _ hn).1.1 (by rw [hfk]; rfl)
  have hG0 : G (P.node k₀) = 0 := (hGb _ hn).1.1 (by rw [hgk]; rfl)
  have hb0 : b = 0 := by
    have := hb (P.node k₀) ⟨sphere_subset_closedBall hn, ne_of_mem_sphere hn one_ne_zero⟩
    rwa [hF0, hG0, mul_zero, zero_add, eq_comm] at this
  set c := (deriv (fun z ↦ f z - f 0) 0)⁻¹
  set d := (deriv (fun z ↦ g z - g 0) 0)⁻¹
  have hc0 : c ≠ 0 := hF.hasSimplePole.1
  have hd0 : d ≠ 0 := hG.hasSimplePole.1
  refine ⟨c / d, g 0 - c / d * f 0, div_ne_zero hc0 hd0, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · ring
  have hzz : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz, hz0⟩
  have h1 := hb z ⟨ball_subset_closedBall hz, hz0⟩
  rw [hGg z hzz, hFf z hzz, hb0, add_zero] at h1
  have h2 := congrArg (·⁻¹) h1
  simp only [inv_inv, mul_inv, inv_div] at h2
  linear_combination h2

/-- The partition of the circle in two half circles. -/
def halfPartition : NestedPartition 1 where
  cut := ![0, π, 2 * π]
  strictMono_cut := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i
    · exact Real.pi_pos
    · change π < 2 * π
      linarith [Real.pi_pos]
  cut_last := (zero_add (2 * π)).symm
  pair := ![1, 0]
  pair_pair k := by fin_cases k <;> rfl
  pair_ne k := by fin_cases k <;> decide
  length_eq k := by
    fin_cases k
    · change 2 * π - π = π - 0
      ring
    · change π - 0 = 2 * π - π
      ring
  nested j k hjk hk := by
    revert hjk hk
    fin_cases j <;> fin_cases k <;> decide

/-- The involution of the two half circles is the complex conjugation `z ↦ z⁻¹`. -/
lemma cis_halfPartition_refl (k : Fin (2 * 1)) (θ : ℝ) :
    cis (halfPartition.refl k θ) = (cis θ)⁻¹ := by
  have h : halfPartition.refl k θ = -θ + 2 * π := by
    fin_cases k
    · change 0 + 2 * π - θ = -θ + 2 * π
      ring
    · change π + π - θ = -θ + 2 * π
      ring
  rw [h, cis_add_two_pi]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← cis_add]
  simp [cis]

/-- The boundary values of `z / (1 - s z)²`, with the value infinity at `s`. -/
def koebeBoundary (s ζ : ℂ) : OnePoint ℂ :=
  if ζ = s then OnePoint.infty else ((ζ / (1 - s * ζ) ^ 2 : ℂ) : OnePoint ℂ)

/-- The boundary values of `z / (1 - s z)²`, `s² = 1`, are continuous on the closed disc with values
in the Riemann sphere. -/
lemma continuous_koebeBoundary_on {s : ℂ} (hs : s * s = 1) :
    ContinuousOn (koebeBoundary s) (closedBall 0 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hden : ∀ ζ, ζ ≠ s → 1 - s * ζ ≠ 0 := fun ζ hζ h ↦
    hζ (mul_left_cancel₀ hs0 (by rw [hs]; exact (sub_eq_zero.1 h).symm))
  intro x _
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hx : x = s
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    have h0 : Tendsto (fun ζ ↦ (1 - s * ζ) ^ 2 / ζ) (𝓝[≠] s) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun ζ ↦ (1 - s * ζ) ^ 2 / ζ) s :=
          ContinuousAt.div (by fun_prop) continuousAt_id hs0
        have h1 := this.tendsto
        rw [hs, sub_self, zero_pow two_ne_zero, zero_div] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs0)]
          with ζ hζ hζ0
        exact div_ne_zero (pow_ne_zero _ (hden ζ hζ)) hζ0
    have h2 := (tendsto_inv₀_nhdsNE_zero.comp h0).mono_right Metric.cobounded_eq_cocompact.le
    rw [← coclosedCompact_eq_cocompact] at h2
    have h3 := OnePoint.tendsto_coe_infty.comp h2
    rw [show koebeBoundary s s = OnePoint.infty from ite_eq_left rfl]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    simp only [koebeBoundary, ite_eq_right (show ζ ≠ s from hζ), Function.comp_apply, inv_div]
  · have hev : (fun ζ ↦ ((ζ / (1 - s * ζ) ^ 2 : ℂ) : OnePoint ℂ)) =ᶠ[𝓝 x] koebeBoundary s := by
      filter_upwards [isOpen_ne.mem_nhds hx] with ζ hζ
      exact (ite_eq_right hζ).symm
    refine ContinuousAt.congr ?_ hev
    exact OnePoint.continuous_coe.continuousAt.comp
      (continuousAt_id.div (by fun_prop) (pow_ne_zero _ (hden x hx)))

/-- For `s = ±1`, the map `z / (1 - s z)²` welds the two half circles. -/
lemma isWelding_halfPartition {s : ℂ} (hs : s * s = 1) :
    IsWelding halfPartition (fun z ↦ z / (1 - s * z) ^ 2) (koebeBoundary s) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hsn : ‖s‖ = 1 := by
    have : ‖s‖ * ‖s‖ = 1 := by rw [← norm_mul, hs, norm_one]
    nlinarith [norm_nonneg s]
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ s := fun z hz h ↦ by
    rw [h, mem_ball_zero_iff, hsn] at hz
    exact lt_irrefl _ hz
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - s * z ≠ 0 := fun z hz h ↦
    hne z hz (mul_left_cancel₀ hs0 (by rw [hs]; exact (sub_eq_zero.1 h).symm))
  refine ⟨fun z hz ↦ ?_, fun x hx y hy hxy ↦ ?_, continuous_koebeBoundary_on hs,
    fun z hz ↦ ite_eq_right (hne z hz), fun k θ _ ↦ ?_⟩
  · have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - s * w) ^ 2) z := by fun_prop
    exact (differentiableAt_id.div h1 (pow_ne_zero _ (hden z hz))).differentiableWithinAt
  · rw [div_eq_div_iff (pow_ne_zero _ (hden x hx)) (pow_ne_zero _ (hden y hy))] at hxy
    have h : (x - y) * (1 - x * y) = 0 := by
      linear_combination hxy - x * y * (y - x) * hs
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    have h1 : ‖x * y‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg x, norm_nonneg y, mem_ball_zero_iff.1 hx, mem_ball_zero_iff.1 hy]
    rw [← sub_eq_zero.1 h, norm_one] at h1
    exact absurd h1 (lt_irrefl _)
  · have hz0 : cis θ ≠ 0 := cis_ne_zero θ
    rw [cis_halfPartition_refl]
    generalize cis θ = z at hz0 ⊢
    have hiff : z⁻¹ = s ↔ z = s := by
      rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right hs]
    by_cases hz : z = s
    · simp only [koebeBoundary, ite_eq_left hz, ite_eq_left (hiff.2 hz)]
    simp only [koebeBoundary, ite_eq_right hz, ite_eq_right (mt hiff.1 hz)]
    congr 1
    have h1 : 1 - s * z ≠ 0 := fun h ↦
      hz (mul_left_cancel₀ hs0 (by rw [hs]; exact (sub_eq_zero.1 h).symm))
    have h2 : (1 - s * z⁻¹) ^ 2 = (1 - s * z) ^ 2 / z ^ 2 := by
      field_simp
      linear_combination (1 - z ^ 2) * hs
    rw [h2]
    field_simp [h1]

/-- The involution of a welding map is determined by the map. -/
theorem IsWelding.cis_refl_eq {Q : NestedPartition m} {gb : ℂ → OnePoint ℂ} (hP : IsWelding P f fb)
    (hQ : IsWelding Q f gb) {j : Fin (2 * n)} {k : Fin (2 * m)} {θ φ : ℝ} (hθ : θ ∈ P.arc j)
    (hφ : φ ∈ Q.arc k) (h : cis θ = cis φ) : cis (P.refl j θ) = cis (Q.refl k φ) := by
  have hfg : EqOn fb gb (closedBall 0 1) :=
    EqOn.of_subset_closure (s := ball (0 : ℂ) 1)
      (fun z hz ↦ by rw [hP.eq_coe z hz, hQ.eq_coe z hz]) hP.continuousOn hQ.continuousOn
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have hs : ∀ t : ℝ, cis t ∈ sphere (0 : ℂ) 1 := fun t ↦ mem_sphere_zero_iff_norm.2 (norm_cis t)
  obtain ⟨F, hF, -, hFb⟩ := (hP.sub_const (f 0)).exists_isExteriorWelding (sub_self _)
  have hFeq : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1, fb ζ = fb ξ → F ζ = F ξ := by
    intro ζ hζ ξ hξ heq
    rcases hx : (Homeomorph.addRight (-f 0)).onePointCongr (fb ζ) with _ | w
    · rw [(hFb ζ hζ).1.1 hx, (hFb ξ hξ).1.1 (by rw [← heq]; exact hx)]
    · rw [(((hFb ζ hζ).2 w).1 hx).2, (((hFb ξ hξ).2 w).1 (by rw [← heq]; exact hx)).2]
  have hQθ : fb (cis (Q.refl k φ)) = fb (cis θ) := by
    rw [hfg (sphere_subset_closedBall (hs _)), hfg (sphere_subset_closedBall (hs _)), h,
      hQ.glue k φ hφ]
  have hF' : F (cis (Q.refl k φ)) = F (cis θ) := hFeq _ (hs _) _ (hs _) hQθ
  rcases P.exists_eq_node_or_mem_arc (norm_cis (Q.refl k φ)) with ⟨i, hi⟩ | ⟨i, t, ht, hi⟩
  · exact absurd (hi ▸ hF') (IsGluedMap.node_ne hF.isGluedMap i hθ)
  rw [hi] at hF' ⊢
  rcases IsGluedMap.eq_or_eq_refl hF.isGluedMap hθ ht hF'.symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact absurd (hi.trans h) (Q.cis_refl_ne hφ)
  · rfl

end PolyaTchebotarev
