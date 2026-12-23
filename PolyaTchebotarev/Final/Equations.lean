/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Equation
public import PolyaTchebotarev.Extremal.Laurentiev
public import PolyaTchebotarev.Extremal.LocalModel
public import PolyaTchebotarev.Extremal.BoundaryExtension

/-!
# The differential equations (4.1) and (4.3), and the reflection of admissible maps

Three facts used for Section 4 of the paper of Ortega-Cerdà and Pridhnani:

* `exists_differentialEquation`: the equation (4.1) `(z f' / f)² ∏ (f - b) = C ∏ (f - a)` for an
  extremal map, with the number of points `b` given by the number of preimages of infinity. It is
  Goluzin's equation for `1 / f`.
* `radial_equation`: its form (4.3) along a radius, by the chain rule.
* `IsAdmissibleMap.conj_conj`: the reflection of an admissible map for a symmetric set, used to
  prove the symmetry of extremal maps.

See `blueprint/M28_Main.md` and `blueprint/M20_Equation.md`.
-/

open Complex Metric Set Filter MeasureTheory Polynomial
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- Equation (4.3) along a radius, from equation (4.1). -/
lemma radial_equation {E : Finset ℂ} {B : Multiset ℂ} {f : ℂ → ℂ} {C : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) (h0 : f 0 = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (z * deriv f z / f z) ^ 2 * (B.map fun b ↦ f z - b).prod = C * ∏ a ∈ E, (f z - a))
    (γ : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun s : ℝ ↦ f (s * cis γ)) t ^ 2 * t ^ 2 *
        (B.map fun b ↦ f (t * cis γ) - b).prod =
      C * f (t * cis γ) ^ 2 * ∏ a ∈ E, (f (t * cis γ) - a) := by
  set z : ℂ := t * cis γ with hz
  have hzn : ‖z‖ = t := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, cis,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hzn]; exact ht.2
  have hz0 : z ≠ 0 := by
    rw [← norm_pos_iff, hzn]; exact ht.1
  have hfz : f z ≠ 0 := fun h ↦
    hz0 (hinj hzb (mem_ball_self one_pos) (h.trans h0.symm))
  have hd : HasDerivAt (fun s : ℝ ↦ f (s * cis γ)) (deriv f z * cis γ) t := by
    have h1 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ f (w * cis γ)) (deriv f z * cis γ) (t : ℂ) := by
      have h3 : HasDerivAt (fun w : ℂ ↦ w * cis γ) (cis γ) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const (cis γ)
      exact h1.comp (t : ℂ) h3
    exact h2.comp_ofReal
  rw [hd.deriv]
  have key : (z * deriv f z) ^ 2 * (B.map fun b ↦ f z - b).prod =
      C * f z ^ 2 * ∏ a ∈ E, (f z - a) := by
    have h := heq z hzb hz0
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hfz)] at h
    rw [h]; ring
  rw [← key, hz]
  ring

/-- Equation (4.1) with the exact number of parameters, for an extremal map which is known to be a
welding map and to correspond to an extremal continuum. -/
lemma exists_differentialEquation {n : ℕ} {P : NestedPartition n} {E : Finset ℂ}
    (hne : E.Nonempty) {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ} (hf : IsAdmissibleMap E f)
    (hw : IsWelding P f fb)
    (hK : IsExtremalContinuum (insert 0 (Inv.inv '' (E : Set ℂ))) (omitted fun z ↦ (f z)⁻¹)) :
    ∃ B : Multiset ℂ, (0 : ℂ) ∉ B ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
        (z * deriv f z / f z) ^ 2 * (B.map fun b ↦ f z - b).prod =
          (B.map fun b ↦ -b).prod / (∏ a ∈ E, -a) * ∏ a ∈ E, (f z - a)) ∧
      B.card < E.card ∧
        B.card + {ζ ∈ sphere (0 : ℂ) 1 | fb ζ = OnePoint.infty}.ncard = E.card := by
  obtain ⟨F, hF, hFf, hFb⟩ := hw.exists_isExteriorWelding hf.map_zero
  have h0E : (0 : ℂ) ∉ E := hf.zero_notMem
  set E' : Finset ℂ := insert 0 (E.image Inv.inv) with hE'
  have hcoe : (E' : Set ℂ) = insert 0 (Inv.inv '' (E : Set ℂ)) := by
    rw [hE', Finset.coe_insert, Finset.coe_image]
  have h0img : (0 : ℂ) ∉ E.image Inv.inv := by
    simp only [Finset.mem_image, inv_eq_zero, exists_eq_right]
    exact h0E
  have hcard : E'.card = E.card + 1 := by
    rw [hE', Finset.card_insert_of_notMem h0img,
      Finset.card_image_of_injective _ inv_injective]
  have hE1 : 1 ≤ E.card := hne.card_pos
  have homit : omitted F = omitted fun z ↦ (f z)⁻¹ := omitted_congr hFf
  rw [← homit, ← hcoe] at hK
  obtain ⟨Q, hQ, -⟩ := hK.exists_isGoluzinMap (by omega) hF.toIsExteriorMap
    hF.toIsExteriorMap.filledHull_omitted.symm
  obtain ⟨B, hBcard, hB0, hB⟩ :=
    IsGoluzinMap.inv_equation (E := E) (P := Q) hf (hQ.congr fun z hz ↦ (hFf z hz).symm)
  refine ⟨B, hB0, hB, ?_⟩
  have h0om : (0 : ℂ) ∈ omitted F := hK.subset (by simp [hE'])
  have hset : {ζ ∈ sphere (0 : ℂ) 1 | fb ζ = OnePoint.infty} =
      {ζ ∈ sphere (0 : ℂ) 1 | F ζ = 0} := by
    ext ζ
    exact and_congr_right fun hζ ↦ (hFb ζ hζ).1
  have hn := hQ.ncard_preimage hF.continuousOn h0om
  have h0mem : (0 : ℂ) ∈ E' := by simp [hE']
  rw [localOrder, ite_eq_left h0mem] at hn
  rw [hset, hn]
  omega

/-- The reflection in the real axis of an admissible map of a symmetric set is admissible, and it
has the conjugate derivative at the origin. -/
lemma IsAdmissibleMap.conj_conj {E : Set ℂ} (hsymm : ∀ a ∈ E, starRingEnd ℂ a ∈ E) {f : ℂ → ℂ}
    (hf : IsAdmissibleMap E f) :
    IsAdmissibleMap E (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) ∧
      deriv (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) 0 = starRingEnd ℂ (deriv f 0) := by
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simpa using hz
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    have h : DifferentiableAt ℂ f (starRingEnd ℂ z) :=
      hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmem z hz))
    have := h.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  · intro z hz w hw h
    have h' := hf.injOn (hmem z hz) (hmem w hw) ((starRingEnd ℂ).injective h)
    exact (starRingEnd ℂ).injective h'
  · intro z hz h
    have := hsymm _ h
    simp only [Function.comp_apply, Complex.conj_conj] at this
    exact hf.mapsTo (hmem z hz) this
  · simp [hf.map_zero]
  · simp

end PolyaTchebotarev
