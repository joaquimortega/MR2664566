/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Exterior
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Capacity and conformal radius

The logarithmic capacity (Chebyshev constant) of the omitted set of an exterior map is the modulus
of the residue (`IsExteriorMap.logCapacity_omitted`). The upper bound uses the Faber polynomials
of the exterior map and the lower bound the maximum principle. Hence the capacity of a continuum is
its conformal radius (`logCapacity_eq_conformalRadius_aux`). This is the capacity of the paper.

See `blueprint/M08_Capacity.md`.

## Implementation notes

In the uniqueness of the conformal radius the radius is identified with the capacity by
`IsExteriorMap.logCapacity_omitted`, and the rotation lemma is only used for the equality of the
two maps. The simple pole of `z ↦ f⁻¹ (R / z)` comes from the removable singularity theorem
applied to `f⁻¹ v - v`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- Each term of the infimum that defines the capacity is nonnegative. -/
private lemma capTerm_nonneg (K : Set ℂ) (p : ℂ[X]) :
    0 ≤ (sSup ((fun z ↦ ‖p.eval z‖) '' K)) ^ (1 / (p.natDegree : ℝ)) :=
  Real.rpow_nonneg (Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)) _

private lemma bddBelow_capTerm (K : Set ℂ) :
    BddBelow (range fun p : {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} ↦
      (sSup ((fun z ↦ ‖p.val.eval z‖) '' K)) ^ (1 / (p.val.natDegree : ℝ))) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact capTerm_nonneg K p.val⟩

private instance : Nonempty {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} :=
  ⟨⟨Polynomial.X, Polynomial.monic_X, by simp⟩⟩

private lemma logCapacity_le_capTerm (K : Set ℂ) {p : ℂ[X]} (hp : p.Monic) (hn : 0 < p.natDegree) :
    logCapacity K ≤ (sSup ((fun z ↦ ‖p.eval z‖) '' K)) ^ (1 / (p.natDegree : ℝ)) :=
  ciInf_le (bddBelow_capTerm K) ⟨p, hp, hn⟩

/-- A monic polynomial of positive degree bounded by `M` on a set bounds the capacity of the set. -/
lemma logCapacity_le_of_norm_eval_le {L : Set ℂ} (hL : L.Nonempty) {p : ℂ[X]} (hp : p.Monic)
    (hdeg : 0 < p.natDegree) {M : ℝ} (hM : ∀ z ∈ L, ‖p.eval z‖ ≤ M) :
    logCapacity L ≤ M ^ (1 / (p.natDegree : ℝ)) :=
  (logCapacity_le_capTerm L hp hdeg).trans (Real.rpow_le_rpow
    (Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _))
    (csSup_le (hL.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)) (by positivity))

/-- The capacity is nonnegative. -/
lemma logCapacity_nonneg (K : Set ℂ) : 0 ≤ logCapacity K :=
  Real.iInf_nonneg fun p ↦ capTerm_nonneg K p.val

/-- The capacity is monotone on sets contained in a compact set. -/
lemma logCapacity_mono {K L : Set ℂ} (hL : IsCompact L) (hK : K.Nonempty) (h : K ⊆ L) :
    logCapacity K ≤ logCapacity L := by
  refine ciInf_mono (bddBelow_capTerm K) fun p ↦ ?_
  refine Real.rpow_le_rpow (Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _))
    ?_ (by positivity)
  exact csSup_le_csSup (hL.image p.val.continuous.norm).bddAbove (hK.image _) (image_mono h)

/-- The capacity of a point is zero. -/
lemma logCapacity_singleton (a : ℂ) : logCapacity {a} = 0 := by
  refine le_antisymm ?_ (logCapacity_nonneg _)
  have h := logCapacity_le_capTerm {a} (Polynomial.monic_X_sub_C a) (by simp)
  simpa using h

/-- Filling the holes of a compact set does not change its capacity. -/
lemma logCapacity_filledHull {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    logCapacity (TauCeti.filledHull K) = logCapacity K := by
  have hcl := hK.isClosed
  have hH : IsCompact (TauCeti.filledHull K) :=
    Metric.isCompact_of_isClosed_isBounded (IsClosed.isClosed_filledHull hcl)
      (TauCeti.isBounded_filledHull.2 hK.isBounded)
  refine le_antisymm ?_ (logCapacity_mono hH hne TauCeti.subset_filledHull)
  refine ciInf_mono (bddBelow_capTerm _) fun p ↦ ?_
  refine Real.rpow_le_rpow (Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _))
    ?_ (by positivity)
  have hbdd := (hK.image p.val.continuous.norm).bddAbove
  refine csSup_le ((hne.mono TauCeti.subset_filledHull).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzK : z ∈ K
  · exact le_csSup hbdd (mem_image_of_mem _ hzK)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := TauCeti.filledHull K \ K)
    (hH.isBounded.subset sdiff_subset) p.val.differentiable.diffContOnCl (fun w hw ↦ ?_)
    (subset_closure ⟨hz, hzK⟩)
  exact le_csSup hbdd (mem_image_of_mem _ (hcl.frontier_filledHull_sdiff_subset hw))

/-- The capacity is invariant under translations. -/
lemma logCapacity_image_add (K : Set ℂ) (a : ℂ) :
    logCapacity ((fun z ↦ z + a) '' K) = logCapacity K := by
  let e : {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} ≃ {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} :=
    { toFun := fun p ↦ ⟨p.val.comp (Polynomial.X - Polynomial.C a),
        p.property.1.comp_X_sub_C a, by simpa [Polynomial.natDegree_comp] using p.property.2⟩
      invFun := fun p ↦ ⟨p.val.comp (Polynomial.X + Polynomial.C a),
        p.property.1.comp_X_add_C a, by simpa [Polynomial.natDegree_comp] using p.property.2⟩
      left_inv := fun p ↦ by ext1; simp [Polynomial.comp_assoc]
      right_inv := fun p ↦ by ext1; simp [Polynomial.comp_assoc] }
  refine (Equiv.iInf_congr e fun p ↦ ?_).symm
  simp [e, image_image, Polynomial.natDegree_comp, Polynomial.eval_comp]

/-- The capacity is invariant under complex conjugation. -/
lemma logCapacity_image_conj (K : Set ℂ) :
    logCapacity (starRingEnd ℂ '' K) = logCapacity K := by
  let e : {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} ≃ {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree} :=
    { toFun := fun p ↦ ⟨p.val.map (starRingEnd ℂ), p.property.1.map _, by simpa using p.property.2⟩
      invFun := fun p ↦ ⟨p.val.map (starRingEnd ℂ), p.property.1.map _, by simpa using p.property.2⟩
      left_inv := fun p ↦ by ext1; simp [Polynomial.map_map]
      right_inv := fun p ↦ by ext1; simp [Polynomial.map_map] }
  refine (Equiv.iInf_congr e fun p ↦ ?_).symm
  simp [e, image_image]

/-- The polynomial part, in terms of `F`, of a function with a pole at the origin. -/
theorem IsExteriorMap.exists_polynomial_sub {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) (n : ℕ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
    ∃ (P : ℂ[X]) (R : ℂ → ℂ), P.natDegree ≤ n ∧ P.coeff n = g 0 / c ^ n ∧
      DifferentiableOn ℂ R (ball 0 1) ∧ R 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z / z ^ n = P.eval (F z) + R z := by
  obtain ⟨hc, h0, hh, hF⟩ := h.hasSimplePole
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0mem
  induction n generalizing g with
  | zero =>
    refine ⟨Polynomial.C (g 0), fun z ↦ g z - g 0, by simp, by simp, hg.sub_const _, by simp,
      fun z _ ↦ by simp⟩
  | succ n ih =>
    set u : ℂ → ℂ := fun z ↦ c + z * h0 z with hu
    have hud : DifferentiableOn ℂ u (ball 0 1) :=
      (differentiableOn_const c).add (differentiableOn_id.mul hh)
    set a : ℂ := g 0 / c ^ (n + 1) with ha
    set k : ℂ → ℂ := fun z ↦ g z - a * u z ^ (n + 1) with hk
    have hkd : DifferentiableOn ℂ k (ball 0 1) := hg.sub ((hud.pow _).const_mul a)
    have hk0 : k 0 = 0 := by
      simp only [hk, hu, ha, zero_mul, add_zero]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hc), sub_self]
    have hg1 : DifferentiableOn ℂ (dslope k 0) (ball 0 1) :=
      (Complex.differentiableOn_dslope hnhds).2 hkd
    obtain ⟨P, R, hPd, _, hR, hR0, hPR⟩ := ih hg1
    refine ⟨P + Polynomial.C a * Polynomial.X ^ (n + 1), R, ?_, ?_, hR, hR0, fun z hz ↦ ?_⟩
    · exact Polynomial.natDegree_add_le_of_degree_le (hPd.trans n.le_succ)
        (Polynomial.natDegree_C_mul_X_pow_le _ _)
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hPd), ite_eq_left rfl, zero_add]
    have hz0 : z ≠ 0 := hz.2
    have hkz : z * dslope k 0 z = k z := by
      simpa [hk0] using sub_smul_dslope k 0 z
    have hFu : F z = u z / z := by
      rw [hF z hz, hu]
      field_simp
    have h1 : g z / z ^ (n + 1) = dslope k 0 z / z ^ n + a * F z ^ (n + 1) := by
      have h2 : g z = z * dslope k 0 z + a * u z ^ (n + 1) := by
        rw [hkz, hk]
        ring
      rw [h2, hFu, div_pow]
      field_simp
      ring
    rw [h1, hPR z hz]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

private lemma sphere_subset_punctured {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    sphere (0 : ℂ) r ⊆ ball 0 1 \ {0} := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  refine ⟨by rw [mem_ball_zero_iff, hz]; exact hr.2, fun h0 ↦ ?_⟩
  rw [mem_singleton_iff] at h0
  rw [h0, norm_zero] at hz
  exact hr.1.ne hz

private lemma continuousOn_deriv_exterior {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : ContinuousOn (deriv F) (sphere 0 r) :=
  (h.differentiableOn.deriv (isOpen_ball.sdiff isClosed_singleton)).continuousOn.mono
    (sphere_subset_punctured hr)

/-- In the integrals below, `P (F z)` may be replaced by the constant `P w`. -/
private lemma circleIntegral_reduce {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) (P : ℂ[X])
    {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : ∀ z ∈ sphere (0 : ℂ) r, F z ≠ w) :
    (∮ z in C(0, r), (P.eval (F z) + R z) * deriv F z / (F z - w)) =
      ∮ z in C(0, r), (P.eval w + R z) * (deriv F z / (F z - w)) := by
  have hD : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub := sphere_subset_punctured hr
  have hFc : ContinuousOn F (sphere 0 r) := h.differentiableOn.continuousOn.mono hsub
  have hF'c := continuousOn_deriv_exterior h hr
  have hRc : ContinuousOn R (sphere 0 r) :=
    hR.continuousOn.mono (hsub.trans sdiff_subset)
  have hq : ContinuousOn (fun z ↦ deriv F z / (F z - w)) (sphere 0 r) :=
    hF'c.div (hFc.sub continuousOn_const) fun z hz ↦ sub_ne_zero.2 (hw z hz)
  set s : ℂ[X] := P /ₘ (Polynomial.X - Polynomial.C w) with hs
  have hPs : ∀ x, P.eval x = P.eval w + (x - w) * s.eval x := by
    intro x
    have h1 := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C w)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, ← hs] at h1
    conv_lhs => rw [← h1]
    simp
  obtain ⟨S, hS⟩ := Polynomial.derivative_surjective s
  have h0 : (∮ z in C(0, r), s.eval (F z) * deriv F z) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z ↦ S.eval (F z))
      hr.1.le fun z hz ↦ ?_
    have h1 : HasDerivAt F (deriv F z) z :=
      (h.differentiableOn.differentiableAt (hD.mem_nhds (hsub hz))).hasDerivAt
    have h2 := (S.hasDerivAt (F z)).comp z h1
    rw [hS] at h2
    exact h2.hasDerivWithinAt
  have hi1 : CircleIntegrable (fun z ↦ (P.eval w + R z) * (deriv F z / (F z - w))) 0 r :=
    ((continuousOn_const.add hRc).mul hq).circleIntegrable hr.1.le
  have hi2 : CircleIntegrable (fun z ↦ s.eval (F z) * deriv F z) 0 r :=
    ((s.continuous.comp_continuousOn hFc).mul hF'c).circleIntegrable hr.1.le
  have he : EqOn (fun z ↦ (P.eval (F z) + R z) * deriv F z / (F z - w))
      (fun z ↦ (P.eval w + R z) * (deriv F z / (F z - w)) + s.eval (F z) * deriv F z)
      (sphere 0 r) := by
    intro z hz
    have hne : F z - w ≠ 0 := sub_ne_zero.2 (hw z hz)
    dsimp only
    rw [hPs (F z)]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr.1.le he, circleIntegral.integral_add hi1 hi2, h0, add_zero]

private lemma circleIntegral_eq_zero_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∮ z in C(0, r), f z) = 0 := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.1.le countable_empty
    (hf.continuousOn.mono hsub) fun z hz ↦ ?_
  exact hf.differentiableAt (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz.1)))

/-- The integral of `(P ∘ F + R) F' / (F - w)` along a circle, `w` in the omitted set. -/
theorem IsExteriorMap.circleIntegral_div_sub {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    {w : ℂ} (hw : w ∈ omitted F) (P : ℂ[X]) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∮ z in C(0, r), (P.eval (F z) + R z) * deriv F z / (F z - w)) =
      -(2 * π * I * (P.eval w + R 0)) := by
  obtain ⟨hc, h0, hh, hF⟩ := h.hasSimplePole
  have hD : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub := sphere_subset_punctured hr
  have hwF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z ≠ w := fun z hz hzw ↦ hw ⟨z, hz, hzw⟩
  rw [circleIntegral_reduce h P hR hr fun z hz ↦ hwF z (hsub hz)]
  set G : ℂ → ℂ := fun z ↦ c + z * (h0 z - w) with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    (differentiableOn_const c).add (differentiableOn_id.mul (hh.sub_const w))
  have hGF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = (F z - w) * z := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    rw [hG, hF z hz]
    field_simp
    ring
  have hG0 : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · simpa [hG, hz0] using hc
    rw [hGF z ⟨hz, hz0⟩]
    exact mul_ne_zero (sub_ne_zero.2 (hwF z ⟨hz, hz0⟩)) hz0
  set L : ℂ → ℂ := fun z ↦ (P.eval w + R z) * (deriv G z / G z) with hL
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    (hR.const_add _).mul ((hGd.deriv isOpen_ball).div hGd hG0)
  set N : ℂ → ℂ := fun z ↦ P.eval w + R z with hN
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hR.const_add _
  have he : EqOn (fun z ↦ (P.eval w + R z) * (deriv F z / (F z - w)))
      (fun z ↦ L z - (z - 0)⁻¹ • N z) (sphere 0 r) := by
    intro z hz
    have hzD := hsub hz
    have hz0 : z ≠ 0 := hzD.2
    have hne : F z - w ≠ 0 := sub_ne_zero.2 (hwF z hzD)
    have h1 : HasDerivAt F (deriv F z) z :=
      (h.differentiableOn.differentiableAt (hD.mem_nhds hzD)).hasDerivAt
    have h2 : HasDerivAt G (deriv F z * z + (F z - w) * 1) z := by
      refine ((h1.sub_const w).mul (hasDerivAt_id z)).congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds hzD] with y hy
      exact hGF y hy
    simp only [hL, hN]
    rw [h2.deriv, hGF z hzD, sub_zero, smul_eq_mul]
    field_simp
    ring
  have hsub' : sphere (0 : ℂ) r ⊆ ball 0 1 := hsub.trans sdiff_subset
  have hi1 : CircleIntegrable L 0 r := (hLd.continuousOn.mono hsub').circleIntegrable hr.1.le
  have hi2 : CircleIntegrable (fun z ↦ (z - 0)⁻¹ • N z) 0 r := by
    refine ContinuousOn.circleIntegrable hr.1.le 
      (ContinuousOn.fun_smul ?_ (hNd.continuousOn.mono hsub'))
    exact ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      fun z hz ↦ sub_ne_zero.2 (hsub hz).2
  rw [circleIntegral.integral_congr hr.1.le he, circleIntegral.integral_sub hi1 hi2,
    circleIntegral_eq_zero_of_differentiableOn_ball hLd hr,
    (hNd.mono (closedBall_subset_ball hr.2)).circleIntegral_sub_inv_smul (mem_ball_self hr.1)]
  simp [hN]

/-- The logarithmic derivative of `F - F z₀` is `G' / G + (z - z₀)⁻¹ - z⁻¹`, with `G`
holomorphic in the disc without zeros. -/
private lemma exists_deriv_div_sub_apply_eq {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) {z₀ : ℂ}
    (hz₀D : z₀ ∈ ball (0 : ℂ) 1 \ {0}) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z ≠ z₀ →
        deriv F z / (F z - F z₀) = deriv G z / G z + (z - z₀)⁻¹ - z⁻¹ := by
  obtain ⟨hc, h0, hh, hF⟩ := h.hasSimplePole
  have hD : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hdF := h.deriv_ne_zero hz₀D
  have hz₀ : z₀ ≠ 0 := hz₀D.2
  set w := F z₀ with hw
  set M : ℂ → ℂ := fun z ↦ c + z * (h0 z - w) with hM
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    (differentiableOn_const c).add (differentiableOn_id.mul (hh.sub_const w))
  have hMF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, M z = (F z - w) * z := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    rw [hM, hF z hz]
    field_simp
    ring
  have hMz₀ : M z₀ = 0 := by rw [hMF z₀ hz₀D, hw, sub_self, zero_mul]
  set G : ℂ → ℂ := dslope M z₀ with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz₀D.1)).2 hMd
  have hGM : ∀ z, (z - z₀) * G z = M z := by
    intro z
    simpa [hMz₀] using sub_smul_dslope M z₀ z
  have hG0 : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 := by
    intro z hz hGz
    by_cases h1 : z = z₀
    · have h2 : HasDerivAt M (deriv F z₀ * z₀ + (F z₀ - w) * 1) z₀ := by
        have h3 : HasDerivAt F (deriv F z₀) z₀ :=
          (h.differentiableOn.differentiableAt (hD.mem_nhds hz₀D)).hasDerivAt
        refine ((h3.sub_const w).mul (hasDerivAt_id z₀)).congr_of_eventuallyEq ?_
        filter_upwards [hD.mem_nhds hz₀D] with y hy
        exact hMF y hy
      rw [h1, hG, dslope_same, h2.deriv, ← hw, sub_self, zero_mul, add_zero] at hGz
      exact mul_ne_zero hdF hz₀ hGz
    have h2 : M z = 0 := by rw [← hGM z, hGz, mul_zero]
    by_cases hz0 : z = 0
    · simp [hM, hz0, hc] at h2
    rw [hMF z ⟨hz, hz0⟩, mul_eq_zero, sub_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact h1 (h.injOn ⟨hz, hz0⟩ hz₀D h2)
    · exact hz0 h2
  refine ⟨G, hGd, hG0, fun z hzD hne ↦ ?_⟩
  have hz0 : z ≠ 0 := hzD.2
  have hzz : z - z₀ ≠ 0 := sub_ne_zero.2 hne
  have h1 : HasDerivAt F (deriv F z) z :=
    (h.differentiableOn.differentiableAt (hD.mem_nhds hzD)).hasDerivAt
  have h2 : HasDerivAt M (deriv F z * z + (F z - w) * 1) z := by
    refine ((h1.sub_const w).mul (hasDerivAt_id z)).congr_of_eventuallyEq ?_
    filter_upwards [hD.mem_nhds hzD] with y hy
    exact hMF y hy
  have h3 : HasDerivAt M (1 * G z + (z - z₀) * deriv G z) z := by
    have h4 : HasDerivAt G (deriv G z) z :=
      (hGd.differentiableAt (isOpen_ball.mem_nhds hzD.1)).hasDerivAt
    exact (((hasDerivAt_id z).sub_const z₀).mul h4).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hGM y).symm)
  have h5 := h3.unique h2
  have h6 : (F z - w) * z = (z - z₀) * G z := by rw [hGM z, hMF z hzD]
  have hGz := hG0 z hzD.1
  have h8 : deriv F z * z = G z + (z - z₀) * deriv G z - (F z - w) := by
    linear_combination -h5
  have h9 : F z - w = (z - z₀) * G z / z := by
    rw [← h6, mul_div_cancel_right₀ _ hz0]
  have h10 : deriv F z = (G z + (z - z₀) * deriv G z - (F z - w)) / z := by
    rw [← h8, mul_div_cancel_right₀ _ hz0]
  rw [h10, h9]
  field_simp
  ring

/-- The integral of `(P ∘ F + R) F' / (F - F z₀)` along a circle around `z₀`. -/
theorem IsExteriorMap.circleIntegral_div_sub_apply {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (P : ℂ[X]) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo ‖z₀‖ 1) :
    (∮ z in C(0, r), (P.eval (F z) + R z) * deriv F z / (F z - F z₀)) =
      2 * π * I * (R z₀ - R 0) := by
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨(norm_nonneg z₀).trans_lt hr.1, hr.2⟩
  have hsub := sphere_subset_punctured hr'
  have hz₀D : z₀ ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 (hr.1.trans hr.2), hz₀⟩
  have hne0 : ∀ z ∈ sphere (0 : ℂ) r, z ≠ z₀ := by
    intro z hz h1
    rw [mem_sphere_zero_iff_norm, h1] at hz
    exact hr.1.ne hz
  have hwF : ∀ z ∈ sphere (0 : ℂ) r, F z ≠ F z₀ := fun z hz h1 ↦
    hne0 z hz (h.injOn (hsub hz) hz₀D h1)
  rw [circleIntegral_reduce h P hR hr' hwF]
  obtain ⟨G, hGd, hG0, hdec⟩ := exists_deriv_div_sub_apply_eq h hz₀D
  set w := F z₀
  set L : ℂ → ℂ := fun z ↦ (P.eval w + R z) * (deriv G z / G z) with hL
  have hLd : DifferentiableOn ℂ L (ball 0 1) :=
    (hR.const_add _).mul ((hGd.deriv isOpen_ball).div hGd hG0)
  set N : ℂ → ℂ := fun z ↦ P.eval w + R z with hN
  have hNd : DifferentiableOn ℂ N (ball 0 1) := hR.const_add _
  have he : EqOn (fun z ↦ (P.eval w + R z) * (deriv F z / (F z - w)))
      (fun z ↦ L z + (z - z₀)⁻¹ • N z - (z - 0)⁻¹ • N z) (sphere 0 r) := by
    intro z hz
    simp only [hL, hN]
    rw [hdec z (hsub hz) (hne0 z hz), sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  have hsub' : sphere (0 : ℂ) r ⊆ ball 0 1 := hsub.trans sdiff_subset
  have hi1 : CircleIntegrable L 0 r := (hLd.continuousOn.mono hsub').circleIntegrable hr'.1.le
  have hi2 : ∀ a : ℂ, (∀ z ∈ sphere (0 : ℂ) r, z ≠ a) →
      CircleIntegrable (fun z ↦ (z - a)⁻¹ • N z) 0 r := by
    intro a ha
    refine ContinuousOn.circleIntegrable hr'.1.le
      (ContinuousOn.fun_smul ?_ (hNd.continuousOn.mono hsub'))
    exact ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      fun z hz ↦ sub_ne_zero.2 (ha z hz)
  have hNc := hNd.mono (closedBall_subset_ball hr.2)
  have hi3 : CircleIntegrable (fun z ↦ L z + (z - z₀)⁻¹ • N z) 0 r := hi1.add (hi2 z₀ hne0)
  rw [circleIntegral.integral_congr hr'.1.le he,
    circleIntegral.integral_sub hi3 (hi2 0 fun z hz ↦ (hsub hz).2),
    circleIntegral.integral_add hi1 (hi2 z₀ hne0),
    circleIntegral_eq_zero_of_differentiableOn_ball hLd hr',
    hNc.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hr.1),
    hNc.circleIntegral_sub_inv_smul (mem_ball_self hr'.1)]
  simp only [hN, smul_eq_mul, zero_add]
  ring

/-- The upper bound of the capacity of the omitted set, by the Faber polynomials. -/
private lemma logCapacity_omitted_le_div {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : logCapacity (omitted F) ≤ ‖c‖ / r := by
  have hO := h.isContinuum_omitted
  have hsub := sphere_subset_punctured hr
  have hsph : (sphere (0 : ℂ) r).Nonempty := NormedSpace.sphere_nonempty.2 hr.1.le
  have hFc : ContinuousOn F (sphere 0 r) := h.differentiableOn.continuousOn.mono hsub
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn hsph
    ((continuous_infDist_pt (omitted F)).comp_continuousOn hFc)
  set δ := infDist (F z₁) (omitted F)
  have hδ : 0 < δ :=
    (hO.isCompact.isClosed.notMem_iff_infDist_pos hO.isConnected.nonempty).1
      fun h1 ↦ h1 (mem_image_of_mem F (hsub hz₁))
  obtain ⟨z₂, _, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hsph
    (continuousOn_deriv_exterior h hr).norm
  set B := ‖deriv F z₂‖
  set L := r * B / δ with hLdef
  have hL : 0 ≤ L := div_nonneg (mul_nonneg hr.1.le (norm_nonneg _)) hδ.le
  have hn : ∀ n : ℕ, 0 < n →
      logCapacity (omitted F) ≤ ‖c‖ / r * (L + 1) ^ (1 / (n : ℝ)) := by
    intro n hn
    obtain ⟨p, R, hpd, hpc, hR, hR0, hpR⟩ :=
      h.exists_polynomial_sub n (g := fun _ ↦ c ^ n) (differentiableOn_const _)
    rw [div_self (pow_ne_zero _ h.hasSimplePole.1)] at hpc
    have hpm : p.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hpd hpc
    have hpn : p.natDegree = n :=
      le_antisymm hpd (Polynomial.le_natDegree_of_ne_zero (by rw [hpc]; exact one_ne_zero))
    have hbound : ∀ w ∈ omitted F, ‖p.eval w‖ ≤ (‖c‖ / r) ^ n * (L + 1) := by
      intro w hw
      have h1 := h.circleIntegral_div_sub hw p hR hr
      have h2 : ∀ z ∈ sphere (0 : ℂ) r,
          ‖(p.eval (F z) + R z) * deriv F z / (F z - w)‖ ≤ (‖c‖ / r) ^ n * (B / δ) := by
        intro z hz
        have h3 : δ ≤ ‖F z - w‖ := by
          rw [← dist_eq_norm]
          exact (hmin hz).trans (infDist_le_dist_of_mem hw)
        rw [← hpR z (hsub hz), norm_div, norm_mul, norm_div, norm_pow, norm_pow,
          mem_sphere_zero_iff_norm.1 hz, ← div_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div₀ (norm_nonneg _) (hmax hz) hδ h3)
          (pow_nonneg (div_nonneg (norm_nonneg _) hr.1.le) _)
      have h4 := circleIntegral.norm_integral_le_of_norm_le_const hr.1.le h2
      rw [h1, hR0, add_zero, norm_neg, norm_mul] at h4
      have h5 : ‖2 * (π : ℂ) * I‖ = 2 * π := by
        simp [abs_of_pos Real.pi_pos]
      rw [h5] at h4
      have h6 : 2 * π * r * ((‖c‖ / r) ^ n * (B / δ)) = 2 * π * ((‖c‖ / r) ^ n * L) := by
        rw [hLdef]
        ring
      rw [h6] at h4
      refine (le_of_mul_le_mul_left h4 Real.two_pi_pos).trans ?_
      have : 0 ≤ ‖c‖ / r := div_nonneg (norm_nonneg _) hr.1.le
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    have hcr : 0 ≤ ‖c‖ / r := div_nonneg (norm_nonneg _) hr.1.le
    refine (logCapacity_le_capTerm (omitted F) hpm (hpn ▸ hn)).trans ?_
    rw [hpn]
    have h7 : sSup ((fun z ↦ ‖p.eval z‖) '' omitted F) ≤ (‖c‖ / r) ^ n * (L + 1) := by
      refine csSup_le (hO.isConnected.nonempty.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hbound w hw
    refine (Real.rpow_le_rpow (Real.sSup_nonneg (by
      rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)) h7 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (pow_nonneg hcr _) (by linarith), one_div,
      Real.pow_rpow_inv_natCast hcr hn.ne']
  have hlim : Tendsto (fun n : ℕ ↦ ‖c‖ / r * (L + 1) ^ (1 / (n : ℝ))) atTop
      (𝓝 (‖c‖ / r)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (L + 1) ^ (1 / (n : ℝ))) atTop (𝓝 ((L + 1) ^ (0 : ℝ))) :=
      ((Real.continuous_const_rpow (by linarith : L + 1 ≠ 0)).tendsto 0).comp
        tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at h1
    simpa using h1.const_mul (‖c‖ / r)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n h1 ↦ hn n h1⟩)

/-- The lower bound: a monic polynomial of degree `n` is at least `‖c‖ ^ n` somewhere on the
omitted set, by the maximum principle for `p (F z) z ^ n`. -/
private lemma pow_norm_le_sSup_norm_eval {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) {p : ℂ[X]}
    (hpm : p.Monic) : ‖c‖ ^ p.natDegree ≤ sSup ((fun z ↦ ‖p.eval z‖) '' omitted F) := by
  have hO := h.isContinuum_omitted
  set n := p.natDegree with hndef
  set M := sSup ((fun z ↦ ‖p.eval z‖) '' omitted F)
  refine le_of_forall_gt_imp_ge_of_dense fun M' hM' ↦ ?_
  obtain ⟨_, h0, hh, hF⟩ := h.hasSimplePole
  have hU : IsOpen {w : ℂ | ‖p.eval w‖ < M'} := isOpen_lt p.continuous.norm continuous_const
  have hfr : frontier (omitted F) ⊆ {w : ℂ | ‖p.eval w‖ < M'} := by
    refine hO.isCompact.isClosed.frontier_subset.trans fun w hw ↦ ?_
    exact (le_csSup (hO.isCompact.image p.continuous.norm).bddAbove
      (mem_image_of_mem _ hw)).trans_lt hM'
  obtain ⟨r, hr, hrU⟩ := h.exists_forall_mem hU hfr
  set u : ℂ → ℂ := fun z ↦ c + z * h0 z with hu
  have hud : DifferentiableOn ℂ u (ball 0 1) :=
    (differentiableOn_const c).add (differentiableOn_id.mul hh)
  set H : ℂ → ℂ := fun z ↦ ∑ i ∈ Finset.range (n + 1), p.coeff i * u z ^ i * z ^ (n - i)
    with hH
  have hHd : DifferentiableOn ℂ H (ball 0 1) := by
    refine DifferentiableOn.fun_sum fun i _ ↦ ?_
    exact ((hud.pow i).const_mul _).mul (differentiableOn_id.pow _)
  have hH0 : H 0 = c ^ n := by
    simp only [hH]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · simp [hu, hndef, hpm.coeff_natDegree]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [zero_pow (Nat.sub_ne_zero_of_lt hi), mul_zero]
  have hHF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, H z = p.eval (F z) * z ^ n := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hFu : F z = u z / z := by
      rw [hF z hz, hu]
      field_simp
    rw [Polynomial.eval_eq_sum_range, ← hndef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [hFu, div_pow, ← pow_sub_mul_pow z hi]
    field_simp
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hr.2
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hρ1, hρ2⟩
  have hmax : ‖H 0‖ ≤ M' := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
      (hHd.diffContOnCl_ball (closedBall_subset_ball hρ.2)) (fun z hz ↦ ?_)
      (subset_closure (mem_ball_self hρ.1))
    rw [frontier_ball _ hρ.1.ne'] at hz
    have hzD := sphere_subset_punctured hρ hz
    have hzn := mem_sphere_zero_iff_norm.1 hz
    rw [hHF z hzD, norm_mul, norm_pow, hzn]
    have h1 : ‖p.eval (F z)‖ < M' :=
      hrU z (hzn ▸ hρ1) (hzn ▸ hρ.2)
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.1.le hρ.2.le)).trans h1.le
  rwa [hH0, norm_pow] at hmax

/-- **Capacity and conformal radius.** The capacity of the omitted set of an exterior map is the
modulus of the residue. -/
theorem IsExteriorMap.logCapacity_omitted {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) :
    logCapacity (omitted F) = ‖c‖ := by
  refine le_antisymm ?_ ?_
  · have hlim : Tendsto (fun r : ℝ ↦ ‖c‖ / r) (𝓝[<] 1) (𝓝 ‖c‖) := by
      have h1 : Tendsto (fun r : ℝ ↦ ‖c‖ / r) (𝓝 1) (𝓝 (‖c‖ / 1)) :=
        tendsto_const_nhds.div tendsto_id one_ne_zero
      rw [div_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact logCapacity_omitted_le_div h hr
  · refine le_ciInf fun ⟨p, hpm, hpn⟩ ↦ ?_
    have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg c) p.natDegree)
      (pow_norm_le_sSup_norm_eval h hpm) (by positivity : (0 : ℝ) ≤ (p.natDegree : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (norm_nonneg c) hpn.ne'] at h1
    rwa [one_div]

/-- A continuum with more than one point has positive capacity. -/
lemma logCapacity_pos {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial) :
    0 < logCapacity K := by
  obtain ⟨F, c, hc, hF, hO⟩ := exists_isExteriorMap hK hn
  rw [← logCapacity_filledHull hK.isCompact hK.isConnected.nonempty, ← hO,
    hF.logCapacity_omitted, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact hc

/-- The inverse of a map of the complement of a compact set onto the exterior of a disc, with
`f z - z` convergent at infinity, tends to infinity at infinity. -/
private lemma tendsto_invFunOn_cobounded {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ} {R : ℝ}
    {c₀ : ℂ} (hf : DifferentiableOn ℂ f Kᶜ) (hbij : BijOn f Kᶜ {w | R < ‖w‖}) (hR : 0 < R)
    (hlim : Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀)) :
    Tendsto (Function.invFunOn f Kᶜ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  set g := Function.invFunOn f Kᶜ
  have hgf : ∀ w ∈ Kᶜ, g (f w) = w := fun w hw ↦ hbij.injOn.leftInvOn_invFunOn hw
  set φ : ℂ → ℂ := fun u ↦ (f u⁻¹)⁻¹ with hφ
  have hsub : Tendsto (fun u : ℂ ↦ u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  have h1 : Tendsto (fun u : ℂ ↦ 1 + u * (f u⁻¹ - u⁻¹)) (𝓝[≠] 0) (𝓝 1) := by
    have h2 := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℂ)))).mul
      (hlim.comp hsub)
    simpa using h2.const_add 1
  have h3 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), φ u = u / (1 + u * (f u⁻¹ - u⁻¹)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    have h4 : 1 + u * (f u⁻¹ - u⁻¹) = u * f u⁻¹ := by
      field_simp
      ring
    rw [h4, hφ, div_mul_cancel_left₀ hu0]
  have hslope : Tendsto (fun u : ℂ ↦ (1 + u * (f u⁻¹ - u⁻¹))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using h1.inv₀ one_ne_zero
  set ψ := Function.update φ 0 0
  have hψφ : ∀ u : ℂ, u ≠ 0 → ψ u = φ u := fun u hu ↦ Function.update_of_ne hu _ _
  have hψ0 : ψ 0 = 0 := Function.update_self _ _ _
  have hψ' : HasDerivAt ψ 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hslope.congr' ?_
    filter_upwards [h3, self_mem_nhdsWithin] with u hu hu0
    have hu0' : u ≠ 0 := hu0
    rw [slope_def_field, hψ0, hψφ u hu0', hu, sub_zero, sub_zero, div_right_comm,
      div_self hu0', one_div]
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u⁻¹ ∈ Kᶜ := hsub.eventually hK.isBounded.compl
  have hψd : ∀ᶠ u in 𝓝 (0 : ℂ), DifferentiableAt ℂ ψ u := by
    have h5 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ ψ u := by
      filter_upwards [hev, self_mem_nhdsWithin] with u huK hu0
      have hu0' : u ≠ 0 := hu0
      have h6 : DifferentiableAt ℂ φ u := by
        have h7 : DifferentiableAt ℂ (fun u ↦ f u⁻¹) u :=
          (hf.differentiableAt (hKo.mem_nhds huK)).comp u (differentiableAt_inv hu0')
        have h8 : f u⁻¹ ≠ 0 := norm_pos_iff.1 (hR.trans (hbij.mapsTo huK))
        exact h7.inv h8
      refine h6.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hu0'] with y hy
      exact hψφ y hy
    rw [eventually_nhdsWithin_iff] at h5
    filter_upwards [h5] with u hu
    by_cases hu0 : u = 0
    · exact hu0 ▸ hψ'.differentiableAt
    · exact hu hu0
  have hψa : AnalyticAt ℂ ψ 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 hψd
  have hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = ψ 0 := by
    intro h9
    have h10 : HasDerivAt ψ 0 0 := (hasDerivAt_const (0 : ℂ) (ψ 0)).congr_of_eventuallyEq h9
    exact one_ne_zero (hψ'.unique h10)
  have hopen := (hψa.eventually_constant_or_nhds_le_map_nhds).resolve_left hnc
  rw [hψ0] at hopen
  intro V hV
  obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm (E := ℂ)).mem_iff.1 hV
  set W : Set ℂ := {u | u ≠ 0 → u⁻¹ ∈ Kᶜ ∧ M ≤ ‖u⁻¹‖}
  have hWn : W ∈ 𝓝 (0 : ℂ) := by
    have h11 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u⁻¹ ∈ Kᶜ ∧ M ≤ ‖u⁻¹‖ :=
      hev.and (hsub.eventually ((hasBasis_cobounded_norm (E := ℂ)).mem_of_mem trivial))
    exact eventually_nhdsWithin_iff.1 h11
  have h12 : ψ '' W ∈ 𝓝 (0 : ℂ) :=
    hopen (mem_map.2 (mem_of_superset hWn (subset_preimage_image _ _)))
  have h13 : ∀ᶠ v : ℂ in Bornology.cobounded ℂ, v⁻¹ ∈ ψ '' W :=
    tendsto_inv₀_cobounded.eventually h12
  have h14 : ∀ᶠ v : ℂ in Bornology.cobounded ℂ, v ≠ 0 := Bornology.eventually_ne_cobounded 0
  rw [mem_map]
  filter_upwards [h13, h14] with v hv hv0
  obtain ⟨u, huW, huv⟩ := hv
  have hu0 : u ≠ 0 := by
    intro h15
    rw [h15, hψ0] at huv
    exact inv_ne_zero hv0 huv.symm
  obtain ⟨huK, huM⟩ := huW hu0
  have hfu : f u⁻¹ = v := by
    rw [hψφ u hu0] at huv
    exact inv_injective huv
  rw [mem_preimage, ← hfu, hgf _ huK]
  exact hM huM

/-- A map of the complement of `K` onto `{R < ‖w‖}` with `f z - z` convergent at infinity
gives the exterior map `z ↦ f⁻¹ (R / z)` of `K`. -/
private lemma exists_isExteriorMap_of_bijOn {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ}
    {R : ℝ} {c₀ : ℂ} (hf : DifferentiableOn ℂ f Kᶜ) (hbij : BijOn f Kᶜ {w | R < ‖w‖})
    (hR : 0 < R) (hlim : Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀)) :
    ∃ F : ℂ → ℂ, IsExteriorMap F R ∧ omitted F = K ∧ logCapacity K = R ∧
      ∀ w ∈ Kᶜ, (R : ℂ) / f w ∈ ball (0 : ℂ) 1 \ {0} ∧ F (R / f w) = w := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hglim := tendsto_invFunOn_cobounded hK hf hbij hR hlim
  set g := Function.invFunOn f Kᶜ
  have hgd : DifferentiableOn ℂ g {w | R < ‖w‖} := by
    rw [← hbij.image_eq]
    exact hf.invFunOn hKo hbij.injOn
  have hgm : ∀ v : ℂ, R < ‖v‖ → g v ∈ Kᶜ ∧ f (g v) = v := by
    intro v hv
    have h1 : v ∈ f '' Kᶜ := hbij.surjOn hv
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hgf : ∀ w ∈ Kᶜ, g (f w) = w := fun w hw ↦ hbij.injOn.leftInvOn_invFunOn hw
  have hinv : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, R < ‖(R : ℂ) / z‖ := by
    intro z hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      lt_div_iff₀ (norm_pos_iff.2 hz.2)]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz.1)
  have hfR : ∀ w ∈ Kᶜ, (R : ℂ) / f w ∈ ball (0 : ℂ) 1 \ {0} := by
    intro w hw
    have h1 : R < ‖f w‖ := hbij.mapsTo hw
    have h2 : f w ≠ 0 := norm_pos_iff.1 (hR.trans h1)
    refine ⟨?_, div_ne_zero hR0 h2⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one (hR.trans h1)]
    exact h1
  set F : ℂ → ℂ := fun z ↦ g (R / z) with hFdef
  have hFd : DifferentiableOn ℂ F (ball 0 1 \ {0}) :=
    hgd.comp ((differentiableOn_const _).div differentiableOn_id fun z hz ↦ hz.2) hinv
  have hFR : ∀ w ∈ Kᶜ, F (R / f w) = w := by
    intro w hw
    simp only [hFdef, div_div_cancel₀ hR0]
    exact hgf w hw
  have hFinj : InjOn F (ball 0 1 \ {0}) := by
    intro z hz z' hz' he
    have h1 := congrArg f he
    simp only [hFdef] at h1
    rw [(hgm _ (hinv z hz)).2, (hgm _ (hinv z' hz')).2] at h1
    have h2 := congrArg (fun x ↦ (R : ℂ) / x) h1
    simpa [div_div_cancel₀ hR0] using h2
  have himg : F '' (ball 0 1 \ {0}) = Kᶜ := by
    refine Subset.antisymm ?_ fun w hw ↦ ⟨_, hfR w hw, hFR w hw⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hgm _ (hinv z hz)).1
  have hglim' : Tendsto (fun v ↦ g v - v) (Bornology.cobounded ℂ) (𝓝 (-c₀)) := by
    refine (hlim.comp hglim).neg.congr' ?_
    have h1 : ∀ᶠ v : ℂ in Bornology.cobounded ℂ, R < ‖v‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop R
    filter_upwards [h1] with v hv
    simp [(hgm v hv).2]
  have hpole : HasSimplePole F R := by
    refine ⟨hR0, ?_⟩
    set h1 : ℂ → ℂ := fun z ↦ F z - R / z with hh1
    have h2 : Tendsto h1 (𝓝[≠] 0) (𝓝 (-c₀)) := by
      have h3 : Tendsto (fun z : ℂ ↦ (R : ℂ) / z) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
        have h4 := (tendsto_mul_left_cobounded hR0).comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
        exact h4.congr fun z ↦ (div_eq_mul_inv _ _).symm
      exact hglim'.comp h3
    refine ⟨Function.update h1 0 (-c₀), ?_, fun z hz ↦ ?_⟩
    · have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
      rw [← differentiableOn_compl_singleton_and_continuousAt_iff hnhds]
      refine ⟨?_, continuousAt_update_same.2 h2⟩
      have h5 : DifferentiableOn ℂ h1 (ball 0 1 \ {0}) :=
        hFd.sub ((differentiableOn_const _).div differentiableOn_id fun z hz ↦ hz.2)
      exact h5.congr fun z hz ↦ Function.update_of_ne hz.2 _ _
    · rw [Function.update_of_ne hz.2, hh1]
      ring
  have hE : IsExteriorMap F R := ⟨hpole, hFinj⟩
  have hO : omitted F = K := by rw [omitted, himg, compl_compl]
  refine ⟨F, hE, hO, ?_, fun w hw ↦ ⟨hfR w hw, hFR w hw⟩⟩
  rw [← hO, hE.logCapacity_omitted, Complex.norm_real, Real.norm_of_nonneg hR.le]

/-- The complement of a filled continuum is mapped onto the exterior of the disc of radius
`logCapacity K` by a normalized holomorphic map. -/
private lemma exists_bijOn_exterior_disc {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial)
    (hH : TauCeti.filledHull K = K) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Kᶜ ∧ BijOn f Kᶜ {w | logCapacity K < ‖w‖} ∧
      ∃ c₀, Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀) := by
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨F, c, hc0, hF, hO⟩ := exists_isExteriorMap hK hn
  rw [hH] at hO
  have hcap : logCapacity K = c := by
    rw [← hO, hF.logCapacity_omitted, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have himg : F '' (ball 0 1 \ {0}) = Kᶜ := by
    rw [← hO, omitted, compl_compl]
  set G := Function.invFunOn F (ball 0 1 \ {0})
  have hGd : DifferentiableOn ℂ G Kᶜ := by
    rw [← himg]
    exact hF.differentiableOn.invFunOn hDo hF.injOn
  have hGm : ∀ w ∈ Kᶜ, G w ∈ ball (0 : ℂ) 1 \ {0} ∧ F (G w) = w := by
    intro w hw
    rw [← himg] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hGF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G (F z) = z := fun z hz ↦
    hF.injOn.leftInvOn_invFunOn hz
  have hFmem : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z ∈ Kᶜ := fun z hz ↦
    himg ▸ mem_image_of_mem F hz
  have hc0' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  refine ⟨fun w ↦ c / G w, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (differentiableOn_const _).div hGd fun w hw ↦ (hGm w hw).1.2
  · intro w hw
    have h1 := (hGm w hw).1
    have h2 : ‖G w‖ < 1 := mem_ball_zero_iff.1 h1.1
    have h3 : 0 < ‖G w‖ := norm_pos_iff.2 h1.2
    rw [mem_ofPred_eq, hcap, norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le,
      lt_div_iff₀ h3]
    exact mul_lt_of_lt_one_right hc0 h2
  · intro w hw w' hw' he
    have h1 : G w = G w' := by
      have h2 := congrArg (fun x ↦ (c : ℂ) / x) he
      simpa [div_div_cancel₀ hc0'] using h2
    rw [← (hGm w hw).2, h1, (hGm w' hw').2]
  · intro v hv
    rw [mem_ofPred_eq, hcap] at hv
    have hv0 : v ≠ 0 := norm_pos_iff.1 (hc0.trans hv)
    have hz : (c : ℂ) / v ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, div_ne_zero hc0' hv0⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le,
        div_lt_one (hc0.trans hv)]
      exact hv
    refine ⟨F (c / v), hFmem _ hz, ?_⟩
    simp only [hGF _ hz, div_div_cancel₀ hc0']
  · obtain ⟨_, h0, hh, hF0⟩ := hF.hasSimplePole
    have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have hGlim : Tendsto G (Bornology.cobounded ℂ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨R, hR⟩ := hF.exists_forall_norm_lt hδ
      have h1 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ∈ Kᶜ := hK.isCompact.isBounded.compl
      filter_upwards [h1, tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with w hw hwR
      rw [dist_zero_right]
      exact hR _ (hGm w hw).1 (by rwa [(hGm w hw).2])
    refine ⟨-h0 0, ?_⟩
    have h1 : Tendsto (fun w ↦ -h0 (G w)) (Bornology.cobounded ℂ) (𝓝 (-h0 0)) :=
      ((hh.analyticAt hnhds).continuousAt.tendsto.comp hGlim).neg
    refine h1.congr' ?_
    have h2 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ∈ Kᶜ := hK.isCompact.isBounded.compl
    filter_upwards [h2] with w hw
    have h3 := hF0 _ (hGm w hw).1
    rw [(hGm w hw).2] at h3
    linear_combination h3

/-- The complement of a continuum `K` with connected complement is mapped conformally onto
`{logCapacity K < ‖w‖}` by a map with `f z - z` convergent at infinity, and such a map and the
radius of the disc are unique. -/
theorem logCapacity_eq_conformalRadius_aux {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial)
    (hc : IsConnected Kᶜ) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f Kᶜ ∧ BijOn f Kᶜ {w | logCapacity K < ‖w‖} ∧
      ∃ c₀, Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀)) ∧
    ∀ (f g : ℂ → ℂ) (R S : ℝ) (c₀ c₁ : ℂ), DifferentiableOn ℂ f Kᶜ → BijOn f Kᶜ {w | R < ‖w‖} →
      DifferentiableOn ℂ g Kᶜ → BijOn g Kᶜ {w | S < ‖w‖} → 0 < R → 0 < S →
      Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀) →
      Tendsto (fun z ↦ g z - z) (Bornology.cobounded ℂ) (𝓝 c₁) → R = S ∧ EqOn f g Kᶜ := by
  have hH : TauCeti.filledHull K = K := by
    refine TauCeti.filledHull_eq_self hc.isPreconnected fun hb ↦ ?_
    have h1 := hb.union hK.isCompact.isBounded
    rw [compl_union_self] at h1
    exact NormedSpace.unbounded_univ ℝ ℂ h1
  refine ⟨exists_bijOn_exterior_disc hK hn hH, ?_⟩
  intro f g R S c₀ c₁ hf hfb hg hgb hR hS hfl hgl
  obtain ⟨F, hF, hFO, hFc, hFw⟩ := exists_isExteriorMap_of_bijOn hK.isCompact hf hfb hR hfl
  obtain ⟨G, hG, hGO, hGc, hGw⟩ := exists_isExteriorMap_of_bijOn hK.isCompact hg hgb hS hgl
  have hRS : R = S := hFc.symm.trans hGc
  subst hRS
  refine ⟨rfl, ?_⟩
  obtain ⟨u, hu, hGF⟩ := hF.exists_rotation hG (hGO.trans hFO.symm)
  have hu1 : u = 1 := by
    obtain ⟨hR0, h0, hh0, hF0⟩ := hF.hasSimplePole
    obtain ⟨-, h1, hh1, hG1⟩ := hG.hasSimplePole
    have hu0 : u ≠ 0 := by
      rw [← norm_pos_iff, hu]
      exact one_pos
    have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (R : ℂ) + z * h1 z = R / u + z * h0 (u * z) := by
      filter_upwards [sdiff_mem_nhdsWithin_compl hnhds {0}] with z hz
      have hz0 : z ≠ 0 := hz.2
      have huz : u * z ∈ ball (0 : ℂ) 1 \ {0} := by
        refine ⟨?_, mul_ne_zero hu0 hz0⟩
        rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
        exact mem_ball_zero_iff.1 hz.1
      have h2 := hGF z hz
      rw [hG1 z hz, hF0 _ huz] at h2
      field_simp at h2 ⊢
      linear_combination h2
    have hc1 : ContinuousAt (fun z ↦ (R : ℂ) + z * h1 z) 0 :=
      continuousAt_const.add (continuousAt_id.mul (hh1.continuousOn.continuousAt hnhds))
    have hc2 : ContinuousAt (fun z ↦ (R : ℂ) / u + z * h0 (u * z)) 0 := by
      refine continuousAt_const.add (continuousAt_id.mul ?_)
      exact ContinuousAt.comp_of_eq (hh0.continuousOn.continuousAt hnhds)
        (continuousAt_const.mul continuousAt_id) (mul_zero u)
    have h3 := tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun z hz ↦ hz.symm))
    simp only [zero_mul, add_zero] at h3
    rw [eq_div_iff hu0] at h3
    exact mul_left_cancel₀ hR0 (h3.trans (mul_one _).symm)
  intro w hw
  obtain ⟨hz, hFz⟩ := hFw w hw
  obtain ⟨hz', hGz⟩ := hGw w hw
  have h1 : G (R / f w) = w := by rw [hGF _ hz, hu1, one_mul, hFz]
  have h2 := hG.injOn hz hz' (h1.trans hGz.symm)
  have h3 := congrArg (fun x ↦ (R : ℂ) / x) h2
  simpa [div_div_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne')] using h3

end PolyaTchebotarev
