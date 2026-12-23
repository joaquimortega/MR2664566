/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Variation

/-!
# Goluzin's differential equation

The exterior map of an extremal continuum satisfies the differential equation of Theorem 1.2, and
the extremal continuum has no interior points.

See `blueprint/M11_Goluzin.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The exterior map `F` satisfies the differential equation of Theorem 1.2 for the points of `E`
and the polynomial `P = ∏ (X - b)`; the omitted set contains `E` and has no interior points. -/
structure IsGoluzinMap (E : Finset ℂ) (P : ℂ[X]) (F : ℂ → ℂ) (c : ℂ) : Prop extends
    IsExteriorMap F c where
  two_le : 2 ≤ E.card
  monic : P.Monic
  natDegree : P.natDegree = E.card - 2
  subset : ↑E ⊆ omitted F
  ode : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∏ a ∈ E, (F z - a) = P.eval (F z) * (z * deriv F z) ^ 2
  interior_eq : interior (omitted F) = ∅

/-- Removing from a connected set a small open disc whose closure lies in the set leaves a
continuum. -/
private lemma isContinuum_sdiff_ball {O : Set ℂ} (hO : IsContinuum O) {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsub : closedBall w δ ⊆ O) : IsContinuum (O \ ball w δ) := by
  have hsph : sphere w δ ⊆ O \ ball w δ := fun x hx ↦
    ⟨hsub (sphere_subset_closedBall hx), by
      rw [mem_ball, mem_sphere.1 hx]; exact lt_irrefl δ⟩
  have hsc : IsPreconnected (sphere w δ) :=
    (isConnected_sphere (by simp) w hδ.le).isPreconnected
  have hsne : (sphere w δ).Nonempty := NormedSpace.sphere_nonempty.2 hδ.le
  refine ⟨hO.isCompact.diff isOpen_ball, hsne.mono hsph, ?_⟩
  rw [isPreconnected_closed_iff]
  -- it suffices to treat the case where the circle is in the first set
  have key : ∀ t t' : Set ℂ, IsClosed t → IsClosed t' → O \ ball w δ ⊆ t ∪ t' →
      ((O \ ball w δ) ∩ t').Nonempty → sphere w δ ⊆ t →
      ((O \ ball w δ) ∩ (t ∩ t')).Nonempty := by
    intro t t' ht ht' hcov hne' hst
    by_contra hemp
    have hX : IsClosed ((O \ ball w δ) ∩ t ∪ closedBall w δ) :=
      (((hO.isCompact.diff isOpen_ball).isClosed).inter ht).union isClosed_closedBall
    have hY : IsClosed ((O \ ball w δ) ∩ t') :=
      ((hO.isCompact.diff isOpen_ball).isClosed).inter ht'
    have hOc := isPreconnected_closed_iff.1 hO.isConnected.isPreconnected _ _ hX hY
    have h1 : O ⊆ (O \ ball w δ) ∩ t ∪ closedBall w δ ∪ (O \ ball w δ) ∩ t' := by
      intro x hx
      by_cases hxb : x ∈ ball w δ
      · exact Or.inl (Or.inr (ball_subset_closedBall hxb))
      · rcases hcov ⟨hx, hxb⟩ with h | h
        · exact Or.inl (Or.inl ⟨⟨hx, hxb⟩, h⟩)
        · exact Or.inr ⟨⟨hx, hxb⟩, h⟩
    obtain ⟨y, hy⟩ := hsne
    obtain ⟨x, -, hxX, hxY⟩ := hOc h1
      ⟨y, hsub (sphere_subset_closedBall hy), Or.inr (sphere_subset_closedBall hy)⟩
      (hne'.mono (subset_inter (inter_subset_left.trans sdiff_subset) Subset.rfl))
    apply hemp
    rcases hxX with h | h
    · exact ⟨x, hxY.1, h.2, hxY.2⟩
    · have hxs : x ∈ sphere w δ := by
        have h1 := mem_closedBall.1 h
        have h2 : ¬ dist x w < δ := hxY.1.2
        exact mem_sphere.2 (le_antisymm h1 (not_lt.1 h2))
      exact ⟨x, hxY.1, hst hxs, hxY.2⟩
  intro t t' ht ht' hcov hne hne'
  by_contra hemp
  have hdisj : sphere w δ ∩ (t ∩ t') = ∅ := by
    rw [← subset_empty_iff]
    exact fun x hx ↦ hemp ⟨x, hsph hx.1, hx.2⟩
  have hor : sphere w δ ⊆ t ∨ sphere w δ ⊆ t' := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨a, ha, hat⟩, b, hb, hbt⟩ := h
    have hcov' := hsph.trans hcov
    have := isPreconnected_closed_iff.1 hsc t t' ht ht' hcov'
      ⟨b, hb, (hcov' hb).resolve_right hbt⟩ ⟨a, ha, (hcov' ha).resolve_left hat⟩
    rw [hdisj] at this
    exact not_nonempty_empty this
  rcases hor with h | h
  · exact hemp (key t t' ht ht' hcov hne' h)
  · rw [union_comm] at hcov
    have := key t' t ht' ht hcov hne h
    rw [inter_comm t' t] at this
    exact hemp this

/-- Step 1 of Goluzin's theorem: the polynomial part of `∏ (F - a) / (z F')²`. -/
private lemma exists_goluzin_polynomial {E : Finset ℂ} (hE : 2 ≤ E.card) {F : ℂ → ℂ} {c : ℂ}
    (hF : IsExteriorMap F c) :
    ∃ (P : ℂ[X]) (R : ℂ → ℂ), P.Monic ∧ P.natDegree = E.card - 2 ∧
      DifferentiableOn ℂ R (ball 0 1) ∧ R 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0},
        ∏ a ∈ E, (F z - a) = (P.eval (F z) + R z) * (z * deriv F z) ^ 2 := by
  obtain ⟨hc, h, hh, hFh⟩ := hF.hasSimplePole
  set n := E.card - 2
  have hm : E.card = n + 2 := by omega
  -- `z F' z = (-c + z² h' z) / z`
  have hzF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, z * deriv F z = (-c + z ^ 2 * deriv h z) / z := by
    intro z hz
    have hz0 : z ≠ 0 := by simpa using hz.2
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hhd : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hz.1)
    have hder : HasDerivAt F (c * -(z ^ 2)⁻¹ + deriv h z) z := by
      have h1 : HasDerivAt (fun y ↦ c * y⁻¹ + h y) (c * -(z ^ 2)⁻¹ + deriv h z) z :=
        ((hasDerivAt_inv hz0).const_mul c).add hhd.hasDerivAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with y hy
      rw [hFh y hy, div_eq_mul_inv]
    rw [hder.deriv]
    field_simp
  have hden : ∀ z ∈ ball (0 : ℂ) 1, -c + z ^ 2 * deriv h z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · simpa [hz0] using hc
    have hz' : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz, by simpa using hz0⟩
    have h1 : z * deriv F z ≠ 0 := mul_ne_zero hz0 (hF.deriv_ne_zero hz')
    rw [hzF z hz'] at h1
    exact (div_ne_zero_iff.1 h1).1
  set g : ℂ → ℂ := fun z ↦ (∏ a ∈ E, (c + z * (h z - a))) / (-c + z ^ 2 * deriv h z) ^ 2 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
    refine DifferentiableOn.div ?_ ?_ fun z hz ↦ pow_ne_zero 2 (hden z hz)
    · exact DifferentiableOn.fun_finsetProd fun a _ ↦
        (differentiableOn_const c).add (differentiableOn_id.mul (hh.sub_const a))
    · exact ((differentiableOn_const (-c)).add ((differentiableOn_id.pow 2).mul hh')).pow 2
  have hg0 : g 0 = c ^ n := by
    simp only [hg, zero_mul, add_zero, Finset.prod_const, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_sq]
    rw [hm, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)]
  obtain ⟨P, R, hPdeg, hPco, hR, hR0, heq⟩ := hF.exists_polynomial_sub n hgd
  have hco : P.coeff n = 1 := by rw [hPco, hg0, div_self (pow_ne_zero n hc)]
  refine ⟨P, R, Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hPdeg hco,
    le_antisymm hPdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hco]; exact one_ne_zero)),
    hR, hR0, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := by simpa using hz.2
  have hprod : ∏ a ∈ E, (F z - a) = (∏ a ∈ E, (c + z * (h z - a))) / z ^ (n + 2) := by
    rw [← hm, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hFh z hz]
    field_simp
    ring
  rw [← heq z hz, hzF z hz, hprod, hg]
  have := hden z hz.1
  field_simp
  ring

/-- **Goluzin's theorem**: the differential equation for the exterior map of an extremal continuum.
-/
theorem IsExtremalContinuum.exists_isGoluzinMap {E : Finset ℂ} (hE : 2 ≤ E.card) {K : Set ℂ}
    (hK : IsExtremalContinuum E K) {F : ℂ → ℂ} {c : ℂ} (hF : IsExteriorMap F c)
    (hFK : omitted F = TauCeti.filledHull K) :
    ∃ P : ℂ[X], IsGoluzinMap E P F c ∧ K = omitted F := by
  obtain ⟨P, R, hPm, hPdeg, hR, hR0, heq⟩ := exists_goluzin_polynomial hE hF
  have hKO : K ⊆ omitted F := hFK ▸ TauCeti.subset_filledHull
  have hEO : (E : Set ℂ) ⊆ omitted F := hK.subset.trans hKO
  have hcap : logCapacity K = ‖c‖ := by
    rw [← logCapacity_filledHull hK.isContinuum.isCompact hK.isContinuum.isConnected.nonempty,
      ← hFK, hF.logCapacity_omitted]
  have hmin : ∀ K', IsContinuum K' → (E : Set ℂ) ⊆ K' → ‖c‖ ≤ logCapacity K' :=
    fun K' hK' hE' ↦ hcap ▸ hK.logCapacity_le K' hK' hE'
  set A : ℂ → ℂ := fun w ↦ ∏ a ∈ E, (w - a)
  have hAd : Differentiable ℂ A :=
    Differentiable.fun_finsetProd fun a _ ↦ differentiable_id.sub_const a
  have hρ : ∀ w : ℂ, DifferentiableOn ℂ (fun x ↦ A x / (x - w)) {w}ᶜ := fun w ↦
    hAd.differentiableOn.div (differentiableOn_id.sub_const w) fun x hx ↦
      sub_ne_zero.2 (by simpa using hx)
  have hρE : ∀ w : ℂ, ∀ a ∈ (E : Set ℂ), A a / (a - w) = 0 := by
    intro w a ha
    have : A a = 0 := Finset.prod_eq_zero (Finset.mem_coe.1 ha) (sub_self a)
    rw [this, zero_div]
  -- the integrand of the variation
  have hint : ∀ (w : ℂ) (z : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} →
      A (F z) / (F z - w) / (z ^ 2 * deriv F z) =
        (P.eval (F z) + R z) * deriv F z / (F z - w) := by
    intro w z hz
    have hz0 : z ≠ 0 := by simpa using hz.2
    have hd := hF.deriv_ne_zero hz
    have : A (F z) = (P.eval (F z) + R z) * (z * deriv F z) ^ 2 := heq z hz
    rw [this]
    field_simp
  have hsph : ∀ t : ℝ, 0 < t → t < 1 → sphere (0 : ℂ) t ⊆ ball (0 : ℂ) 1 \ {0} := by
    intro t ht0 ht1 z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨by rw [mem_ball_zero_iff, hz]; exact ht1, ?_⟩
    rw [mem_singleton_iff, ← norm_eq_zero, hz]
    exact ht0.ne'
  -- `R` vanishes identically in the punctured disc
  have hRz : ∀ z₀ ∈ ball (0 : ℂ) 1 \ {0}, R z₀ = 0 := by
    intro z₀ hz₀
    have hz₀0 : z₀ ≠ 0 := by simpa using hz₀.2
    have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀.1
    have hw : F z₀ ∉ omitted F := fun h ↦ h (mem_image_of_mem F hz₀)
    have hv := circleIntegral_eq_zero_of_extremal hK.isContinuum hK.subset hF hFK hmin
      (N := {F z₀}ᶜ) isOpen_compl_singleton
      (fun x hx h ↦ hw (by rw [mem_singleton_iff] at h; exact h ▸ hKO hx)) (hρ (F z₀))
      (hρE (F z₀))
    obtain ⟨t, ht0, ht⟩ := (hv.and (Ioo_mem_nhdsLT hz₀1)).exists
    have htpos : 0 < t := (norm_nonneg z₀).trans_lt ht.1
    rw [circleIntegral.integral_congr htpos.le fun z hz ↦ hint (F z₀) z (hsph t htpos ht.2 hz),
      hF.circleIntegral_div_sub_apply hz₀0 P hR ht, hR0, sub_zero] at ht0
    exact (mul_eq_zero.1 ht0).resolve_left Complex.two_pi_I_ne_zero
  have hode : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      ∏ a ∈ E, (F z - a) = P.eval (F z) * (z * deriv F z) ^ 2 := fun z hz ↦ by
    rw [heq z hz, hRz z hz, add_zero]
  -- the omitted set has no interior points
  have hOc : IsContinuum (omitted F) := hF.isContinuum_omitted
  have hinterior : interior (omitted F) = ∅ := by
    by_contra hne
    have hzero : ∀ w ∈ interior (omitted F) \ (E : Set ℂ), P.IsRoot w := by
      intro w hw
      obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_closedBall.mem_iff.1
        ((isOpen_interior.sdiff E.finite_toSet.isClosed).mem_nhds hw)
      have hsubO : closedBall w δ ⊆ omitted F := fun x hx ↦ interior_subset (hδsub hx).1
      set K₁ := omitted F \ ball w δ
      have hK₁c : IsContinuum K₁ := isContinuum_sdiff_ball hOc hδ hsubO
      have hEK₁ : (E : Set ℂ) ⊆ K₁ := fun a ha ↦
        ⟨hEO ha, fun hab ↦ (hδsub (ball_subset_closedBall hab)).2 ha⟩
      have hhull : omitted F = TauCeti.filledHull K₁ := by
        refine Subset.antisymm (fun x hx ↦ ?_) ?_
        · by_cases hxb : x ∈ ball w δ
          · refine TauCeti.subset_filledHull_of_frontier_subset (S := closedBall w δ)
              isBounded_closedBall (fun y hy ↦ ?_) (ball_subset_closedBall hxb)
            rw [frontier_closedBall w hδ.ne'] at hy
            refine ⟨hsubO (sphere_subset_closedBall hy), ?_⟩
            rw [mem_ball, mem_sphere.1 hy]
            exact lt_irrefl δ
          · exact TauCeti.subset_filledHull ⟨hx, hxb⟩
        · calc TauCeti.filledHull K₁ ⊆ TauCeti.filledHull (omitted F) :=
                TauCeti.filledHull_mono sdiff_subset
            _ = omitted F := hF.filledHull_omitted
      have hwK₁ : w ∉ K₁ := fun h ↦ h.2 (mem_ball_self hδ)
      have hv := circleIntegral_eq_zero_of_extremal hK₁c hEK₁ hF hhull hmin
        (N := {w}ᶜ) isOpen_compl_singleton
        (fun x hx h ↦ hwK₁ (by rw [mem_singleton_iff] at h; exact h ▸ hx)) (hρ w) (hρE w)
      obtain ⟨t, ht0, ht⟩ := (hv.and (Ioo_mem_nhdsLT one_pos)).exists
      have hwO : w ∈ omitted F := hsubO (mem_closedBall_self hδ.le)
      have hcongr : EqOn (fun z ↦ A (F z) / (F z - w) / (z ^ 2 * deriv F z))
          (fun z ↦ (P.eval (F z) + (fun _ ↦ 0) z) * deriv F z / (F z - w)) (sphere 0 t) := by
        intro z hz
        have hz' := hsph t ht.1 ht.2 hz
        simp only [hint w z hz', hRz z hz']
      rw [circleIntegral.integral_congr ht.1.le hcongr,
        hF.circleIntegral_div_sub hwO P (differentiableOn_const 0) ht, add_zero,
        neg_eq_zero] at ht0
      exact (mul_eq_zero.1 ht0).resolve_left Complex.two_pi_I_ne_zero
    have hinf : (interior (omitted F) \ (E : Set ℂ)).Infinite := by
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.1 hne
      exact (infinite_of_mem_nhds x (isOpen_interior.mem_nhds hx)).sdiff E.finite_toSet
    exact hPm.ne_zero (Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hzero))
  refine ⟨P, ⟨hF, hE, hPm, hPdeg, hEO, hode, hinterior⟩, Subset.antisymm hKO ?_⟩
  have hfr : frontier (omitted F) ⊆ K := hFK ▸ frontier_filledHull_subset hK.isContinuum
  rw [hOc.isCompact.isClosed.frontier_eq, hinterior, sdiff_empty] at hfr
  exact hfr


end PolyaTchebotarev

/-!
## Implementation notes

The proof follows `blueprint/M11_Goluzin.md`. The function `z ^ (m - 2) * Q z` of step 1 is written
directly as `∏ (c + z (h z - a)) / (-c + z² h' z)²`, where `F z = c / z + h z`, so no removable
singularity has to be treated.
-/
