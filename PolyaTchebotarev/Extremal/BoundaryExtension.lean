/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Goluzin

/-!
# Continuity up to the circle

A solution `F` of Goluzin's differential equation extends continuously to the punctured closed
disc, and the circle is mapped onto the omitted set (used in Theorem 1.2 of J. Ortega-Cerdà and
B. Pridhnani, *The Pólya–Tchebotaröv problem*).

Away from the preimages of the zeros of `P` the derivative `F'` is bounded near the circle. A
projection argument, applied to the real and imaginary parts of `F` on a segment `[z, z']`, gives
`‖F z' - F z‖ ≤ 4 η #roots + 2 C ‖z' - z‖`. Hence `F` has a limit at each point of the circle (by
the Cauchy criterion), and `extendFrom` gives the extension.

See `blueprint/M12_BoundaryExtension.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A real function on `[0, 1]` which, outside the windows `[s - η, s + η]`, `s ∈ T`, has a
derivative bounded by `L`, moves by at most `2 η #T + L` between `0` and `1`. -/
private lemma abs_sub_le_of_deriv_le_of_windows {u u' : ℝ → ℝ} {S : Set ℝ} (T : Multiset ℝ)
    {η L : ℝ} (hη : 0 ≤ η) (hL : 0 ≤ L) (hu : ContinuousOn u (Icc 0 1)) (hS : MeasurableSet S)
    (hS01 : S ⊆ Ioo 0 1) (hder : ∀ t ∈ S, HasDerivAt u (u' t) t) (hbound : ∀ t ∈ S, |u' t| ≤ L)
    (hout : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ S → ∃ s ∈ T, |u t - s| ≤ η) :
    |u 1 - u 0| ≤ 2 * η * Multiset.card T + L := by
  have hcover : uIcc (u 0) (u 1) ⊆
      u '' S ∪ (⋃ s ∈ T.toFinset, Icc (s - η) (s + η)) ∪ {u 0, u 1} := by
    intro y hy
    rw [← uIcc_of_le (zero_le_one' ℝ)] at hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hu hy
    rw [uIcc_of_le (zero_le_one' ℝ)] at ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact Or.inr (Or.inl (by rw [← h0]))
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact Or.inr (Or.inr (by rw [h1, mem_singleton_iff]))
    by_cases htS : t ∈ S
    · exact Or.inl (Or.inl (mem_image_of_mem u htS))
    obtain ⟨s, hs, hst⟩ := hout t ⟨h0, h1⟩ htS
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨s, Multiset.mem_toFinset.2 hs, ?_⟩))
    rw [abs_le] at hst
    exact ⟨by linarith [hst.1], by linarith [hst.2]⟩
  have h1 : volume (u '' S) ≤ ENNReal.ofReal L := by
    refine (addHaar_image_le_lintegral_abs_det_fderiv volume hS
      (f' := fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (u' t))
      fun t ht ↦ (hder t ht).hasFDerivAt.hasFDerivWithinAt).trans ?_
    calc ∫⁻ t in S, ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (u' t)).det|
        ≤ ∫⁻ _ in S, ENNReal.ofReal L := by
          refine setLIntegral_mono' hS fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          rw [ContinuousLinearMap.det_toSpanSingleton]
          exact hbound t ht
      _ = ENNReal.ofReal L * volume S := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal L * volume (Ioo (0 : ℝ) 1) := by gcongr
      _ = ENNReal.ofReal L := by simp
  have h2 : volume (⋃ s ∈ T.toFinset, Icc (s - η) (s + η)) ≤
      ENNReal.ofReal (2 * η * Multiset.card T) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have : ∀ s : ℝ, volume (Icc (s - η) (s + η)) = ENNReal.ofReal (2 * η) := fun s ↦ by
      rw [Real.volume_Icc]
      ring_nf
    simp only [this, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (2 * η), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
    exact T.toFinset_card_le
  have h3 : volume (uIcc (u 0) (u 1)) ≤ ENNReal.ofReal (2 * η * Multiset.card T + L) := by
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
    have h0 : volume ({u 0, u 1} : Set ℝ) = 0 := (toFinite _).measure_zero _
    rw [h0, add_zero]
    refine (measure_union_le _ _).trans ?_
    rw [add_comm, ENNReal.ofReal_add (by positivity) hL]
    exact add_le_add h2 h1
  rw [Real.volume_interval] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

/-- A holomorphic function whose derivative is bounded at the points of the segment where the
function is far from the points of `B` almost satisfies a Lipschitz estimate on this segment. -/
private lemma norm_sub_le_of_deriv_le_of_discs {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hF : DifferentiableOn ℂ F D) (B : Multiset ℂ) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    {z z' : ℂ} (hseg : segment ℝ z z' ⊆ D)
    (hbound : ∀ w ∈ segment ℝ z z', (∀ b ∈ B, η < ‖F w - b‖) → ‖deriv F w‖ ≤ C) :
    ‖F z' - F z‖ ≤ 4 * η * Multiset.card B + 2 * (C * ‖z' - z‖) := by
  set γ : ℝ → ℂ := fun t ↦ z + t • (z' - z) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ z z' := fun t ht ↦ by
    rw [segment_eq_image']
    exact mem_image_of_mem _ ht
  have hFγ : ContinuousOn (fun t ↦ F (γ t)) (Icc 0 1) :=
    hF.continuousOn.comp hγc.continuousOn fun t ht ↦ hseg (hγseg t ht)
  set S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | ∀ b ∈ B, η < ‖F (γ t) - b‖} with hSdef
  have hSopen : IsOpen S := by
    have : S = Ioo (0 : ℝ) 1 ∩ ⋂ b ∈ B.toFinset,
        (Ioo (0 : ℝ) 1 ∩ (fun t ↦ ‖F (γ t) - b‖) ⁻¹' Ioi η) := by
      ext t
      simp only [hSdef, mem_ofPred_eq, mem_inter_iff, mem_iInter, Multiset.mem_toFinset,
        mem_preimage, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.1, fun b hb ↦ ⟨h.1, h.2 b hb⟩⟩, fun h ↦ ⟨h.1, fun b hb ↦ (h.2 b hb).2⟩⟩
    rw [this]
    refine isOpen_Ioo.inter (isOpen_biInter_finset fun b _ ↦ ?_)
    exact (((hFγ.mono Ioo_subset_Icc_self).sub continuousOn_const).norm).isOpen_inter_preimage
      isOpen_Ioo isOpen_Ioi
  have hder : ∀ t ∈ S, HasDerivAt (fun t ↦ F (γ t)) (deriv F (γ t) * (z' - z)) t := by
    intro t ht
    have hmem : γ t ∈ D := hseg (hγseg t (Ioo_subset_Icc_self ht.1))
    have hγd : HasDerivAt γ (z' - z) t := by
      have := ((hasDerivAt_id t).smul_const (z' - z)).const_add z
      rwa [one_smul] at this
    exact (hF.differentiableAt (hD.mem_nhds hmem)).hasDerivAt.comp t hγd
  have hnorm : ∀ t ∈ S, ‖deriv F (γ t) * (z' - z)‖ ≤ C * ‖z' - z‖ := fun t ht ↦ by
    rw [norm_mul]
    gcongr
    exact hbound _ (hγseg t (Ioo_subset_Icc_self ht.1)) ht.2
  -- the estimate for a real linear coordinate of norm at most one
  have key : ∀ ℓ : ℂ →L[ℝ] ℝ, (∀ w, |ℓ w| ≤ ‖w‖) →
      |ℓ (F z') - ℓ (F z)| ≤ 2 * η * Multiset.card B + C * ‖z' - z‖ := by
    intro ℓ hℓ
    have h := abs_sub_le_of_deriv_le_of_windows (u := fun t ↦ ℓ (F (γ t)))
      (u' := fun t ↦ ℓ (deriv F (γ t) * (z' - z))) (S := S) (B.map ℓ) (L := C * ‖z' - z‖) hη
      (by positivity) (ℓ.continuous.comp_continuousOn hFγ) hSopen.measurableSet (fun t ht ↦ ht.1)
      (fun t ht ↦ ℓ.hasFDerivAt.comp_hasDerivAt t (hder t ht))
      (fun t ht ↦ (hℓ _).trans (hnorm t ht)) fun t ht htS ↦ by
        have : ¬ ∀ b ∈ B, η < ‖F (γ t) - b‖ := fun h ↦ htS ⟨ht, h⟩
        push Not at this
        obtain ⟨b, hb, hle⟩ := this
        refine ⟨ℓ b, Multiset.mem_map_of_mem ℓ hb, ?_⟩
        rw [← map_sub]
        exact (hℓ _).trans hle
    simpa [hγ] using h
  have hre := key Complex.reCLM fun w ↦ Complex.abs_re_le_norm w
  have him := key Complex.imCLM fun w ↦ Complex.abs_im_le_norm w
  have h := Complex.norm_le_abs_re_add_abs_im (F z' - F z)
  rw [Complex.sub_re, Complex.sub_im] at h
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  linarith

namespace IsGoluzinMap

variable {E : Finset ℂ} {P : ℂ[X]} {F G : ℂ → ℂ} {c : ℂ}

/-- Goluzin's differential equation only depends on the values of `F` on the punctured disc. -/
theorem congr (h : IsGoluzinMap E P F c) (hG : EqOn G F (ball 0 1 \ {0})) :
    IsGoluzinMap E P G c := by
  have homit : omitted G = omitted F := by rw [omitted, omitted, hG.image_eq]
  obtain ⟨hc, k, hk, hFk⟩ := h.hasSimplePole
  refine ⟨⟨⟨hc, k, hk, fun z hz ↦ (hG hz).trans (hFk z hz)⟩, h.injOn.congr hG.symm⟩,
    h.two_le, h.monic, h.natDegree, homit ▸ h.subset, fun z hz ↦ ?_, homit ▸ h.interior_eq⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hd : deriv G z = deriv F z := (hG.eventuallyEq_of_mem (hopen.mem_nhds hz)).deriv_eq
  rw [hG hz, hd]
  exact h.ode z hz

/-- A solution of the differential equation is bounded near the circle. -/
private lemma exists_norm_le (h : IsGoluzinMap E P F c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 / 4 ≤ ‖z‖ → ‖z‖ < 1 → ‖F z‖ ≤ M := by
  have hF := h.toIsExteriorMap
  have hfr : IsCompact (frontier (omitted F)) :=
    hF.isContinuum_omitted.isCompact.of_isClosed_subset isClosed_frontier
      hF.isContinuum_omitted.isCompact.isClosed.frontier_subset
  obtain ⟨R, hR⟩ := hfr.isBounded.subset_ball 0
  obtain ⟨r, hr, hrF⟩ := hF.exists_forall_mem isOpen_ball hR
  have hK : IsCompact (closedBall (0 : ℂ) r \ ball 0 (1 / 4)) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hKsub : closedBall (0 : ℂ) r \ ball 0 (1 / 4) ⊆ ball 0 1 \ {0} := by
    intro z hz
    refine ⟨closedBall_subset_ball hr.2 hz.1, fun h0 ↦ hz.2 ?_⟩
    rw [mem_singleton_iff] at h0
    simp [h0]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hF.differentiableOn.continuousOn.mono hKsub)
  refine ⟨max (max M R) 0, le_max_right _ _, fun z h1 h2 ↦ ?_⟩
  by_cases hz : ‖z‖ ≤ r
  · refine (hM z ⟨mem_closedBall_zero_iff.2 hz, ?_⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _))
    rw [mem_ball_zero_iff]
    exact not_lt.2 h1
  · have := hrF z (not_le.1 hz) h2
    rw [mem_ball_zero_iff] at this
    exact this.le.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The derivative of a solution of the differential equation is bounded near the circle, away
from the preimages of the zeros of `P`. -/
private lemma exists_norm_deriv_le (h : IsGoluzinMap E P F c) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 / 4 < ‖z‖ → ‖z‖ < 1 → (∀ b ∈ P.roots, η < ‖F z - b‖) →
      ‖deriv F z‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := h.exists_norm_le
  set A := ∏ a ∈ E, (M + ‖a‖)
  set l := Multiset.card P.roots
  have : 0 ≤ A := Finset.prod_nonneg fun a _ ↦ by positivity
  refine ⟨√(16 * A / η ^ l), Real.sqrt_nonneg _, fun z h1 h2 hb ↦ Real.le_sqrt_of_sq_le ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at h1
  have hz : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h2, by simpa using hz0⟩
  have hP : η ^ l ≤ ‖P.eval (F z)‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic h.monic]
    change _ ≤ normHom (P.roots.map fun b ↦ F z - b).prod
    rw [map_multiset_prod, Multiset.map_map]
    have := Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ ↦ η) (fun b ↦ ‖F z - b‖)
      (fun _ _ ↦ hη.le) fun b hb' ↦ (hb b hb').le
    simpa using this
  have hAz : ‖∏ a ∈ E, (F z - a)‖ ≤ A := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun a _ ↦ norm_nonneg _) fun a _ ↦ ?_
    exact (norm_sub_le _ _).trans (add_le_add (hM z h1.le h2) le_rfl)
  have h3 : η ^ l * (‖z‖ * ‖deriv F z‖) ^ 2 ≤ A := by
    rw [h.ode z hz, norm_mul, norm_pow, norm_mul] at hAz
    exact le_trans (mul_le_mul_of_nonneg_right hP (by positivity)) hAz
  have h4 : η ^ l * (1 / 4 * ‖deriv F z‖) ^ 2 ≤ A :=
    le_trans (by gcongr) h3
  rw [le_div_iff₀ (pow_pos hη l)]
  linarith

/-- `F` has a limit at each point of the circle, from inside the punctured disc. -/
private lemma exists_tendsto_of_norm_eq_one (h : IsGoluzinMap E P F c) {x : ℂ}
    (hcl : x ∈ closure (ball (0 : ℂ) 1 \ {0})) (hx1 : ‖x‖ = 1) :
    ∃ y, Tendsto F (𝓝[ball (0 : ℂ) 1 \ {0}] x) (𝓝 y) := by
  set A := ball (0 : ℂ) 1 \ {0}
  have hAopen : IsOpen A := isOpen_ball.sdiff isClosed_singleton
  have : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε ↦ ?_⟩)
  set l := Multiset.card P.roots
  set η := ε / (8 * (l + 1))
  have hη : 0 < η := by positivity
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_deriv_le hη
  set κ := min (1 / 16) (ε / (4 * (C + 1)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  refine ⟨F '' (A ∩ ball x (κ / 2)), image_mem_map (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hκ)))), ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  have hzz : ‖z' - z‖ < κ := by
    rw [← dist_eq_norm]
    have h1 := mem_ball.1 hz.2
    have h2 := mem_ball.1 hz'.2
    linarith [dist_triangle_right z' z x]
  have hκ16 : κ ≤ 1 / 16 := min_le_left _ _
  have hlow : ∀ w ∈ segment ℝ z z', 1 / 4 < ‖w‖ ∧ ‖w‖ < 1 := by
    intro w hw
    refine ⟨?_, mem_ball_zero_iff.1 ((convex_ball _ _).segment_subset hz.1.1 hz'.1.1 hw)⟩
    have hwz : ‖w - z‖ ≤ κ := by
      have := (convex_closedBall z ‖z' - z‖).segment_subset
        (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm]) hw
      rw [mem_closedBall, dist_eq_norm] at this
      exact this.trans hzz.le
    have hzx : ‖x - z‖ ≤ κ / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact (mem_ball.1 hz.2).le
    linarith [norm_sub_norm_le x z, norm_sub_norm_le z w, norm_sub_rev w z]
  have hseg : segment ℝ z z' ⊆ A := by
    intro w hw
    refine ⟨mem_ball_zero_iff.2 (hlow w hw).2, fun h0 ↦ ?_⟩
    rw [mem_singleton_iff] at h0
    have := (hlow w hw).1
    norm_num [h0] at this
  have hest := norm_sub_le_of_deriv_le_of_discs hAopen h.toIsExteriorMap.differentiableOn
    P.roots hη.le hC0 hseg fun w hw hb ↦ hC w (hlow w hw).1 (hlow w hw).2 hb
  rw [dist_comm, dist_eq_norm]
  have h1 : 4 * η * l ≤ ε / 2 := by
    have h8 : η * (8 * (l + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have h2 : 2 * (C * ‖z' - z‖) < ε / 2 := by
    have h3 : ‖z' - z‖ * (4 * (C + 1)) < ε :=
      (lt_div_iff₀ (by positivity)).1 (hzz.trans_le (min_le_right _ _))
    rcases eq_or_lt_of_le (norm_nonneg (z' - z)) with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith
  linarith

/-- A solution of Goluzin's differential equation extends continuously to the punctured closed
disc. -/
theorem exists_continuousOn (h : IsGoluzinMap E P F c) :
    ∃ G, EqOn G F (ball 0 1 \ {0}) ∧ ContinuousOn G (closedBall 0 1 \ {0}) := by
  set A := ball (0 : ℂ) 1 \ {0}
  have hFc : ContinuousOn F A := h.toIsExteriorMap.differentiableOn.continuousOn
  have hsub : closedBall (0 : ℂ) 1 \ {0} ⊆ closure A := by
    intro x hx
    have h1 : x ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact hx.1
    have h2 := (isOpen_compl_singleton (x := (0 : ℂ))).inter_closure ⟨hx.2, h1⟩
    rwa [inter_comm, ← sdiff_eq] at h2
  have hlim : ∀ x ∈ closedBall (0 : ℂ) 1 \ {0}, ∃ y, Tendsto F (𝓝[A] x) (𝓝 y) := by
    intro x hx
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hx.1) with hx1 | hx1
    swap
    · exact ⟨F x, hFc x ⟨mem_ball_zero_iff.2 hx1, hx.2⟩⟩
    exact h.exists_tendsto_of_norm_eq_one (hsub hx) hx1
  exact ⟨extendFrom A F, extendFrom_extends hFc, continuousOn_extendFrom hsub hlim⟩

/-- A solution of Goluzin's differential equation which is continuous up to the circle maps the
circle onto the omitted set. -/
theorem image_sphere (h : IsGoluzinMap E P F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) : F '' sphere 0 1 = omitted F :=
  h.toIsExteriorMap.image_sphere hcont h.interior_eq

end IsGoluzinMap

end PolyaTchebotarev
