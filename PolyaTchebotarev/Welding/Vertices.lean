/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Crossing
public import PolyaTchebotarev.Welding.Projection
public import PolyaTchebotarev.Welding.Energy
public import PolyaTchebotarev.Welding.Crosscut

/-!
# Continuity at the cut points

For every nested partition `P` there is a function with a simple pole of residue `1` at the origin,
continuous on the closed disc without the origin and even with respect to the involution of `P`
(`exists_isGluedMap`). This is the existence part of Theorem 2.3 of the paper, before injectivity.

The solution of the linear problem gives the function inside the disc and its continuations across
the open intervals. It extends continuously to the cut points by a length-area argument: there are
arbitrarily small crosscuts around the nodes with short images, the frontier of the image of the
half rings around the nodes is covered by the images of their crosscuts, and the projection lemma
bounds the diameter of the images of the half rings. The function is first built on the closed disc
without the origin and the nodes (`gluedDomain`) and then extended to the nodes with `extendFrom`.

The tools are in `Welding/Projection.lean`, `Welding/Energy.lean` and `Welding/Crosscut.lean`.

See `blueprint/M04_Vertices.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `F` has a simple pole at the origin, is continuous up to the circle and even with respect to the
involution of `P`. (An exterior welding before one knows that it is injective.) -/
structure IsGluedMap {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (c : ℂ) : Prop where
  hasSimplePole : HasSimplePole F c
  continuousOn : ContinuousOn F (closedBall 0 1 \ {0})
  glue : ∀ k, ∀ θ ∈ P.arc k, F (cis (P.refl k θ)) = F (cis θ)

/-! ### Geometry of the circle -/

/-- An arc without the point `β` stays away from `β` at least as much as its end points do. -/
private lemma min_le_norm_cis_sub {a b β t : ℝ} (hb : b < β) (ha : β < a + 2 * π)
    (ht : t ∈ Icc a b) : min ‖cis a - cis β‖ ‖cis b - cis β‖ ≤ ‖cis t - cis β‖ := by
  have key : ∀ u ∈ Icc a b, ‖cis u - cis β‖ = 2 * Real.sin ((β - u) / 2) := by
    intro u hu
    have h1 : cis u - cis β = -(cis u * (cis (β - u) - 1)) := by
      have : cis u * cis (β - u) = cis β := by
        rw [← cis_add]
        congr 1
        ring
      linear_combination this
    have h2 : cis (β - u) = cexp (I * (β - u : ℝ)) := by
      unfold cis
      rw [mul_comm]
    have h3 : 0 ≤ Real.sin ((β - u) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.1])
    rw [h1, norm_neg, norm_mul, norm_cis, one_mul, h2, norm_exp_I_mul_ofReal_sub_one,
      Real.norm_of_nonneg (by positivity)]
  have hab : a ≤ b := ht.1.trans ht.2
  rw [key a (left_mem_Icc.2 hab), key b (right_mem_Icc.2 hab), key t ht]
  have hmem : ∀ u ∈ Icc a b, (β - u) / 2 ∈ Icc 0 π := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    (hmem b (right_mem_Icc.2 hab)) (hmem a (left_mem_Icc.2 hab))
    (show (β - t) / 2 ∈ Icc ((β - b) / 2) ((β - a) / 2) from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rcases min_le_iff.1 this with h | h
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- A node close to a point of an open interval, closer than half the distances between the nodes,
is an end point of that interval. -/
private lemma node_eq_endpoint {n : ℕ} (P : NestedPartition n) {ρ₀ : ℝ}
    (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖) {j k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) (h : ‖cis θ - P.node j‖ < ρ₀) :
    P.node j = cis (P.cut k.castSucc) ∨ P.node j = cis (P.cut k.succ) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hna, hnb⟩ := hcon
  set α := P.cut k.castSucc
  set β := toIocMod Real.two_pi_pos α (P.cut j.castSucc)
  have hβmem : β ∈ Ioc α (α + 2 * π) := toIocMod_mem_Ioc _ _ _
  have hcis : cis β = P.node j := by
    exact cis_toIocMod _ _
  have hlt : β < α + 2 * π := by
    refine lt_of_le_of_ne hβmem.2 fun h' ↦ hna ?_
    rw [← hcis, h', cis_add_two_pi]
  have hgt : P.cut k.succ < β := by
    refine lt_of_le_of_ne (not_lt.1 fun h' ↦ ?_) fun h' ↦ hnb (by rw [← hcis, ← h'])
    exact P.node_ne_cis j (show β ∈ P.arc k from ⟨hβmem.1, h'⟩) hcis.symm
  have hmin := min_le_norm_cis_sub hgt hlt (Ioo_subset_Icc_self hθ)
  rw [hcis] at hmin
  have h1 : 2 * ρ₀ < ‖cis α - P.node j‖ := by
    refine hsep k j fun h' ↦ hna ?_
    rw [← h']
    rfl
  have h2 : 2 * ρ₀ < ‖cis (P.cut k.succ) - P.node j‖ := by
    obtain ⟨m, hm⟩ := P.exists_node_eq_cut k.succ
    rw [← hm]
    refine hsep m j fun h' ↦ hnb ?_
    rw [← h', hm]
  have hρ0 : 0 < ρ₀ := (norm_nonneg _).trans_lt h
  have := lt_min h1 h2
  linarith

/-- The reflection `z ↦ e^{is_k} / z` sends an end point of the interval `k` to a node. -/
private lemma exists_node_eq_div {n : ℕ} (P : NestedPartition n) {j k : Fin (2 * n)}
    (h : P.node j = cis (P.cut k.castSucc) ∨ P.node j = cis (P.cut k.succ)) :
    ∃ i, P.node i = cis (P.cut k.castSucc + P.cut (P.pair k).succ) / P.node j := by
  rcases h with h | h
  · obtain ⟨i, hi⟩ := P.exists_node_eq_cut (P.pair k).succ
    refine ⟨i, ?_⟩
    rw [hi, h, ← cis_sub, add_sub_cancel_left]
  · refine ⟨P.pair k, ?_⟩
    rw [NestedPartition.node, h, ← cis_sub]
    congr 1
    have := P.length_eq k
    linarith

/-- The radius `ρ₀`. -/
private lemma exists_separation {n : ℕ} (P : NestedPartition n) :
    ∃ ρ₀ > (0 : ℝ), ρ₀ < 1 / 4 ∧ ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖ := by
  have h : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < 1 / 4 ∧ ∀ i j, i ≠ j → 2 * ρ < ‖P.node i - P.node j‖ := by
    refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))) ?_
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    have hpos : 0 < ‖P.node i - P.node j‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (P.node_injective.ne hij))
    have : ∀ᶠ ρ : ℝ in 𝓝 0, 2 * ρ < ‖P.node i - P.node j‖ := by
      refine (continuous_const_mul (2 : ℝ)).tendsto 0 |>.eventually_lt_const ?_
      simpa using hpos
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h _ ↦ h
  obtain ⟨ρ₀, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ρ₀, h2, h1⟩

/-- The points of the circle in the crossing domain of an interval are in that interval. -/
private lemma exists_cis_eq_of_mem {n : ℕ} (P : NestedPartition n) (k : Fin (2 * n)) {z : ℂ}
    (hz : z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ)) (hz1 : ‖z‖ = 1) :
    ∃ θ ∈ P.arc k, z = cis θ := by
  set θ := toIocMod Real.two_pi_pos (P.cut k.castSucc) z.arg
  have hθmem := toIocMod_mem_Ioc Real.two_pi_pos (P.cut k.castSucc) z.arg
  have hcis : cis θ = z := (cis_toIocMod _ _).trans (cis_arg hz1)
  exact ⟨θ, ⟨hθmem.1, not_le.1 fun h' ↦ hz.2 θ ⟨h', hθmem.2⟩ hcis.symm⟩, hcis.symm⟩

/-- A point of the closed disc which is not a node is in the open disc or in an arc. -/
private lemma exists_mem_crossingDomain {n : ℕ} (P : NestedPartition n) {z : ℂ} (hz1 : ‖z‖ ≤ 1)
    (hzn : ∀ j, z ≠ P.node j) :
    ‖z‖ < 1 ∨ ∃ k : Fin (2 * n),
      z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ) ∧ ‖z‖ = 1 := by
  refine hz1.lt_or_eq.imp_right fun h1 ↦ ?_
  rcases P.exists_eq_node_or_mem_arc h1 with ⟨k, hk⟩ | ⟨k, θ, hθ, rfl⟩
  · exact absurd hk (hzn k)
  · exact ⟨k, cis_mem_crossingDomain hθ, h1⟩

/-- The closed disc without the origin and the nodes of `P`. -/
private def gluedDomain {n : ℕ} (P : NestedPartition n) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ z ≠ 0 ∧ ∀ j, z ≠ P.node j}

/-! ### The continuations across the intervals -/

/-- The data given by the linear problem: `h` holomorphic in the disc, the continuation `G k` of
`1 / z + h z` across the interval `k`, and the function `F₁` on `gluedDomain P` that they define. -/
private structure IsContinuationData {n : ℕ} (P : NestedPartition n) (h F₁ : ℂ → ℂ)
    (G : Fin (2 * n) → ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ h (ball 0 1)
  analyticAt : ∀ k, ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), AnalyticAt ℂ (G k) z
  eq_inside : ∀ k, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, G k z = 1 / z + h z
  eq_outside : ∀ k z, 1 < ‖z‖ →
    G k z = 1 / (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z)
      + h (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z)
  eq_circle : ∀ k, ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), ‖z‖ = 1 → F₁ z = G k z
  eq_disc : ∀ z ∈ ball (0 : ℂ) 1, F₁ z = 1 / z + h z
  continuousOn : ContinuousOn F₁ (gluedDomain P)

variable {n : ℕ} {P : NestedPartition n} {h F₁ : ℂ → ℂ} {G : Fin (2 * n) → ℂ → ℂ}

/-- In the closed disc, `F₁` agrees with the continuation across the interval `k`. -/
private lemma IsContinuationData.eq_closed (H : IsContinuationData P h F₁ G) (k : Fin (2 * n))
    {z : ℂ} (hz : z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ)) (hz1 : ‖z‖ ≤ 1) :
    F₁ z = G k z := by
  rcases hz1.lt_or_eq with h1 | h1
  · have : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h1, hz.1⟩
    rw [H.eq_disc z this.1, H.eq_inside k z this]
  · exact H.eq_circle k z hz h1

/-- The continuations of the solution of the linear problem exist. -/
private lemma exists_isContinuationData (P : NestedPartition n) {w : ℝ → ℂ} {a : ℕ → ℂ} {B : ℝ}
    (hw : HasBoundaryCoeff w 1 a) (hB : ∀ m, ‖a m‖ ≤ B)
    (hglue : ∀ k, ∀ᵐ θ, θ ∈ P.arc k → w (P.refl k θ) = w θ) :
    ∃ F₁ G, IsContinuationData P (fun y ↦ ∑' m, a m * y ^ m) F₁ G := by
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun y ↦ ∑' m, a m * y ^ m := ⟨_, rfl⟩
  rw [← hh]
  have hhd : DifferentiableOn ℂ h (ball 0 1) := fun z hz ↦ by
    rw [hh]
    exact (hasDerivAt_powerSeries hB
      (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt
  have hpole : HasSimplePole (fun z ↦ 1 / z + h z) 1 := ⟨one_ne_zero, h, hhd, fun _ _ ↦ rfl⟩
  have hlaur : laurentMap 1 a = fun z ↦ 1 / z + h z := by
    rw [hh]
    rfl
  -- the continuations across the arcs
  set s : Fin (2 * n) → ℝ := fun k ↦ P.cut k.castSucc + P.cut (P.pair k).succ
  have hG : ∀ k, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (crossingDomain (P.cut k.castSucc) (P.cut k.succ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ {0}, G z = 1 / z + h z) ∧
      ∀ z, 1 < ‖z‖ → G z = 1 / (cis (s k) / z) + h (cis (s k) / z) := by
    intro k
    have := exists_crossing hw (hglue k)
    rwa [hlaur] at this
  choose G hGd hGin hGout using hG
  set Ω : Fin (2 * n) → Set ℂ := fun k ↦ crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have hΩo : ∀ k, IsOpen (Ω k) := fun k ↦ isOpen_crossingDomain _ _
  have hGan : ∀ k, ∀ z ∈ Ω k, AnalyticAt ℂ (G k) z := fun k z hz ↦
    (hGd k).analyticAt ((hΩo k).mem_nhds hz)
  have huniq : ∀ k k', ∀ z ∈ Ω k, z ∈ Ω k' → ‖z‖ = 1 → k = k' := by
    intro k k' z hz hz' hz1
    obtain ⟨θ, hθ, rfl⟩ := exists_cis_eq_of_mem P k hz hz1
    obtain ⟨θ', hθ', he⟩ := exists_cis_eq_of_mem P k' hz' hz1
    exact (P.eq_of_cis_eq hθ hθ' he).1
  -- the function on the closed disc without the origin and the nodes
  obtain ⟨F₁, hF₁G, hF₁in⟩ : ∃ F₁ : ℂ → ℂ, (∀ k, ∀ z ∈ Ω k, ‖z‖ = 1 → F₁ z = G k z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, F₁ z = 1 / z + h z := by
    classical
    refine ⟨fun z ↦ if hz : ‖z‖ = 1 ∧ ∃ k, z ∈ Ω k then G hz.2.choose z else 1 / z + h z,
      ?_, ?_⟩
    · intro k z hz hz1
      have hz' : ‖z‖ = 1 ∧ ∃ k, z ∈ Ω k := ⟨hz1, k, hz⟩
      simp only [dite_eq_left hz']
      rw [huniq _ _ z hz'.2.choose_spec hz hz1]
    · intro z hz
      have hz' : ¬ (‖z‖ = 1 ∧ ∃ k, z ∈ Ω k) := fun h ↦ (mem_ball_zero_iff.1 hz).ne h.1
      simp only [dite_eq_right hz']
  have hF₁Ω : ∀ k, ∀ z ∈ Ω k, ‖z‖ ≤ 1 → F₁ z = G k z := by
    intro k z hz hz1
    rcases hz1.lt_or_eq with h1 | h1
    · have : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h1, hz.1⟩
      rw [hF₁in z this.1, hGin k z this]
    · exact hF₁G k z hz h1
  have hF₁c : ContinuousOn F₁ (gluedDomain P) := by
    intro z hz
    rcases exists_mem_crossingDomain P hz.1 hz.2.2 with h1 | ⟨k, hk, -⟩
    · have hz' : ‖z‖ < 1 := h1
      refine ((hpole.analyticAt hz.2.1 hz').continuousAt.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz')] with y hy
        using (hF₁in y hy).symm
    · have hmem : ∀ y ∈ gluedDomain P, y ∈ Ω k → F₁ y = G k y := fun y hy hyk ↦
        hF₁Ω k y hyk hy.1
      refine (hGan k z hk).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
        (hmem z hz hk)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hΩo k).mem_nhds hk)]
        with y hy hyk using hmem y hy hyk
  exact ⟨F₁, G, hhd, hGan, hGin, hGout, hF₁G, hF₁in, hF₁c⟩

/-! ### The images of the half rings -/

/-- A set which contains the images of the points between the two radii around every node. -/
private def CoversRings (P : NestedPartition n) (F₁ : ℂ → ℂ) (r ρ : ℝ) (A : Set ℂ) : Prop :=
  ∀ i, ∀ y : ℂ, ‖y‖ ≤ 1 → r < ‖y - P.node i‖ → ‖y - P.node i‖ < ρ → F₁ y ∈ A

/-- Near `z`, the values of a function continuous at `z` stay between the two radii. -/
private lemma eventually_between {f : ℂ → ℂ} {z b : ℂ} {r ρ : ℝ} (hf : ContinuousAt f z)
    (h1 : r < ‖f z - b‖) (h2 : ‖f z - b‖ < ρ) :
    ∀ᶠ y in 𝓝 z, r < ‖f y - b‖ ∧ ‖f y - b‖ < ρ := by
  have hc : ContinuousAt (fun y ↦ ‖f y - b‖) z := (hf.sub continuousAt_const).norm
  exact (hc.eventually_const_lt h1).and (hc.eventually_lt_const h2)

/-- The open mapping theorem in the disc. -/
private lemma IsContinuationData.mem_nhds_of_norm_lt (H : IsContinuationData P h F₁ G)
    {r ρ : ℝ} {A : Set ℂ} (hR : CoversRings P F₁ r ρ A) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1)
    {j : Fin (2 * n)} (h2 : r < ‖z - P.node j‖) (h3 : ‖z - P.node j‖ < ρ) : A ∈ 𝓝 (F₁ z) := by
  have hpole : HasSimplePole (fun z ↦ 1 / z + h z) 1 :=
    ⟨one_ne_zero, h, H.differentiableOn, fun _ _ ↦ rfl⟩
  have hz : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
  rw [H.eq_disc z hz]
  have hmap := (hpole.analyticAt h0 h1).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (hpole.not_eventually_const h0 h1 _)
  refine hmap (mem_map.2 ?_)
  filter_upwards [isOpen_ball.mem_nhds hz, eventually_between continuousAt_id h2 h3] with y hy hy'
  rw [mem_preimage, ← H.eq_disc y hy]
  exact hR j y (mem_ball_zero_iff.1 hy).le hy'.1 hy'.2

/-- The continuation across an interval is not constant near a point of its domain on the
circle. -/
private lemma IsContinuationData.not_eventually_const (H : IsContinuationData P h F₁ G)
    (k : Fin (2 * n)) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ = 1) :
    ¬ ∀ᶠ x in 𝓝 z, G k x = G k z := by
  intro hc
  have hpole : HasSimplePole (fun z ↦ 1 / z + h z) 1 :=
    ⟨one_ne_zero, h, H.differentiableOn, fun _ _ ↦ rfl⟩
  -- `G k` would be constant on an open subset of the disc
  obtain ⟨t, ht, htc⟩ := (((show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsLT one_pos)).and
    ((tendsto_ofReal_mul z (l := 𝓝[<] 1) nhdsWithin_le_nhds).eventually
      hc.eventually_nhds)).exists
  have hn : ‖(t : ℂ) * z‖ = t := by
    rw [norm_mul, h1, mul_one, Complex.norm_of_nonneg ht.1.le]
  have h0' : (t : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast ht.1.ne') h0
  have hmem : (t : ℂ) * z ∈ ball (0 : ℂ) 1 \ {0} :=
    ⟨mem_ball_zero_iff.2 (hn.trans_lt ht.2), h0'⟩
  refine hpole.not_eventually_const h0' (hn.trans_lt ht.2) (G k z) ?_
  filter_upwards [htc, (isOpen_ball.sdiff isClosed_singleton).mem_nhds hmem] with y hy hy'
  rw [← hy, H.eq_inside k y hy']

/-- The open mapping theorem across the arcs: the reflected points are close to another node. -/
private lemma IsContinuationData.mem_nhds_of_norm_eq (H : IsContinuationData P h F₁ G)
    {ρ₀ : ℝ} (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖) {r ρ : ℝ} (hρ : ρ < ρ₀)
    {A : Set ℂ} (hR : CoversRings P F₁ r ρ A) {z : ℂ} (hzD : z ∈ gluedDomain P) (h1 : ‖z‖ = 1)
    {j : Fin (2 * n)} (h2 : r < ‖z - P.node j‖) (h3 : ‖z - P.node j‖ < ρ) : A ∈ 𝓝 (F₁ z) := by
  rcases exists_mem_crossingDomain P hzD.1 hzD.2.2 with h' | ⟨k, hk, -⟩
  · exact absurd h1 h'.ne
  have hz0 : z ≠ 0 := hzD.2.1
  set s := P.cut k.castSucc + P.cut (P.pair k).succ with hs
  rw [H.eq_circle k z hk h1]
  have hmap := (H.analyticAt k z hk).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (H.not_eventually_const k hz0 h1)
  refine hmap (mem_map.2 ?_)
  obtain ⟨θ, hθ, hzθ⟩ := exists_cis_eq_of_mem P k hk h1
  have hend := node_eq_endpoint P hsep (j := j) hθ (by rw [← hzθ]; exact h3.trans hρ)
  obtain ⟨i, hi⟩ := exists_node_eq_div P hend
  have hinv : ‖cis s / z - P.node i‖ = ‖z - P.node j‖ := by
    have hn0 : P.node j ≠ 0 := cis_ne_zero _
    rw [hi, ← hs, show cis s / z - cis s / P.node j
      = cis s * (P.node j - z) / (z * P.node j) by field_simp, norm_div, norm_mul,
      norm_mul, norm_cis, P.norm_node, h1, one_mul, mul_one, div_one, norm_sub_rev]
  have hc : ContinuousAt (fun y ↦ cis s / y) z := continuousAt_const.div continuousAt_id hz0
  filter_upwards [(isOpen_crossingDomain _ _).mem_nhds hk,
    eventually_between continuousAt_id h2 h3,
    eventually_between (b := P.node i) hc (hinv ▸ h2) (hinv ▸ h3)] with y hy hy' hy''
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · rw [mem_preimage, ← H.eq_closed k hy hy1]
    exact hR j y hy1 hy'.1 hy'.2
  · have hmem : cis s / y ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, div_ne_zero (cis_ne_zero _) hy.1⟩
      rw [mem_ball_zero_iff, norm_div, norm_cis, one_div]
      exact inv_lt_one_of_one_lt₀ hy1
    rw [mem_preimage, H.eq_outside k y hy1, ← hs, ← H.eq_disc _ hmem.1]
    exact hR i _ (mem_ball_zero_iff.1 hmem.1).le hy''.1 hy''.2

/-- The frontier of the image of the half rings centred at the nodes is covered by the images of
their crosscuts. -/
private lemma IsContinuationData.frontier_image_halfRing (H : IsContinuationData P h F₁ G)
    {ρ₀ : ℝ} (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖)
    (hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ gluedDomain P)
    {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < ρ₀) :
    frontier (⋃ j, F₁ '' halfRing (P.node j) r ρ) ⊆
      ⋃ j : Fin (2 * n) ⊕ Fin (2 * n), j.elim (fun j ↦ F₁ '' halfRing (P.node j) ρ ρ)
        (fun j ↦ F₁ '' halfRing (P.node j) r r) := by
  intro x hx
  set A := ⋃ j, F₁ '' halfRing (P.node j) r ρ
  have hAc : IsCompact A := isCompact_iUnion fun j ↦
    (isCompact_halfRing _ _ _).image_of_continuousOn (H.continuousOn.mono (hringD j r ρ hr hρ))
  obtain ⟨j, z, hz, rfl⟩ : ∃ j, x ∈ F₁ '' halfRing (P.node j) r ρ :=
    mem_iUnion.1 (hAc.isClosed.frontier_subset hx)
  have hzD := hringD j r ρ hr hρ hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  rw [mem_iUnion]
  rcases hz3.lt_or_eq with h3 | h3
  swap
  · exact ⟨Sum.inl j, z, ⟨hz1, h3.ge, h3.le⟩, rfl⟩
  rcases hz2.lt_or_eq with h2 | h2
  swap
  · exact ⟨Sum.inr j, z, ⟨hz1, h2.le, h2.ge⟩, rfl⟩
  refine absurd (mem_interior_iff_mem_nhds.2 ?_) hx.2
  have hR : CoversRings P F₁ r ρ A := fun i y h1 h2 h3 ↦
    mem_iUnion.2 ⟨i, y, ⟨h1, h2.le, h3.le⟩, rfl⟩
  rcases hz1.lt_or_eq with h1 | h1
  · exact H.mem_nhds_of_norm_lt hR hzD.2.1 h1 h2 h3
  · exact H.mem_nhds_of_norm_eq hsep hρ hR hzD h1 h2 h3

/-- The glue identity for the continuations. -/
private lemma IsContinuationData.glue (H : IsContinuationData P h F₁ G) {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) : F₁ (cis (P.refl k θ)) = F₁ (cis θ) := by
  have hθ' := P.refl_mem_arc hθ
  have hΩ : cis θ ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ) := cis_mem_crossingDomain hθ
  have hΩ' : cis (P.refl k θ) ∈ crossingDomain (P.cut (P.pair k).castSucc)
      (P.cut (P.pair k).succ) := cis_mem_crossingDomain hθ'
  rw [H.eq_circle _ _ hΩ' (norm_cis _), H.eq_circle _ _ hΩ (norm_cis _)]
  set s := P.cut k.castSucc + P.cut (P.pair k).succ with hs
  set y := cis (P.refl k θ)
  have hy' : y = cis s / cis θ := P.cis_refl k θ
  have h1 : Tendsto (fun t : ℝ ↦ G (P.pair k) (t * y)) (𝓝[<] 1) (𝓝 (G (P.pair k) y)) :=
    (H.analyticAt _ _ hΩ').continuousAt.tendsto.comp
      (tendsto_ofReal_mul y (l := 𝓝[<] 1) nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℝ ↦ G k (cis θ / t)) (𝓝[<] 1) (𝓝 (G k (cis θ))) := by
    refine (H.analyticAt _ _ hΩ).continuousAt.tendsto.comp ?_
    have : Tendsto (fun t : ℝ ↦ cis θ / (t : ℂ)) (𝓝 1) (𝓝 (cis θ / ((1 : ℝ) : ℂ))) :=
      tendsto_const_nhds.div (Complex.continuous_ofReal.tendsto 1) (by simp)
    rw [ofReal_one, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT one_pos]
    with t ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have hmem : (t : ℂ) * y ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, mul_ne_zero ht0 (cis_ne_zero _)⟩
    rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_of_nonneg ht.1.le]
    exact ht.2
  have hbig : 1 < ‖cis θ / (t : ℂ)‖ := by
    rw [norm_div, norm_cis, Complex.norm_of_nonneg ht.1.le, one_lt_div ht.1]
    exact ht.2
  rw [H.eq_inside _ _ hmem, H.eq_outside k _ hbig, ← hs]
  have : (t : ℂ) * y = cis s / (cis θ / t) := by
    rw [hy']
    field_simp [cis_ne_zero θ]
  rw [this]

/-! ### The values at the nodes -/

/-- A node is in the closure of the punctured disc without the nodes. -/
private lemma node_mem_closure {n : ℕ} (P : NestedPartition n) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ4 : ρ₀ < 1 / 4)
    (hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ gluedDomain P)
    (j : Fin (2 * n)) : P.node j ∈ closure (gluedDomain P) := by
  have hnode : ‖P.node j‖ = 1 := P.norm_node j
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (ρ₀ / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hρ₀)
  have htρ : t < ρ₀ := (min_le_right _ _).trans_lt (half_lt_self hρ₀)
  have htn : ‖((1 - t : ℝ) : ℂ) * P.node j - P.node j‖ = t := by
    rw [ofReal_sub, ofReal_one, sub_mul, one_mul, sub_sub_cancel_left, norm_neg, norm_mul,
      hnode, mul_one, Complex.norm_of_nonneg ht0.le]
  refine ⟨((1 - t : ℝ) : ℂ) * P.node j, hringD j t t ht0 htρ ⟨?_, htn.ge, htn.le⟩, ?_⟩
  · have : t ≤ ρ₀ / 2 := min_le_right _ _
    rw [norm_mul, hnode, mul_one, Complex.norm_of_nonneg (by linarith)]
    linarith
  · rw [dist_eq_norm, norm_sub_rev, htn]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- The Cauchy property at a node: there are short crosscuts around it, and the projection lemma
bounds the oscillation inside them. -/
private lemma exists_tendsto_node {n : ℕ} (P : NestedPartition n) {F₁ : ℂ → ℂ}
    {ℓ : Fin (2 * n) → ℝ → ℝ≥0∞} {ρ₀ : ℝ} (hρ4 : ρ₀ < 1 / 4)
    (hF₁c : ContinuousOn F₁ (gluedDomain P))
    (hringD : ∀ j, ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → halfRing (P.node j) r ρ ⊆ gluedDomain P)
    (hradius : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ R > (0 : ℝ),
      ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < ρ₀ ∧ ∑ j, ℓ j ρ < δ)
    (hdiam : ∀ j ρ, 0 < ρ → ρ < ρ₀ → ℓ j ρ ≠ ∞ → ∀ x ∈ F₁ '' halfRing (P.node j) ρ ρ,
      ∀ y ∈ F₁ '' halfRing (P.node j) ρ ρ, dist x y ≤ (ℓ j ρ).toReal)
    (hfront : ∀ r ρ : ℝ, 0 < r → ρ < ρ₀ → frontier (⋃ j, F₁ '' halfRing (P.node j) r ρ) ⊆
      ⋃ j : Fin (2 * n) ⊕ Fin (2 * n), j.elim (fun j ↦ F₁ '' halfRing (P.node j) ρ ρ)
        (fun j ↦ F₁ '' halfRing (P.node j) r r))
    (j : Fin (2 * n)) (hne : (𝓝[gluedDomain P] P.node j).NeBot) :
    ∃ y, Tendsto F₁ (𝓝[gluedDomain P] P.node j) (𝓝 y) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hne.map _, fun ε hε ↦ ?_⟩)
  have hδ : ENNReal.ofReal (ε / 8) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨ρ, hρ, -, hρρ, hρs⟩ := hradius _ hδ 1 one_pos
  refine ⟨F₁ '' (gluedDomain P ∩ ball (P.node j) ρ), image_mem_map
    (inter_mem_nhdsWithin (gluedDomain P) (ball_mem_nhds _ hρ)), ?_⟩
  rintro _ ⟨z, ⟨hzD, hz⟩, rfl⟩ _ ⟨z', ⟨hzD', hz'⟩, rfl⟩
  rw [mem_ball, dist_eq_norm] at hz hz'
  have hpos : ∀ y ∈ gluedDomain P, 0 < ‖y - P.node j‖ := fun y hy ↦
    norm_pos_iff.2 (sub_ne_zero.2 (hy.2.2 j))
  obtain ⟨r, hr, hrR, -, hrs⟩ := hradius _ hδ (min (min ‖z - P.node j‖ ‖z' - P.node j‖) ρ)
    (lt_min (lt_min (hpos z hzD) (hpos z' hzD')) hρ)
  obtain ⟨hrz, hrρ⟩ := lt_min_iff.1 hrR
  obtain ⟨hrz1, hrz2⟩ := lt_min_iff.1 hrz
  set d : Fin (2 * n) ⊕ Fin (2 * n) → ℝ :=
    Sum.elim (fun i ↦ (ℓ i ρ).toReal) (fun i ↦ (ℓ i r).toReal) with hd
  have hfin : ∀ t, ∑ i, ℓ i t < ENNReal.ofReal (ε / 8) → ∀ i, ℓ i t ≠ ∞ := fun t ht i ↦
    ne_top_of_lt ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_lt ht)
  have hsumd : ∀ t, ∑ i, ℓ i t < ENNReal.ofReal (ε / 8) → ∑ i, (ℓ i t).toReal < ε / 8 := by
    intro t ht
    rw [← ENNReal.toReal_sum fun i _ ↦ hfin t ht i]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt ht)).1 ht
  have hrρ0 : r < ρ₀ := hrρ.trans hρρ
  have hC : IsPreconnected (F₁ '' halfRing (P.node j) r ρ) :=
    (isPreconnected_halfRing (P.norm_node j) hr (by linarith)).image _
      (hF₁c.mono (hringD j r ρ hr hρρ))
  have hAc : IsCompact (⋃ i, F₁ '' halfRing (P.node i) r ρ) := isCompact_iUnion fun i ↦
    (isCompact_halfRing _ _ _).image_of_continuousOn (hF₁c.mono (hringD i r ρ hr hρρ))
  have hbound := dist_le_of_frontier_subset hAc hC
    (subset_iUnion (fun i ↦ F₁ '' halfRing (P.node i) r ρ) j) (d := d)
    (S := fun i ↦ i.elim (fun i ↦ F₁ '' halfRing (P.node i) ρ ρ)
      (fun i ↦ F₁ '' halfRing (P.node i) r r))
    (fun i ↦ by cases i <;> exact ENNReal.toReal_nonneg)
    (fun i ↦ by
      rcases i with i | i
      · exact hdiam i ρ hρ hρρ (hfin ρ hρs i)
      · exact hdiam i r hr hrρ0 (hfin r hrs i))
    (hfront r ρ hr hρρ) (x := F₁ z) (y := F₁ z')
    ⟨z, ⟨hzD.1, hrz1.le, hz.le⟩, rfl⟩ ⟨z', ⟨hzD'.1, hrz2.le, hz'.le⟩, rfl⟩
  refine hbound.trans_lt ?_
  rw [Fintype.sum_sum_type]
  simp only [hd, Sum.elim_inl, Sum.elim_inr]
  linarith [hsumd ρ hρs, hsumd r hrs]

/-- The half rings around the nodes with radii less than `ρ₀` avoid the origin and the nodes. -/
private lemma halfRing_subset_gluedDomain (P : NestedPartition n) {ρ₀ : ℝ} (hρ4 : ρ₀ < 1 / 4)
    (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖) (j : Fin (2 * n)) (r ρ : ℝ)
    (hr : 0 < r) (hρ : ρ < ρ₀) : halfRing (P.node j) r ρ ⊆ gluedDomain P := by
  intro z ⟨hz1, hz2, hz3⟩
  refine ⟨hz1, fun h0 ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h0, zero_sub, norm_neg, P.norm_node] at hz3
    linarith
  · rcases eq_or_ne i j with rfl | hij
    · rw [hi, sub_self, norm_zero] at hz2
      linarith
    · rw [hi] at hz2 hz3
      linarith [hsep i j hij]

/-- The function `F₁` has a limit at every node: the length-area argument. -/
private lemma IsContinuationData.exists_tendsto_node (H : IsContinuationData P h F₁ G)
    (hfin : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv h z‖ₑ ^ 2 ≠ ∞) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρ4 : ρ₀ < 1 / 4) (hsep : ∀ i j, i ≠ j → 2 * ρ₀ < ‖P.node i - P.node j‖)
    (j : Fin (2 * n)) : ∃ y, Tendsto F₁ (𝓝[gluedDomain P] P.node j) (𝓝 y) := by
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℂ → ℂ, F₀ = fun z ↦ 1 / z + h z := ⟨_, rfl⟩
  have hF₀d : DifferentiableOn ℂ F₀ (ball 0 1 \ {0}) := by
    rw [hF₀]
    exact ((differentiableOn_const 1).div differentiableOn_id
      fun z (hz : z ∈ ball (0 : ℂ) 1 \ {0}) ↦ hz.2).add
      (H.differentiableOn.mono sdiff_subset)
  have henergy := lintegral_sq_deriv_annulus_ne_top hF₀ H.differentiableOn hfin
  have hringD := halfRing_subset_gluedDomain P hρ4 hsep
  set ℓ : Fin (2 * n) → ℝ → ℝ≥0∞ := fun j ρ ↦ ENNReal.ofReal ρ *
    ∫⁻ t in Ioo ((0 - P.node j).arg - Real.arccos (ρ / 2))
      ((0 - P.node j).arg + Real.arccos (ρ / 2)), ‖deriv F₀ (circleMap (P.node j) ρ t)‖ₑ
  have hradius : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∀ R > (0 : ℝ),
      ∃ ρ, 0 < ρ ∧ ρ < R ∧ ρ < ρ₀ ∧ ∑ j, ℓ j ρ < δ := fun δ hδ R hR ↦
    exists_radius P.norm_node henergy (measurable_deriv F₀) hρ₀ hρ4 hδ hR
  have hdiam : ∀ j ρ, 0 < ρ → ρ < ρ₀ → ℓ j ρ ≠ ∞ → ∀ x ∈ F₁ '' halfRing (P.node j) ρ ρ,
      ∀ y ∈ F₁ '' halfRing (P.node j) ρ ρ, dist x y ≤ (ℓ j ρ).toReal := by
    rintro j ρ hρ hρρ hfin _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact dist_le_crosscut (F := F₁) (F₀ := F₀) (P.norm_node j) hρ (by linarith)
      (fun z hz ↦ by rw [hF₀]; exact H.eq_disc z hz.1) hF₀d
      (H.continuousOn.mono (hringD j ρ ρ hρ hρρ)) hfin le_rfl hx hy
  refine PolyaTchebotarev.exists_tendsto_node P hρ4 H.continuousOn hringD hradius hdiam
    (fun r ρ hr hρ ↦ H.frontier_image_halfRing hsep hringD hr hρ) j
    (mem_closure_iff_nhdsWithin_neBot.1 (node_mem_closure P hρ₀ hρ4 hringD j))

/-- **Existence of the glued map.** -/
theorem exists_isGluedMap (P : NestedPartition n) : ∃ F, IsGluedMap P F 1 := by
  obtain ⟨w, a, hw, hsum, hglue⟩ := exists_boundary_function P
  obtain ⟨B, hB⟩ := exists_norm_le_of_summable_mul_sq hsum
  obtain ⟨F₁, G, H⟩ := exists_isContinuationData P hw hB hglue
  obtain ⟨ρ₀, hρ₀, hρ4, hsep⟩ := exists_separation P
  have hringD := halfRing_subset_gluedDomain P hρ4 hsep
  -- the extension
  have hex : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0},
      z ∈ closure (gluedDomain P) ∧ ∃ y, Tendsto F₁ (𝓝[gluedDomain P] z) (𝓝 y) := by
    intro z hz
    by_cases hzn : ∃ j, z = P.node j
    · obtain ⟨j, rfl⟩ := hzn
      exact ⟨node_mem_closure P hρ₀ hρ4 hringD j,
        H.exists_tendsto_node (lintegral_sq_deriv_powerSeries_ne_top hB hsum) hρ₀ hρ4 hsep j⟩
    · have hzD : z ∈ gluedDomain P :=
        ⟨mem_closedBall_zero_iff.1 hz.1, hz.2, fun j h ↦ hzn ⟨j, h⟩⟩
      exact ⟨subset_closure hzD, F₁ z, H.continuousOn z hzD⟩
  have hFD : ∀ z ∈ gluedDomain P, extendFrom (gluedDomain P) F₁ z = F₁ z := fun z hz ↦
    extendFrom_eq (subset_closure hz) (H.continuousOn z hz)
  refine ⟨extendFrom (gluedDomain P) F₁,
    ⟨one_ne_zero, _, H.differentiableOn, fun z hz ↦ ?_⟩,
    continuousOn_extendFrom (fun z hz ↦ (hex z hz).1) fun z hz ↦ (hex z hz).2, fun k θ hθ ↦ ?_⟩
  · have hzD : z ∈ gluedDomain P := by
      refine ⟨(mem_ball_zero_iff.1 hz.1).le, hz.2, fun j h ↦ ?_⟩
      have := mem_ball_zero_iff.1 hz.1
      rw [h, P.norm_node] at this
      exact lt_irrefl _ this
    rw [hFD z hzD, H.eq_disc z hz.1]
  have harcD : ∀ k, ∀ θ ∈ P.arc k, cis θ ∈ gluedDomain P := fun k θ hθ ↦
    ⟨(norm_cis θ).le, cis_ne_zero θ, fun j h ↦ P.node_ne_cis j hθ h.symm⟩
  rw [hFD _ (harcD _ _ (P.refl_mem_arc hθ)), hFD _ (harcD _ _ hθ)]
  exact H.glue hθ

end PolyaTchebotarev
