/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Vertices
public import TauCeti.Analysis.Analytic.IsolatedCriticalPoints
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# The glued map is conformal

A glued map (`IsGluedMap`: simple pole at the origin, continuous up to the circle, even with respect
to the involution of `P`) is injective in the disc, and on the circle it identifies only the points
that correspond to each other. So it is an exterior welding map in the sense of Theorem 2.3 of the
paper (`IsGluedMap.isExteriorWelding`). Further consequences: the complement of the image of the
disc is the image of the circle and has measure zero, the boundary values are real analytic with
non-zero derivative on the open intervals, and two glued maps differ by an affine map (the
uniqueness part of Theorem 2.3).

The proof shows that the set of the values which are taken twice, or at a critical point, is open
and closed in the complement of the images of the nodes, and does not contain the large values.
Two points `z, z'` of the closed disc correspond to each other (`Glued P z z'`) if `z' = z` or
`z' = τ z`. At a point of the closed disc which is neither the origin nor a node, `F` has a chart
(`IsChart`): a holomorphic germ `g = F ∘ p`, where `p` is the identity in the disc and reflects the
outer points across the arc. A critical point (`IsCrit`) is defined with any holomorphic extension
of `F` across the point; by the identity theorem the choice does not matter, so interior and
boundary points are treated together when passing to the limit.

See `blueprint/M05_Univalence.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-! ### The involution on the circle -/

/-- `z'` is `z` or its image by the involution of `P`. -/
private def Glued {n : ℕ} (P : NestedPartition n) (z z' : ℂ) : Prop :=
  z' = z ∨ ∃ k, ∃ θ ∈ P.arc k, z = cis θ ∧ z' = cis (P.refl k θ)

private lemma Glued.symm {n : ℕ} {P : NestedPartition n} {z z' : ℂ} (h : Glued P z z') :
    Glued P z' z := by
  rcases h with rfl | ⟨k, θ, hθ, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨P.pair k, P.refl k θ, P.refl_mem_arc hθ, rfl,
      by rw [P.refl_pair, P.refl_refl]⟩

private lemma Glued.trans {n : ℕ} {P : NestedPartition n} {x y z : ℂ} (h : Glued P x y)
    (h' : Glued P y z) : Glued P x z := by
  rcases h with rfl | ⟨k, θ, hθ, hx, hy⟩
  · exact h'
  rcases h' with rfl | ⟨j, φ, hφ, hy', hz⟩
  · exact Or.inr ⟨k, θ, hθ, hx, hy⟩
  obtain ⟨rfl, rfl⟩ := P.eq_of_cis_eq (P.refl_mem_arc hθ) hφ (hy.symm.trans hy')
  rw [P.refl_pair, P.refl_refl] at hz
  exact Or.inl (hz.trans hx.symm)

private lemma Glued.norm_eq {n : ℕ} {P : NestedPartition n} {z z' : ℂ} (h : Glued P z z') :
    ‖z'‖ = ‖z‖ := by
  rcases h with rfl | ⟨k, θ, _, rfl, rfl⟩
  · rfl
  · rw [norm_cis, norm_cis]

private lemma Glued.finite {n : ℕ} (P : NestedPartition n) (z : ℂ) :
    {y | Glued P z y}.Finite := by
  refine ((finite_range fun k ↦
    cis (P.refl k (Function.invFunOn cis (P.arc k) z))).insert z).subset ?_
  rintro y (rfl | ⟨k, θ, hθ, rfl, rfl⟩)
  · exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨k, ?_⟩
  have h1 : ∃ φ ∈ P.arc k, cis φ = cis θ := ⟨θ, hθ, rfl⟩
  have h2 := (P.eq_of_cis_eq (Function.invFunOn_mem h1) hθ (Function.invFunOn_eq h1)).2
  simp only [h2]

private lemma Glued.eq_of_norm_lt {n : ℕ} {P : NestedPartition n} {z z' : ℂ} (h : Glued P z z')
    (hz : ‖z‖ < 1) : z' = z := by
  rcases h with h | ⟨k, θ, _, rfl, _⟩
  · exact h
  · rw [norm_cis] at hz
    exact absurd hz (lt_irrefl 1)

private lemma mem_gluedDomain_of_norm_lt {n : ℕ} {P : NestedPartition n} {z : ℂ} (h0 : z ≠ 0)
    (h1 : ‖z‖ < 1) : z ∈ gluedDomain P := by
  refine ⟨h1.le, h0, fun j h ↦ ?_⟩
  rw [h, P.norm_node] at h1
  exact lt_irrefl 1 h1

private lemma cis_mem_gluedDomain {n : ℕ} {P : NestedPartition n} {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) : cis θ ∈ gluedDomain P := by
  exact ⟨(norm_cis θ).le, cis_ne_zero θ, fun j h ↦ P.node_ne_cis j hθ h.symm⟩

private lemma gluedDomain_subset {n : ℕ} (P : NestedPartition n) :
    gluedDomain P ⊆ closedBall 0 1 \ {0} :=
  fun _ hz ↦ ⟨mem_closedBall_zero_iff.2 hz.1, hz.2.1⟩

private lemma eventually_not_node {n : ℕ} {P : NestedPartition n} {z : ℂ} (hz : z ∈ gluedDomain P) :
    ∀ᶠ x in 𝓝 z, x ≠ 0 ∧ x ∉ range P.node := by
  have h : IsOpen ({0} ∪ range P.node)ᶜ :=
    ((finite_singleton 0).union (finite_range P.node)).isClosed.isOpen_compl
  have hz' : z ∈ ({0} ∪ range P.node)ᶜ := by
    rintro (h0 | ⟨j, hj⟩)
    · exact hz.2.1 h0
    · exact hz.2.2 j hj.symm
  filter_upwards [h.mem_nhds hz'] with x hx
  exact ⟨fun h0 ↦ hx (Or.inl h0), fun h0 ↦ hx (Or.inr h0)⟩

/-- Near a point of an open interval, the points of the circle are in the same interval. -/
private lemma eventually_mem_arc {n : ℕ} {P : NestedPartition n} {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) : ∀ᶠ z in 𝓝 (cis θ), ‖z‖ = 1 → ∃ φ ∈ P.arc k, z = cis φ := by
  have h1 : ContinuousAt (fun z : ℂ ↦ θ + arg (z / cis θ)) (cis θ) := by
    refine continuousAt_const.add (ContinuousAt.comp (g := arg) ?_ (continuousAt_id.div_const _))
    refine continuousAt_arg ?_
    simp [cis_ne_zero]
  have h2 : θ + arg (cis θ / cis θ) = θ := by simp [cis_ne_zero]
  have h3 : ∀ᶠ z in 𝓝 (cis θ), θ + arg (z / cis θ) ∈ P.arc k :=
    h1.eventually_mem (by rw [h2]; exact isOpen_Ioo.mem_nhds hθ)
  filter_upwards [h3] with z hz h
  refine ⟨_, hz, ?_⟩
  have h4 : ‖z / cis θ‖ = 1 := by rw [norm_div, h, norm_cis, div_one]
  have h5 := norm_mul_exp_arg_mul_I (z / cis θ)
  rw [h4, ofReal_one, one_mul] at h5
  rw [cis_add, show cis (arg (z / cis θ)) = z / cis θ from h5,
    mul_div_cancel₀ _ (cis_ne_zero θ)]

/-! ### The analytic germs of a glued map -/

/-- `z` is a critical point of `F`: the derivative of a holomorphic extension of `F` across `z`
vanishes at `z`. -/
private def IsCrit (F : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ (∀ᶠ x in 𝓝 z, ‖x‖ ≤ 1 → g x = F x) ∧ deriv g z = 0

/-- Two holomorphic germs which agree on the closed disc are equal. -/
private lemma eventuallyEq_of_eqOn_disc {g₁ g₂ : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (h1 : AnalyticAt ℂ g₁ z) (h2 : AnalyticAt ℂ g₂ z)
    (h : ∀ᶠ x in 𝓝 z, ‖x‖ ≤ 1 → g₁ x = g₂ x) : g₁ =ᶠ[𝓝 z] g₂ := by
  refine (h1.frequently_eq_iff_eventually_eq h2).1 ?_
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] 1) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_ofReal_mul z nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1) h
    exact ht.ne (by exact_mod_cast (mul_eq_right₀ hz).1 h)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin ht).eventually h,
    Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t h3 h4
  refine h3 ?_
  rw [norm_mul, Complex.norm_of_nonneg h4.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) h4.2.le).trans hz1

private lemma IsCrit.deriv_eq_zero {F g : ℂ → ℂ} {z : ℂ} (h : IsCrit F z) (hz : z ≠ 0)
    (hz1 : ‖z‖ ≤ 1) (hg : AnalyticAt ℂ g z) (hgF : ∀ᶠ x in 𝓝 z, ‖x‖ ≤ 1 → g x = F x) :
    deriv g z = 0 := by
  obtain ⟨g', hg', hg'F, hd⟩ := h
  have : g =ᶠ[𝓝 z] g' := by
    refine eventuallyEq_of_eqOn_disc hz hz1 hg hg' ?_
    filter_upwards [hgF, hg'F] with x h1 h2 hx
    rw [h1 hx, h2 hx]
  rw [this.deriv_eq, hd]

/-- A chart of the glued map at `z₀`: a holomorphic germ `g` with `g = F ∘ p`, where `p` is the
identity in the closed disc and sends a neighbourhood of `z₀` to a neighbourhood of `z₀` and of
its image by the involution. -/
private structure IsChart {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (z₀ : ℂ) (g p : ℂ → ℂ) :
    Prop where
  analytic : AnalyticAt ℂ g z₀
  ev : ∀ᶠ z in 𝓝 z₀, p z ∈ gluedDomain P ∧ g z = F (p z) ∧ (‖z‖ ≤ 1 → p z = z)
  near : ∀ W : Set ℂ, IsOpen W → (∀ y, Glued P z₀ y → y ∈ W) →
    ∀ᶠ z in 𝓝 z₀, ∀ y, Glued P (p z) y → y ∈ W
  inj : ∃ U ∈ 𝓝 z₀, ∀ z ∈ U, ∀ z' ∈ U, Glued P (p z) (p z') → z = z'
  lift : ∀ U ∈ 𝓝 z₀, ∀ y₀, Glued P z₀ y₀ →
    ∀ᶠ y in 𝓝 y₀, y ∈ gluedDomain P → ∃ u ∈ U, Glued P y (p u)
  nonconst : ¬ ∀ᶠ z in 𝓝 z₀, g z = g z₀

namespace IsGluedMap

variable {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}

/-- The analytic continuation of a glued map across the interval `k`. -/
theorem exists_continuation (h : IsGluedMap P F c) (k : Fin (2 * n)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (crossingDomain (P.cut k.castSucc) (P.cut k.succ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain (P.cut k.castSucc) (P.cut k.succ),
        G z = F z) ∧
      ∀ z ∈ crossingDomain (P.cut k.castSucc) (P.cut k.succ), 1 ≤ ‖z‖ →
        G z = F (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z) :=
  exists_crossing_of_continuousOn h.hasSimplePole h.continuousOn (h.glue k)

private lemma continuous_boundary (h : IsGluedMap P F c) : Continuous fun θ ↦ F (cis θ) :=
  h.continuousOn.comp_continuous continuous_cis fun θ ↦
    ⟨mem_closedBall_zero_iff.2 (norm_cis θ).le, cis_ne_zero θ⟩

/-- The glue identity on the closed intervals. -/
theorem glue_closed (h : IsGluedMap P F c) (k : Fin (2 * n)) {θ : ℝ}
    (hθ : θ ∈ Icc (P.cut k.castSucc) (P.cut k.succ)) :
    F (cis (P.refl k θ)) = F (cis θ) := by
  have h1 : EqOn (fun θ ↦ F (cis (P.refl k θ))) (fun θ ↦ F (cis θ)) (P.arc k) := h.glue k
  have h2 : Continuous fun θ ↦ F (cis (P.refl k θ)) :=
    h.continuous_boundary.comp (continuous_const.sub continuous_id)
  have h3 := h1.closure h2 h.continuous_boundary
  rw [NestedPartition.arc,
    closure_Ioo (P.strictMono_cut Fin.castSucc_lt_succ).ne] at h3
  exact h3 hθ

private lemma eq_of_glued (h : IsGluedMap P F c) {z z' : ℂ} (hg : Glued P z z') :
    F z' = F z := by
  rcases hg with rfl | ⟨k, θ, hθ, rfl, rfl⟩
  · rfl
  · exact h.glue k θ hθ

/-- The chart at an interior point. -/
private lemma exists_chart_of_norm_lt (h : IsGluedMap P F c) {z₀ : ℂ} (h0 : z₀ ≠ 0)
    (h1 : ‖z₀‖ < 1) : IsChart P F z₀ F id := by
  have hball : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 1 := continuous_norm.tendsto z₀ |>.eventually_lt_const h1
  refine
    { analytic := h.hasSimplePole.analyticAt h0 h1
      ev := ?_
      near := ?_
      inj := ?_
      lift := ?_
      nonconst := h.hasSimplePole.not_eventually_const h0 h1 _ }
  · filter_upwards [hball, isOpen_ne.mem_nhds h0] with z hz hz0
    exact ⟨mem_gluedDomain_of_norm_lt hz0 hz, rfl, fun _ ↦ rfl⟩
  · intro W hW hsub
    filter_upwards [hball, hW.mem_nhds (hsub z₀ (Or.inl rfl))] with z hz hzW y hy
    rw [hy.eq_of_norm_lt hz]
    exact hzW
  · exact ⟨_, hball, fun z hz z' _ hg ↦ (hg.eq_of_norm_lt hz).symm⟩
  · intro U hU y₀ hy
    rw [hy.eq_of_norm_lt h1]
    filter_upwards [hU] with y hy' _ using ⟨y, hy', Or.inl rfl⟩

end IsGluedMap

/-! ### The chart at a point of an open interval -/

section Fold

variable {n : ℕ} {P : NestedPartition n} {k : Fin (2 * n)} {θ s : ℝ}

/-- The reflection `z ↦ e^{is} / z`. -/
private def reflect (s : ℝ) (z : ℂ) : ℂ := cis s / z

/-- The identity in the closed disc, and the reflection `z ↦ e^{is} / z` outside. -/
private def fold (s : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else reflect s z

private lemma fold_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : fold s z = z := ite_eq_left h

private lemma fold_of_not_le {z : ℂ} (h : ¬ ‖z‖ ≤ 1) : fold s z = reflect s z := ite_eq_right h

private lemma reflect_reflect (z : ℂ) : reflect s (reflect s z) = z :=
  div_div_cancel₀ (cis_ne_zero s)

private lemma norm_reflect (z : ℂ) : ‖reflect s z‖ = ‖z‖⁻¹ := by
  simp only [reflect, norm_div, norm_cis, one_div]

private lemma norm_reflect_lt_one {z : ℂ} (h : ¬ ‖z‖ ≤ 1) : ‖reflect s z‖ < 1 := by
  rw [norm_reflect]
  exact inv_lt_one_of_one_lt₀ (not_le.1 h)

private lemma continuousAt_reflect {z : ℂ} (hz : z ≠ 0) : ContinuousAt (reflect s) z :=
  continuousAt_const.div continuousAt_id hz

/-- At the points of the interval `k` the reflection is the involution. -/
private lemma reflect_cis (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ) (θ : ℝ) :
    reflect s (cis θ) = cis (P.refl k θ) := by
  rw [hs]
  exact (P.cis_refl k θ).symm

private lemma glued_reflect (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ)
    (hθ : θ ∈ P.arc k) : Glued P (cis θ) (reflect s (cis θ)) :=
  Or.inr ⟨k, θ, hθ, rfl, reflect_cis hs θ⟩

/-- A point of an open interval corresponds only to itself and to its reflection. -/
private lemma eq_or_eq_reflect_of_glued (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ)
    (hθ : θ ∈ P.arc k) {y : ℂ} (hy : Glued P (cis θ) y) :
    y = cis θ ∨ y = reflect s (cis θ) := by
  rcases hy with rfl | ⟨j, φ, hφ, h1, rfl⟩
  · exact Or.inl rfl
  obtain ⟨rfl, rfl⟩ := P.eq_of_cis_eq hθ hφ h1
  exact Or.inr (reflect_cis hs θ).symm

/-- On the circle near a point of an open interval the involution is the reflection. -/
private lemma eventually_glued_reflect (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ)
    (hθ : θ ∈ P.arc k) : ∀ᶠ z in 𝓝 (cis θ), ‖z‖ = 1 →
      Glued P z (reflect s z) ∧ ∀ y, Glued P z y → y = z ∨ y = reflect s z := by
  filter_upwards [eventually_mem_arc hθ] with z hz h1
  obtain ⟨φ, hφ, rfl⟩ := hz h1
  exact ⟨glued_reflect hs hφ, fun y hy ↦ eq_or_eq_reflect_of_glued hs hφ hy⟩

/-- `fold` sends neighbourhoods of a point of an open interval into neighbourhoods of the point and
of its image. -/
private lemma eventually_fold_near (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ)
    (hθ : θ ∈ P.arc k) (W : Set ℂ) (hW : IsOpen W) (hsub : ∀ y, Glued P (cis θ) y → y ∈ W) :
    ∀ᶠ z in 𝓝 (cis θ), ∀ y, Glued P (fold s z) y → y ∈ W := by
  filter_upwards [eventually_glued_reflect hs hθ, hW.mem_nhds (hsub _ (Or.inl rfl)),
    (continuousAt_reflect (cis_ne_zero θ)).eventually_mem
      (hW.mem_nhds (hsub _ (glued_reflect hs hθ)))] with z hzc hzW hzσ y hy
  by_cases h1 : ‖z‖ ≤ 1
  · rw [fold_of_le h1] at hy
    rcases h1.lt_or_eq with h2 | h2
    · rw [hy.eq_of_norm_lt h2]
      exact hzW
    rcases (hzc h2).2 y hy with h3 | h3 <;> rw [h3]
    exacts [hzW, hzσ]
  · rw [fold_of_not_le h1] at hy
    rw [hy.eq_of_norm_lt (norm_reflect_lt_one h1)]
    exact hzσ

/-- `fold` does not identify points near a point of an open interval. -/
private lemma exists_injOn_fold (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ)
    (hθ : θ ∈ P.arc k) :
    ∃ U ∈ 𝓝 (cis θ), ∀ z ∈ U, ∀ z' ∈ U, Glued P (fold s z) (fold s z') → z = z' := by
  have hne : reflect s (cis θ) ≠ cis θ := by
    rw [reflect_cis hs]
    exact P.cis_refl_ne hθ
  obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hd⟩ := t2_separation hne.symm
  have hU : ∀ᶠ z in 𝓝 (cis θ), z ∈ W₁ ∧ reflect s z ∈ W₂ ∧
      (‖z‖ = 1 → ∀ y, Glued P z y → y = z ∨ y = reflect s z) := by
    filter_upwards [hW₁.mem_nhds h1,
      (continuousAt_reflect (cis_ne_zero θ)).eventually_mem (hW₂.mem_nhds h2),
      eventually_glued_reflect hs hθ] with z a b d using ⟨a, b, fun h ↦ (d h).2⟩
  refine ⟨_, hU, ?_⟩
  have mixed : ∀ z z' : ℂ, z ∈ W₁ → reflect s z' ∈ W₂ → ‖z‖ ≤ 1 → ¬ ‖z'‖ ≤ 1 →
      ¬ Glued P (fold s z) (fold s z') := by
    intro z z' hz hz' h3 h4 hg
    rw [fold_of_le h3, fold_of_not_le h4] at hg
    rw [← hg.symm.eq_of_norm_lt (norm_reflect_lt_one h4)] at hz'
    exact disjoint_left.1 hd hz hz'
  intro z hz z' hz' hg
  by_cases h3 : ‖z‖ ≤ 1 <;> by_cases h4 : ‖z'‖ ≤ 1
  · rw [fold_of_le h3, fold_of_le h4] at hg
    rcases h3.lt_or_eq with h5 | h5
    · exact (hg.eq_of_norm_lt h5).symm
    rcases hz.2.2 h5 z' hg with h6 | h6
    · exact h6.symm
    exact absurd (h6 ▸ hz'.1) fun h7 ↦ disjoint_left.1 hd h7 hz.2.1
  · exact absurd hg (mixed z z' hz.1 hz'.2.1 h3 h4)
  · exact absurd hg.symm (mixed z' z hz'.1 hz.2.1 h4 h3)
  · rw [fold_of_not_le h3, fold_of_not_le h4] at hg
    have h6 := congrArg (reflect s) (hg.eq_of_norm_lt (norm_reflect_lt_one h3))
    rw [reflect_reflect, reflect_reflect] at h6
    exact h6.symm

/-- Every point of the domain near `z₀` or near its image corresponds to the image by `fold` of a
point near `z₀`. -/
private lemma eventually_exists_fold (hs : s = P.cut k.castSucc + P.cut (P.pair k).succ)
    (hθ : θ ∈ P.arc k) (U : Set ℂ) (hU : U ∈ 𝓝 (cis θ)) (y₀ : ℂ) (hy₀ : Glued P (cis θ) y₀) :
    ∀ᶠ y in 𝓝 y₀, y ∈ gluedDomain P → ∃ u ∈ U, Glued P y (fold s u) := by
  rcases eq_or_eq_reflect_of_glued hs hθ hy₀ with rfl | rfl
  · filter_upwards [hU] with y hy hyD
    exact ⟨y, hy, Or.inl (fold_of_le (hyD.1))⟩
  have hτ0 : reflect s (cis θ) ≠ 0 := div_ne_zero (cis_ne_zero s) (cis_ne_zero θ)
  have hcirc : ∀ᶠ y in 𝓝 (reflect s (cis θ)), ‖y‖ = 1 → Glued P y (reflect s y) := by
    have := eventually_mem_arc (P.refl_mem_arc hθ)
    rw [← reflect_cis hs] at this
    filter_upwards [this] with y hy h1
    obtain ⟨φ, hφ, rfl⟩ := hy h1
    exact Or.inr ⟨_, φ, hφ, rfl, by rw [P.refl_pair]; exact reflect_cis hs φ⟩
  have h2 : ∀ᶠ y in 𝓝 (reflect s (cis θ)), reflect s y ∈ U :=
    (continuousAt_reflect hτ0).eventually_mem (by rwa [reflect_reflect])
  filter_upwards [hcirc, h2] with y hyc hyU hyD
  have h1 : ‖y‖ ≤ 1 := hyD.1
  have hy0 : y ≠ 0 := (gluedDomain_subset P hyD).2
  refine ⟨reflect s y, hyU, ?_⟩
  rcases h1.lt_or_eq with h3 | h3
  · have h4 : ¬ ‖reflect s y‖ ≤ 1 := by
      rw [norm_reflect, not_le]
      exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hy0, h3⟩
    exact Or.inl (by rw [fold_of_not_le h4, reflect_reflect])
  · have h4 : ‖reflect s y‖ ≤ 1 := by rw [norm_reflect, h3, inv_one]
    rw [fold_of_le h4]
    exact hyc h3

end Fold

namespace IsGluedMap

variable {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}

/-- The continuation of a glued map is not constant near a point of the open interval. -/
private lemma continuation_not_eventually_const (h : IsGluedMap P F c) {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) {G : ℂ → ℂ}
    (hGin : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ crossingDomain (P.cut k.castSucc) (P.cut k.succ),
      G z = F z) : ¬ ∀ᶠ z in 𝓝 (cis θ), G z = G (cis θ) := by
  intro hc
  have hDo := isOpen_crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have h1 : ∀ᶠ x in 𝓝 (cis θ), ∀ᶠ y in 𝓝 x, G y = G (cis θ) := hc.eventually_nhds
  have h2 : cis θ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  have hn0 : ∀ᶠ z in 𝓝 (cis θ), z ≠ 0 := isOpen_ne.mem_nhds (cis_ne_zero θ)
  obtain ⟨x, hxb, hx, hxD, hx0⟩ := ((mem_closure_iff_frequently.1 h2).and_eventually
    (h1.and ((hDo.eventually_mem (cis_mem_crossingDomain hθ)).and hn0))).exists
  refine h.hasSimplePole.not_eventually_const hx0 (mem_ball_zero_iff.1 hxb) (G (cis θ)) ?_
  filter_upwards [hx, isOpen_ball.mem_nhds hxb, hDo.mem_nhds hxD] with y a b d
  rw [← a, hGin y ⟨ball_subset_closedBall b, d⟩]

/-- The chart at a point of an open interval. -/
private lemma exists_chart_cis (h : IsGluedMap P F c) {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) : ∃ g p, IsChart P F (cis θ) g p := by
  obtain ⟨G, hG, hGin, hGout⟩ := h.exists_continuation k
  set s := P.cut k.castSucc + P.cut (P.pair k).succ with hs
  have hDo := isOpen_crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have hD := cis_mem_crossingDomain hθ
  have hev : ∀ᶠ z in 𝓝 (cis θ),
      fold s z ∈ gluedDomain P ∧ G z = F (fold s z) ∧ (‖z‖ ≤ 1 → fold s z = z) := by
    filter_upwards [hDo.mem_nhds hD, eventually_not_node (cis_mem_gluedDomain hθ)] with z hzD hz
    by_cases h1 : ‖z‖ ≤ 1
    · rw [fold_of_le h1]
      exact ⟨⟨h1, hz.1, fun j h ↦ hz.2 ⟨j, h.symm⟩⟩,
        hGin z ⟨mem_closedBall_zero_iff.2 h1, hzD⟩, fun _ ↦ rfl⟩
    · rw [fold_of_not_le h1]
      exact ⟨mem_gluedDomain_of_norm_lt (div_ne_zero (cis_ne_zero s) hz.1) (norm_reflect_lt_one h1),
        hGout z hzD (le_of_not_ge h1), fun h2 ↦ absurd h2 h1⟩
  exact ⟨G, fold s, hG.analyticAt (hDo.mem_nhds hD), hev, eventually_fold_near hs hθ,
    exists_injOn_fold hs hθ, eventually_exists_fold hs hθ,
    h.continuation_not_eventually_const hθ hGin⟩

/-- Every point which is not the origin nor a node has a chart. -/
private lemma exists_chart (h : IsGluedMap P F c) {z : ℂ} (hz : z ∈ gluedDomain P) :
    ∃ g p, IsChart P F z g p := by
  have h0 : z ≠ 0 := (gluedDomain_subset P hz).2
  rcases (hz.1).lt_or_eq with h1 | h1
  · exact ⟨F, id, h.exists_chart_of_norm_lt h0 h1⟩
  rcases P.exists_eq_node_or_mem_arc h1 with ⟨j, rfl⟩ | ⟨k, θ, hθ, rfl⟩
  · exact absurd rfl (hz.2.2 j)
  · exact h.exists_chart_cis hθ

/-! ### Double points -/

/-- `w` is taken at two points which do not correspond to each other. -/
private def IsTwice {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (w : ℂ) : Prop :=
  ∃ z ∈ gluedDomain P, ∃ z' ∈ gluedDomain P, ¬ Glued P z z' ∧ F z = w ∧ F z' = w

/-- `w` is taken at a critical point. -/
private def IsCritValue {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (w : ℂ) : Prop :=
  ∃ z ∈ gluedDomain P, IsCrit F z ∧ F z = w

private lemma chart_apply {z₀ : ℂ} {g p : ℂ → ℂ} (hz : z₀ ∈ gluedDomain P)
    (hC : IsChart P F z₀ g p) :
    g z₀ = F z₀ := by
  obtain ⟨-, h1, h2⟩ := hC.ev.self_of_nhds
  rw [h1, h2 (hz.1)]

/-- The values near a value taken twice are taken twice. -/
private lemma eventually_of_isTwice (h : IsGluedMap P F c) {w : ℂ} (hw : IsTwice P F w) :
    ∀ᶠ v in 𝓝 w, IsTwice P F v := by
  obtain ⟨z, hz, z', hz', hne, hFz, hFz'⟩ := hw
  obtain ⟨g, p, hC⟩ := h.exists_chart hz
  obtain ⟨g', p', hC'⟩ := h.exists_chart hz'
  have hdis : Disjoint {y | Glued P z y} {y | Glued P z' y} :=
    disjoint_left.2 fun y h1 h2 ↦ hne (Glued.trans h1 (Glued.symm h2))
  obtain ⟨W, W', hW, hW', hsub, hsub', hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact (Glued.finite P z).isCompact
      (Glued.finite P z').isCompact hdis
  have key : ∀ {x : ℂ} {g p : ℂ → ℂ}, x ∈ gluedDomain P → IsChart P F x g p →
      ∀ W : Set ℂ, IsOpen W → {y | Glued P x y} ⊆ W →
      ∀ᶠ v in 𝓝 (F x), ∃ a, p a ∈ gluedDomain P ∧ F (p a) = v ∧
        ∀ y, Glued P (p a) y → y ∈ W := by
    intro x g p hx hC W hW hsub
    have h1 : ∀ᶠ a in 𝓝 x, p a ∈ gluedDomain P ∧ g a = F (p a) ∧ ∀ y, Glued P (p a) y → y ∈ W := by
      filter_upwards [hC.ev, hC.near W hW hsub] with a h1 h2 using ⟨h1.1, h1.2.1, h2⟩
    have h2 := hC.analytic.eventually_constant_or_nhds_le_map_nhds.resolve_left hC.nonconst
    rw [chart_apply hx hC] at h2
    filter_upwards [h2 (image_mem_map h1)] with v ⟨a, ha, hv⟩
    exact ⟨a, ha.1, ha.2.1 ▸ hv, ha.2.2⟩
  have h1 := key hz hC W hW hsub
  have h2 := key hz' hC' W' hW' hsub'
  rw [hFz] at h1
  rw [hFz'] at h2
  filter_upwards [h1, h2] with v ⟨a, ha, hFa, haW⟩ ⟨b, hb, hFb, hbW⟩
  refine ⟨_, ha, _, hb, fun hg ↦ ?_, hFa, hFb⟩
  exact disjoint_left.1 hd (haW _ hg) (hbW _ (Or.inl rfl))

/-- Near a critical point, the values close to the critical value are taken twice. -/
private lemma eventually_exists_pair {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hd : deriv g z₀ = 0) (hc : ¬ ∀ᶠ z in 𝓝 z₀, g z = g z₀) {U : Set ℂ} (hU : U ∈ 𝓝 z₀) :
    ∀ᶠ v in 𝓝 (g z₀), v ≠ g z₀ → ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ g a = v ∧ g b = v := by
  have hisol : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ g z₀ :=
    (hg.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hc
  obtain ⟨r, hrU, ⟨hgr, hisolr, hderivr⟩, hr⟩ :=
    (((eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds).and
      ((hg.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero hisol).and
        self_mem_nhdsWithin)).exists
  obtain ⟨δ, hδ, hcard⟩ := TauCeti.localDegree_card hr hgr hisolr hderivr
  have hA : AnalyticAt ℂ (fun ζ ↦ g ζ - g z₀) z₀ := hg.sub analyticAt_const
  have htop : analyticOrderAt (fun ζ ↦ g ζ - g z₀) z₀ ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    exact fun h ↦ hc (h.mono fun _ ↦ sub_eq_zero.1)
  have h2 : 2 ≤ analyticOrderNatAt (fun ζ ↦ g ζ - g z₀) z₀ := by
    have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun ζ ↦ g ζ - g z₀) z₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA]
      intro i hi
      interval_cases i
      · simp
      · simpa [iteratedDeriv_one, deriv_sub_const] using hd
    simpa [analyticOrderNatAt] using ENat.toNat_le_toNat hle htop
  filter_upwards [ball_mem_nhds (g z₀) hδ] with v hv hne
  obtain ⟨hfin, hn, -⟩ := hcard v hne (by rwa [mem_ball, dist_eq_norm] at hv)
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard hfin).1 (by omega)
  exact ⟨a, hrU (ball_subset_closedBall ha.1), b, hrU (ball_subset_closedBall hb.1), hab,
    ha.2, hb.2⟩

/-- The values near a critical value are critical values or are taken twice. -/
private lemma eventually_of_isCritValue (h : IsGluedMap P F c) {w : ℂ}
    (hw : IsCritValue P F w) : ∀ᶠ v in 𝓝 w, IsTwice P F v ∨ IsCritValue P F v := by
  obtain ⟨z, hz, hcrit, hFz⟩ := hw
  obtain ⟨g, p, hC⟩ := h.exists_chart hz
  have hd : deriv g z = 0 := by
    refine hcrit.deriv_eq_zero (gluedDomain_subset P hz).2 (hz.1) hC.analytic ?_
    filter_upwards [hC.ev] with x hx hx1
    rw [hx.2.1, hx.2.2 hx1]
  obtain ⟨U, hU, hinj⟩ := hC.inj
  have h1 := eventually_exists_pair hC.analytic hd hC.nonconst (inter_mem hU hC.ev)
  rw [chart_apply hz hC, hFz] at h1
  filter_upwards [h1] with v hv
  rcases eq_or_ne v w with rfl | hne
  · exact Or.inr ⟨z, hz, hcrit, hFz⟩
  obtain ⟨a, ha, b, hb, hab, hga, hgb⟩ := hv hne
  exact Or.inl ⟨_, ha.2.1, _, hb.2.1, fun hg ↦ hab (hinj a ha.1 b hb.1 hg),
    ha.2.2.1 ▸ hga, hb.2.2.1 ▸ hgb⟩

/-- The preimages of a bounded set stay away from the pole. -/
private lemma exists_lt_norm (h : IsGluedMap P F c) (M : ℝ) :
    ∃ r > 0, r < 1 ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → M < ‖F z‖ := by
  obtain ⟨hc0, f, hf, hF⟩ := h.hasSimplePole
  have hfc : ContinuousAt f 0 :=
    (hf.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have h1 : Tendsto (fun z : ℂ ↦ ‖c / z + f z‖) (𝓝[≠] 0) atTop := by
    have h2 : Tendsto (fun z : ℂ ↦ ‖c / z‖) (𝓝[≠] 0) atTop := by
      refine (Tendsto.const_mul_atTop (norm_pos_iff.2 hc0)
        (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ))).congr fun z ↦ ?_
      rw [norm_div, div_eq_mul_inv, norm_inv]
    refine tendsto_atTop_mono (fun z ↦ ?_)
      (h2.atTop_add (hfc.norm.tendsto.neg.mono_left nhdsWithin_le_nhds))
    rw [← sub_eq_add_neg]
    exact norm_sub_le_norm_add _ _
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (h1.eventually_gt_atTop M))
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun z hz0 hz ↦ ?_⟩
  rw [hF z ⟨mem_ball_zero_iff.2 (hz.trans ((min_le_right _ _).trans_lt (by norm_num))), hz0⟩]
  exact h3 (by simpa using hz.trans_le (min_le_left _ _)) hz0

/-- Limits of preimages of convergent values. -/
private lemma exists_compact_preimage (h : IsGluedMap P F c) (M : ℝ) :
    ∃ A : Set ℂ, IsCompact A ∧ A ⊆ closedBall 0 1 \ {0} ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, ‖F z‖ ≤ M → z ∈ A := by
  obtain ⟨r, hr, -, hF⟩ := h.exists_lt_norm M
  refine ⟨closedBall 0 1 \ ball 0 r, (isCompact_closedBall 0 1).inter_right
    isOpen_ball.isClosed_compl, ?_, ?_⟩
  · exact sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_ball_self hr))
  · intro z hz hM
    exact ⟨hz.1, fun h1 ↦ (hF z hz.2 (mem_ball_zero_iff.1 h1)).not_ge hM⟩

private lemma mem_gluedDomain_of_not_mem_image {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ {0})
    (hF : F z ∉ F '' range P.node) : z ∈ gluedDomain P :=
  ⟨mem_closedBall_zero_iff.1 hz.1, hz.2, fun j h ↦ hF (mem_image_of_mem F ⟨j, h.symm⟩)⟩

/-- A limit of values taken twice is taken twice or is a critical value. -/
private lemma of_mem_closure_isTwice (h : IsGluedMap P F c) {w : ℂ} (hw : w ∉ F '' range P.node)
    (hcl : w ∈ closure {v | IsTwice P F v}) : IsTwice P F w ∨ IsCritValue P F w := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose a ha b hb hne hFa hFb using hv
  obtain ⟨A, hA, hAsub, hmem⟩ := h.exists_compact_preimage (‖w‖ + 1)
  have hev : ∀ᶠ i in atTop, (a i, b i) ∈ A ×ˢ A := by
    filter_upwards [hlim.norm.eventually_le_const (lt_add_one ‖w‖)] with i hi
    exact ⟨hmem _ (gluedDomain_subset P (ha i)) (by rwa [hFa]),
      hmem _ (gluedDomain_subset P (hb i)) (by rwa [hFb])⟩
  obtain ⟨⟨z, z'⟩, ⟨hz, hz'⟩, φ, hφ, hφlim⟩ := (hA.prod hA).tendsto_subseq' hev.frequently
  have hlimF : ∀ (x : ℕ → ℂ) (y : ℂ), y ∈ A → (∀ i, x i ∈ gluedDomain P) → (∀ i, F (x i) = v i) →
      Tendsto (x ∘ φ) atTop (𝓝 y) → F y = w := by
    intro x y hy hx hFx hxy
    have h1 := (h.continuousOn y (hAsub hy)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxy, Eventually.of_forall fun i ↦ gluedDomain_subset P (hx _)⟩)
    refine tendsto_nhds_unique (h1.congr fun i ↦ ?_) (hlim.comp hφ.tendsto_atTop)
    exact hFx _
  rw [nhds_prod_eq] at hφlim
  have halim : Tendsto (a ∘ φ) atTop (𝓝 z) := hφlim.fst
  have hblim : Tendsto (b ∘ φ) atTop (𝓝 z') := hφlim.snd
  have hFz := hlimF a z hz ha hFa halim
  have hFz' := hlimF b z' hz' hb hFb hblim
  have hzD : z ∈ gluedDomain P := mem_gluedDomain_of_not_mem_image (hAsub hz) (hFz ▸ hw)
  have hz'D : z' ∈ gluedDomain P := mem_gluedDomain_of_not_mem_image (hAsub hz') (hFz' ▸ hw)
  by_cases hg : Glued P z z'
  swap
  · exact Or.inl ⟨z, hzD, z', hz'D, hg, hFz, hFz'⟩
  obtain ⟨g, p, hC⟩ := h.exists_chart hzD
  refine Or.inr ⟨z, hzD, ⟨g, hC.analytic, ?_, ?_⟩, hFz⟩
  · filter_upwards [hC.ev] with x hx hx1
    rw [hx.2.1, hx.2.2 hx1]
  by_contra hd
  obtain ⟨V, hV, hinj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hC.analytic).2 hd
  have hU := inter_mem hV hC.ev
  have h1 := halim.eventually (hC.lift _ hU z (Or.inl rfl))
  have h2 := hblim.eventually (hC.lift _ hU z' hg)
  obtain ⟨i, h3, h4⟩ := (h1.and h2).exists
  obtain ⟨u, hu, hgu⟩ := h3 (ha _)
  obtain ⟨u', hu', hgu'⟩ := h4 (hb _)
  have huu : u = u' := by
    refine hinj hu.1 hu'.1 ?_
    rw [hu.2.2.1, hu'.2.2.1, h.eq_of_glued hgu, h.eq_of_glued hgu']
    exact (hFa _).trans (hFb _).symm
  exact hne _ (Glued.trans hgu (huu ▸ Glued.symm hgu'))

/-- A limit of critical values is a critical value. -/
private lemma of_mem_closure_isCritValue (h : IsGluedMap P F c) {w : ℂ}
    (hw : w ∉ F '' range P.node) (hcl : w ∈ closure {v | IsCritValue P F v}) :
    IsCritValue P F w := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose a ha hcrit hFa using hv
  obtain ⟨A, hA, hAsub, hmem⟩ := h.exists_compact_preimage (‖w‖ + 1)
  have hev : ∀ᶠ i in atTop, a i ∈ A := by
    filter_upwards [hlim.norm.eventually_le_const (lt_add_one ‖w‖)] with i hi
    exact hmem _ (gluedDomain_subset P (ha i)) (by rwa [hFa])
  obtain ⟨z, hz, φ, hφ, halim⟩ := hA.tendsto_subseq' hev.frequently
  have hFz : F z = w := by
    have h1 := (h.continuousOn z (hAsub hz)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨halim, Eventually.of_forall fun i ↦ gluedDomain_subset P (ha _)⟩)
    refine tendsto_nhds_unique (h1.congr fun i ↦ ?_) (hlim.comp hφ.tendsto_atTop)
    exact hFa _
  have hzD : z ∈ gluedDomain P := mem_gluedDomain_of_not_mem_image (hAsub hz) (hFz ▸ hw)
  obtain ⟨g, p, hC⟩ := h.exists_chart hzD
  have hgF : ∀ᶠ x in 𝓝 z, ‖x‖ ≤ 1 → g x = F x := by
    filter_upwards [hC.ev] with x hx hx1
    rw [hx.2.1, hx.2.2 hx1]
  refine ⟨z, hzD, ⟨g, hC.analytic, hgF, ?_⟩, hFz⟩
  by_contra hd
  have h1 : ∀ᶠ x in 𝓝 z, deriv g x ≠ 0 := hC.analytic.deriv.continuousAt.eventually_ne hd
  obtain ⟨i, h2, h3, h4⟩ := (halim.eventually
    (h1.and (hC.analytic.eventually_analyticAt.and hgF.eventually_nhds))).exists
  exact h2 ((hcrit _).deriv_eq_zero (gluedDomain_subset P (ha _)).2
    (ha _).1 h3 h4)

/-- Large values are taken only once, and at regular points. -/
private lemma exists_large (h : IsGluedMap P F c) :
    ∃ M : ℝ, ∀ w : ℂ, M < ‖w‖ → ¬ (IsTwice P F w ∨ IsCritValue P F w) := by
  obtain ⟨hc0, f, hf, hF⟩ := h.hasSimplePole
  set q : ℂ → ℂ := fun z ↦ z / (c + z * f z)
  have hfa : AnalyticAt ℂ f 0 := hf.analyticAt (ball_mem_nhds 0 one_pos)
  have hden : AnalyticAt ℂ (fun z ↦ c + z * f z) 0 := analyticAt_const.add (analyticAt_id.mul hfa)
  have hq : AnalyticAt ℂ q 0 := analyticAt_id.div hden (by simpa using hc0)
  have hqd : deriv q 0 ≠ 0 := by
    have h1 : HasDerivAt q ((1 * (c + 0 * f 0) - 0 * (1 * f 0 + 0 * deriv f 0)) /
        (c + 0 * f 0) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div
        (((hasDerivAt_id (0 : ℂ)).mul hfa.differentiableAt.hasDerivAt).const_add c)
        (by simpa using hc0)
    rw [h1.deriv]
    simp [hc0]
  obtain ⟨V, hV, hinj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hq).2 hqd
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ V ∧ deriv q z ≠ 0 ∧ AnalyticAt ℂ q z ∧
      c + z * f z ≠ 0 ∧ z ∈ ball (0 : ℂ) 1 := by
    have h1 := hq.deriv.continuousAt.eventually_ne hqd
    have h2 := hden.continuousAt.eventually_ne (by simpa using hc0 : c + 0 * f 0 ≠ 0)
    filter_upwards [hV, h1, hq.eventually_analyticAt, h2, ball_mem_nhds 0 one_pos]
      with z a b d e g using ⟨a, b, d, e, g⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  obtain ⟨s, hs, hs1, -⟩ := h.exists_lt_norm 0
  set t := min r s
  have ht : 0 < t := lt_min hr hs
  have ht1 : t < 1 := (min_le_right _ _).trans_lt hs1
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_right
    (isOpen_ball (x := (0 : ℂ)) (ε := t)).isClosed_compl) |>.exists_bound_of_continuousOn
    (h.continuousOn.mono
      (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_ball_self ht))))
  have hsmall : ∀ z ∈ gluedDomain P, M < ‖F z‖ → ‖z‖ < t := by
    intro z hz hFz
    by_contra h1
    exact (hM z ⟨mem_closedBall_zero_iff.2 hz.1, fun h2 ↦ h1 (mem_ball_zero_iff.1 h2)⟩).not_gt hFz
  have hFq : ∀ z : ℂ, z ≠ 0 → ‖z‖ < t → F z = (q z)⁻¹ := by
    intro z hz0 hz
    rw [hF z ⟨mem_ball_zero_iff.2 (hz.trans ht1), hz0⟩]
    simp only [q, inv_div]
    field_simp
  have hmem : ∀ z : ℂ, ‖z‖ < t → z ∈ ball (0 : ℂ) r := fun z hz ↦
    mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))
  refine ⟨M, fun w hw hcase ↦ ?_⟩
  rcases hcase with ⟨z, hz, z', hz', hne, hFz, hFz'⟩ | ⟨z, hz, hcrit, hFz⟩
  · have h1 := hsmall z hz (by rwa [hFz])
    have h2 := hsmall z' hz' (by rwa [hFz'])
    refine hne (Or.inl (hinj (hball z' (hmem z' h2)).1 (hball z (hmem z h1)).1 ?_))
    rw [← inv_inj, ← hFq z' (gluedDomain_subset P hz').2 h2,
      ← hFq z (gluedDomain_subset P hz).2 h1, hFz, hFz']
  · have h1 := hsmall z hz (by rwa [hFz])
    have hz0 : z ≠ 0 := (gluedDomain_subset P hz).2
    obtain ⟨-, hdq, hqa, hdz, -⟩ := hball z (hmem z h1)
    have hqz : q z ≠ 0 := div_ne_zero hz0 hdz
    have h2 := hcrit.deriv_eq_zero hz0 (h1.trans ht1).le
      (h.hasSimplePole.analyticAt hz0 (h1.trans ht1)) (Eventually.of_forall fun _ _ ↦ rfl)
    have h3 : F =ᶠ[𝓝 z] fun x ↦ (q x)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz0,
        continuous_norm.tendsto z |>.eventually_lt_const h1] with x a b using hFq x a b
    rw [h3.deriv_eq, (hqa.differentiableAt.hasDerivAt.fun_inv hqz).deriv] at h2
    exact div_ne_zero (neg_ne_zero.2 hdq) (pow_ne_zero 2 hqz) h2

private lemma compl_image_nodes (P : NestedPartition n) (F : ℂ → ℂ) :
    IsPreconnected (F '' range P.node)ᶜ := by
  refine (Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((finite_range P.node).image F).countable).isConnected.isPreconnected
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

/-- **No double points.** Outside the images of the nodes, no value is taken twice or at a
critical point. -/
private lemma not_isTwice (h : IsGluedMap P F c) {w : ℂ} (hw : w ∉ F '' range P.node) :
    ¬ (IsTwice P F w ∨ IsCritValue P F w) := by
  set B := {v | IsTwice P F v ∨ IsCritValue P F v} with hB
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
    rcases hv with hv | hv
    · exact (h.eventually_of_isTwice hv).mono fun _ ↦ Or.inl
    · exact h.eventually_of_isCritValue hv
  have hcl : ∀ v ∈ (F '' range P.node)ᶜ, v ∈ closure B → v ∈ B := by
    intro v hv hcl
    rw [hB, ofPred_or, closure_union] at hcl
    rcases hcl with hcl | hcl
    · exact h.of_mem_closure_isTwice hv hcl
    · exact Or.inr (h.of_mem_closure_isCritValue hv hcl)
  intro hwB
  obtain ⟨M, hM⟩ := h.exists_large
  have hbig : ∃ v ∈ (F '' range P.node)ᶜ, v ∈ (closure B)ᶜ := by
    obtain ⟨R, hR⟩ := ((finite_range P.node).image F).isBounded.exists_norm_le
    set v : ℂ := ((|R| + |M| + 2 : ℝ) : ℂ) with hv
    have hvn : ‖v‖ = |R| + |M| + 2 := by
      rw [hv, norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨v, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have := hR v h1
      linarith [le_abs_self R, abs_nonneg M]
    · have h2 : closure B ⊆ closedBall 0 M := by
        refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall
        exact mem_closedBall_zero_iff.2 (not_lt.1 fun hlt ↦ hM u hlt hu)
      have h3 := mem_closedBall_zero_iff.1 (h2 h1)
      linarith [le_abs_self M, abs_nonneg R]
  have hsub : (F '' range P.node)ᶜ ⊆ B ∪ (closure B)ᶜ := fun v hv ↦ by
    by_cases h1 : v ∈ closure B
    exacts [Or.inl (hcl v hv h1), Or.inr h1]
  obtain ⟨v, -, h1, h2⟩ := compl_image_nodes P F B (closure B)ᶜ hBo
    isClosed_closure.isOpen_compl hsub ⟨w, hw, hwB⟩ hbig
  exact h2 (subset_closure h1)

private lemma nhds_le_map (h : IsGluedMap P F c) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    𝓝 (F z) ≤ map F (𝓝 z) :=
  (h.hasSimplePole.analyticAt h0 h1).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (h.hasSimplePole.not_eventually_const h0 h1 _)

/-- A nonempty open subset of the punctured disc has values outside the images of the nodes. -/
private lemma exists_not_mem_image (h : IsGluedMap P F c) {O : Set ℂ} (hO : IsOpen O)
    (hsub : O ⊆ ball 0 1 \ {0}) (hne : O.Nonempty) : ∃ z ∈ O, F z ∉ F '' range P.node := by
  obtain ⟨z, hz⟩ := hne
  have h1 : F '' O ∈ 𝓝 (F z) :=
    h.nhds_le_map (hsub hz).2 (mem_ball_zero_iff.1 (hsub hz).1)
      (image_mem_map (hO.mem_nhds hz))
  obtain ⟨v, ⟨x, hx, rfl⟩, hv⟩ :=
    ((infinite_of_mem_nhds (F z) h1).sdiff ((finite_range P.node).image F)).nonempty
  exact ⟨x, hx, hv⟩

/-- Every neighbourhood of a node meets the set of the points of the punctured disc with value in a
given neighbourhood of the value at the node. -/
private lemma nonempty_preimage_near_node (h : IsGluedMap P F c) (j : Fin (2 * n)) {W T : Set ℂ}
    (hW : IsOpen W) (hζW : P.node j ∈ W) (hT : IsOpen T) (hζT : F (P.node j) ∈ T) :
    ((ball (0 : ℂ) 1 \ {0}) ∩ W ∩ F ⁻¹' T).Nonempty := by
  set ζ := P.node j
  have hζ1 : ‖ζ‖ = 1 := P.norm_node j
  have hζ0 : ζ ≠ 0 := cis_ne_zero _
  have hζm : ζ ∈ closedBall (0 : ℂ) 1 \ {0} := ⟨mem_closedBall_zero_iff.2 hζ1.le, hζ0⟩
  have h3 : ∀ᶠ x in 𝓝[closedBall 0 1 \ {0}] ζ, x ∈ W ∧ F x ∈ T :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hζW))
      ((h.continuousOn ζ hζm).eventually_mem (hT.mem_nhds hζT))
  have h4 : ∀ᶠ t : ℝ in 𝓝[<] 1, (t : ℂ) * ζ ∈ ball (0 : ℂ) 1 \ {0} := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    refine ⟨?_, mul_ne_zero (by exact_mod_cast ht.1.ne') hζ0⟩
    rw [mem_ball_zero_iff, norm_mul, hζ1, mul_one, Complex.norm_of_nonneg ht.1.le]
    exact ht.2
  have h5 : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] 1) (𝓝[closedBall 0 1 \ {0}] ζ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_ofReal_mul ζ nhdsWithin_le_nhds,
      h4.mono fun t ht ↦ ⟨ball_subset_closedBall ht.1, ht.2⟩⟩
  obtain ⟨t, h6, h7⟩ := ((h5.eventually h3).and h4).exists
  exact ⟨_, ⟨h7, h6.1⟩, h6.2⟩

/-- The value at a node is not taken at any point which is not a node. -/
private lemma ne_node (h : IsGluedMap P F c) {z : ℂ} (hz : z ∈ gluedDomain P) (j : Fin (2 * n)) :
    F z ≠ F (P.node j) := by
  intro heq
  set ζ := P.node j
  obtain ⟨g, p, hC⟩ := h.exists_chart hz
  have hclass : ¬ Glued P z ζ := by
    intro hg
    have h1 : ζ ∈ gluedDomain P := by
      rcases hg with hg | ⟨k, θ, hθ, -, hg⟩
      · rwa [hg]
      · rw [hg]
        exact cis_mem_gluedDomain (P.refl_mem_arc hθ)
    exact h1.2.2 j rfl
  obtain ⟨W, W', hW, hW', hsub, hsub', hd⟩ :=
    SeparatedNhds.of_isCompact_isCompact (Glued.finite P z).isCompact (isCompact_singleton (x := ζ))
      (disjoint_singleton_right.2 hclass)
  have h1 : ∀ᶠ a in 𝓝 z, p a ∈ gluedDomain P ∧ g a = F (p a) ∧ ∀ y, Glued P (p a) y → y ∈ W := by
    filter_upwards [hC.ev, hC.near W hW hsub] with a h1 h2 using ⟨h1.1, h1.2.1, h2⟩
  have h2 := hC.analytic.eventually_constant_or_nhds_le_map_nhds.resolve_left hC.nonconst
  rw [chart_apply hz hC, heq] at h2
  obtain ⟨T, hT, hTo, hζT⟩ := _root_.mem_nhds_iff.1 (h2 (image_mem_map h1))
  -- points of the disc near the node with value in `T`
  set O := (ball (0 : ℂ) 1 \ {0}) ∩ W' ∩ F ⁻¹' T with hO
  have hOo : IsOpen O := by
    have ho : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hc : ContinuousOn F (ball 0 1 \ {0}) :=
      h.continuousOn.mono (sdiff_subset_sdiff_left ball_subset_closedBall)
    rw [hO, inter_assoc, inter_comm W', ← inter_assoc]
    exact (hc.isOpen_inter_preimage ho hTo).inter hW'
  have hOne : O.Nonempty :=
    h.nonempty_preimage_near_node j hW' (hsub' rfl) hTo hζT
  obtain ⟨x, hx, hFx⟩ := h.exists_not_mem_image hOo (fun x hx ↦ hx.1.1) hOne
  obtain ⟨a, ha, hga⟩ := hT hx.2
  have hxD : x ∈ gluedDomain P := mem_gluedDomain_of_norm_lt hx.1.1.2 (mem_ball_zero_iff.1 hx.1.1.1)
  refine h.not_isTwice hFx (Or.inl ⟨x, hxD, p a, ha.1, fun hg ↦ ?_, rfl, ha.2.1 ▸ hga⟩)
  exact disjoint_left.1 hd (ha.2.2 x (Glued.symm hg)) hx.1.2

/-- A glued map identifies only the points which correspond to each other. -/
private lemma glued_of_eq (h : IsGluedMap P F c) {z z' : ℂ} (hz : z ∈ gluedDomain P)
    (hz' : z' ∈ gluedDomain P)
    (heq : F z = F z') : Glued P z z' := by
  have hw : F z ∉ F '' range P.node := by
    rintro ⟨_, ⟨j, rfl⟩, h1⟩
    exact h.ne_node hz j h1.symm
  by_contra hne
  exact h.not_isTwice hw (Or.inl ⟨z, hz, z', hz', hne, rfl, heq.symm⟩)

/-- A glued map is injective in the punctured disc. -/
theorem injOn (h : IsGluedMap P F c) : InjOn F (ball 0 1 \ {0}) := by
  intro z hz z' hz' heq
  have h1 := mem_ball_zero_iff.1 hz.1
  exact ((h.glued_of_eq (mem_gluedDomain_of_norm_lt hz.2 h1)
    (mem_gluedDomain_of_norm_lt hz'.2 (mem_ball_zero_iff.1 hz'.1)) heq).eq_of_norm_lt h1).symm

/-- A glued map is an exterior welding map. -/
theorem isExteriorWelding (h : IsGluedMap P F c) : IsExteriorWelding P F c :=
  ⟨⟨h.hasSimplePole, h.injOn⟩, h.continuousOn, h.glue⟩

/-- On the open intervals the glued map only identifies `θ` and `τ θ`. -/
theorem eq_or_eq_refl (h : IsGluedMap P F c) {j k : Fin (2 * n)} {θ φ : ℝ} (hθ : θ ∈ P.arc j)
    (hφ : φ ∈ P.arc k) (heq : F (cis θ) = F (cis φ)) :
    (j = k ∧ θ = φ) ∨ (k = P.pair j ∧ φ = P.refl j θ) := by
  rcases h.glued_of_eq (cis_mem_gluedDomain hθ) (cis_mem_gluedDomain hφ) heq
    with h1 | ⟨i, ψ, hψ, h1, h2⟩
  · exact Or.inl (P.eq_of_cis_eq hθ hφ h1.symm)
  obtain ⟨rfl, rfl⟩ := P.eq_of_cis_eq hθ hψ h1
  obtain ⟨h3, h4⟩ := P.eq_of_cis_eq hφ (P.refl_mem_arc hθ) h2
  exact Or.inr ⟨h3, h4⟩

/-- The value at a node is not taken on the open intervals. -/
theorem node_ne (h : IsGluedMap P F c) (j : Fin (2 * n)) {k : Fin (2 * n)} {θ : ℝ}
    (hθ : θ ∈ P.arc k) : F (P.node j) ≠ F (cis θ) :=
  (h.ne_node (cis_mem_gluedDomain hθ) j).symm

/-- The values of `F` on the closed disc without the origin fill the plane. -/
private lemma surjOn (h : IsGluedMap P F c) : SurjOn F (closedBall 0 1 \ {0}) univ := by
  set C := F '' (closedBall 0 1 \ {0})
  have hCc : IsClosed C := by
    refine isClosed_of_closure_subset fun w hw ↦ ?_
    obtain ⟨A, hA, hAsub, hmem⟩ := h.exists_compact_preimage (‖w‖ + 1)
    have h1 : w ∈ closure (F '' A) := by
      refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
      have h2 : ∀ᶠ v in 𝓝 w, ‖v‖ ≤ ‖w‖ + 1 :=
        (continuous_norm.tendsto w).eventually_le_const (lt_add_one _)
      obtain ⟨v, ⟨hvt, hv⟩, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hw _ (inter_mem ht h2)
      exact ⟨_, hvt, x, hmem x hx hv, rfl⟩
    rw [(hA.image_of_continuousOn (h.continuousOn.mono hAsub)).isClosed.closure_eq] at h1
    exact image_mono hAsub h1
  have hopen : ∀ w ∈ C, w ∉ F '' range P.node → C ∈ 𝓝 w := by
    rintro w ⟨z, hz, rfl⟩ hw
    have hzD := mem_gluedDomain_of_not_mem_image hz hw
    obtain ⟨g, p, hch⟩ := h.exists_chart hzD
    have h1 : ∀ᶠ a in 𝓝 z, p a ∈ gluedDomain P ∧ g a = F (p a) := by
      filter_upwards [hch.ev] with a ha using ⟨ha.1, ha.2.1⟩
    have h2 := hch.analytic.eventually_constant_or_nhds_le_map_nhds.resolve_left hch.nonconst
    rw [chart_apply hzD hch] at h2
    filter_upwards [h2 (image_mem_map h1)] with v ⟨a, ha, hv⟩
    exact ⟨p a, gluedDomain_subset P ha.1, ha.2 ▸ hv⟩
  have hnodes : F '' range P.node ⊆ C := by
    refine image_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨mem_closedBall_zero_iff.2 (P.norm_node j).le, cis_ne_zero _⟩
  have hsub : (F '' range P.node)ᶜ ⊆ interior C ∪ Cᶜ := fun w hw ↦ by
    by_cases h1 : w ∈ C
    exacts [Or.inl (mem_interior_iff_mem_nhds.2 (hopen w h1 hw)), Or.inr h1]
  have hne : ((F '' range P.node)ᶜ ∩ interior C).Nonempty := by
    obtain ⟨x, hx, hFx⟩ := h.exists_not_mem_image (isOpen_ball.sdiff isClosed_singleton)
      Subset.rfl ⟨(1 / 2 : ℂ), by norm_num, by norm_num⟩
    have h1 : F x ∈ C := ⟨x, sdiff_subset_sdiff_left ball_subset_closedBall hx, rfl⟩
    exact ⟨F x, hFx, mem_interior_iff_mem_nhds.2 (hopen _ h1 hFx)⟩
  intro w _
  by_contra hw
  obtain ⟨v, -, h1, h2⟩ := compl_image_nodes P F (interior C) Cᶜ isOpen_interior
    hCc.isOpen_compl hsub hne ⟨w, fun h1 ↦ hw (hnodes h1), hw⟩
  exact h2 (interior_subset h1)

/-- The complement of the image of the disc is the image of the circle. -/
theorem image_sphere (h : IsGluedMap P F c) : F '' sphere 0 1 = omitted F := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hz'1 : ‖z'‖ < 1 := mem_ball_zero_iff.1 hz'.1
    have hz'D : z' ∈ gluedDomain P := mem_gluedDomain_of_norm_lt hz'.2 hz'1
    rcases P.exists_eq_node_or_mem_arc hz1 with ⟨j, rfl⟩ | ⟨k, θ, hθ, rfl⟩
    · exact h.ne_node hz'D j heq
    · have := (h.glued_of_eq (cis_mem_gluedDomain hθ) hz'D heq.symm).norm_eq
      rw [norm_cis] at this
      exact hz'1.ne this
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := h.surjOn (mem_univ w)
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h1 | h1
    · exact absurd ⟨z, ⟨mem_ball_zero_iff.2 h1, hz.2⟩, rfl⟩ hw
    · exact ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩

/-- The boundary values are real analytic, with derivative different from zero, on the open
intervals. -/
theorem exists_analytic (h : IsGluedMap P F c) (k : Fin (2 * n)) :
    AnalyticOnNhd ℝ (fun θ ↦ F (cis θ)) (P.arc k) ∧
      ∀ θ ∈ P.arc k, deriv (fun θ ↦ F (cis θ)) θ ≠ 0 := by
  obtain ⟨G, hG, hGin, -⟩ := h.exists_continuation k
  have hDo := isOpen_crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have key : ∀ θ ∈ P.arc k,
      AnalyticAt ℝ (fun θ ↦ F (cis θ)) θ ∧ deriv (fun θ ↦ F (cis θ)) θ ≠ 0 := by
    intro θ hθ
    have hD := cis_mem_crossingDomain hθ
    have hGa : AnalyticAt ℂ G (cis θ) := hG.analyticAt (hDo.mem_nhds hD)
    have hcis : AnalyticAt ℝ cis θ :=
      (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
        ((ofRealCLM.analyticAt θ).mul analyticAt_const)
    have he : (fun θ ↦ F (cis θ)) =ᶠ[𝓝 θ] fun θ ↦ G (cis θ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ, continuous_cis.continuousAt.eventually_mem
        (hDo.mem_nhds hD)] with t _ ht
      exact (hGin _ ⟨mem_closedBall_zero_iff.2 (norm_cis t).le, ht⟩).symm
    refine ⟨(hGa.restrictScalars.comp hcis).congr he.symm, ?_⟩
    have hd : HasDerivAt cis (cis θ * I) θ := by
      have := (((hasDerivAt_id (θ : ℂ)).mul_const I).cexp).comp_ofReal
      simp only [id_eq, one_mul] at this
      exact this
    have h1 := hGa.differentiableAt.hasDerivAt.comp θ hd
    rw [he.deriv_eq, show (fun θ ↦ G (cis θ)) = G ∘ cis from rfl, h1.deriv]
    refine mul_ne_zero (fun h0 ↦ ?_) (mul_ne_zero (cis_ne_zero θ) I_ne_zero)
    have hw : F (cis θ) ∉ F '' range P.node := by
      rintro ⟨_, ⟨j, rfl⟩, h2⟩
      exact h.node_ne j hθ h2
    refine h.not_isTwice hw (Or.inr ⟨_, cis_mem_gluedDomain hθ, ⟨G, hGa, ?_, h0⟩, rfl⟩)
    filter_upwards [hDo.mem_nhds hD] with x hx hx1
    exact hGin x ⟨mem_closedBall_zero_iff.2 hx1, hx⟩
  exact ⟨fun θ hθ ↦ (key θ hθ).1, fun θ hθ ↦ (key θ hθ).2⟩

/-- The image of the circle has measure zero. -/
theorem volume_omitted (h : IsGluedMap P F c) : volume (omitted F) = 0 := by
  have h1 : omitted F ⊆ F '' range P.node ∪ ⋃ k, F '' (cis '' P.arc k) := by
    rw [← h.image_sphere]
    rintro _ ⟨z, hz, rfl⟩
    rcases P.exists_eq_node_or_mem_arc (mem_sphere_zero_iff_norm.1 hz) with
      ⟨j, rfl⟩ | ⟨k, θ, hθ, rfl⟩
    · exact Or.inl (mem_image_of_mem F (mem_range_self j))
    · exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem F (mem_image_of_mem cis hθ)⟩)
  refine measure_mono_null h1 (measure_union_null
    (((finite_range P.node).image F).measure_zero _) (measure_iUnion_null fun k ↦ ?_))
  obtain ⟨G, hG, hGin, -⟩ := h.exists_continuation k
  have hsub : cis '' P.arc k ⊆ crossingDomain (P.cut k.castSucc) (P.cut k.succ) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact cis_mem_crossingDomain hθ
  have he : F '' (cis '' P.arc k) = G '' (cis '' P.arc k) := by
    refine image_congr fun z hz ↦ (hGin z ⟨?_, hsub hz⟩).symm
    obtain ⟨θ, -, rfl⟩ := hz
    exact mem_closedBall_zero_iff.2 (norm_cis θ).le
  rw [he]
  refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hG.restrictScalars ℝ).mono hsub) (measure_mono_null ?_ (Measure.addHaar_sphere volume 0 1))
  rintro _ ⟨θ, -, rfl⟩
  exact mem_sphere_zero_iff_norm.2 (norm_cis θ)

/-- The complement of the image of the disc has no interior points. -/
theorem interior_omitted (h : IsGluedMap P F c) : interior (omitted F) = ∅ :=
  Measure.interior_eq_empty_of_null h.volume_omitted

/-- A function holomorphic in the disc and continuous up to the circle which is not constant on the
closed disc is not constant near any point of the disc. -/
private lemma not_eventually_const_of_ne {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hcont : ContinuousOn H (closedBall 0 1))
    (hne : ¬ ∀ z ∈ closedBall (0 : ℂ) 1, H z = H 0) :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ¬ ∀ᶠ x in 𝓝 z, H x = a := by
  intro z hz a ha
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have h1 := (hH.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball 0 1).isPreconnected hz ha
  have h2 : EqOn H (fun _ ↦ a) (closedBall 0 1) :=
    h1.of_subset_closure hcont continuousOn_const ball_subset_closedBall
      (closure_ball (0 : ℂ) one_ne_zero).symm.subset
  exact hne fun x hx ↦ (h2 hx).trans (h2 h0).symm

/-- The frontier of the image of the closed disc by a glued holomorphic function is contained in the
image of the nodes: the open mapping theorem, in the disc and across the arcs. -/
private lemma frontier_image_subset_of_glued {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hcont : ContinuousOn H (closedBall 0 1))
    (hglue : ∀ k, ∀ θ ∈ P.arc k, H (cis (P.refl k θ)) = H (cis θ))
    (hnc : ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ¬ ∀ᶠ x in 𝓝 z, H x = a) :
    frontier (H '' closedBall 0 1) ⊆ H '' range P.node := by
  have hHa : AnalyticOnNhd ℂ H (ball 0 1) := hH.analyticOnNhd isOpen_ball
  have hKc : IsCompact (H '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hcont
  intro y hy
  rw [hKc.isClosed.frontier_eq] at hy
  obtain ⟨⟨z, hz, rfl⟩, hyi⟩ := hy
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
    have h2 := (hHa z hzb).eventually_constant_or_nhds_le_map_nhds.resolve_left (hnc z hzb _)
    refine absurd (mem_interior_iff_mem_nhds.2 ?_) hyi
    refine mem_of_superset (h2 (image_mem_map (isOpen_ball.mem_nhds hzb))) ?_
    exact image_mono ball_subset_closedBall
  rcases P.exists_eq_node_or_mem_arc h1 with ⟨j, rfl⟩ | ⟨k, θ, hθ, rfl⟩
  · exact mem_image_of_mem H (mem_range_self j)
  obtain ⟨G, hG, hGin, hGout⟩ := exists_crossing_of_differentiableOn hH hcont (hglue k)
  have hDo := isOpen_crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have hD := cis_mem_crossingDomain hθ
  have hGa : AnalyticAt ℂ G (cis θ) := hG.analyticAt (hDo.mem_nhds hD)
  have hGz : G (cis θ) = H (cis θ) := hGin _ ⟨hz, hD⟩
  have hGc : ¬ ∀ᶠ x in 𝓝 (cis θ), G x = G (cis θ) := by
    intro hc
    have h2 : cis θ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact hz
    obtain ⟨x, hxb, hx, hxD⟩ := ((mem_closure_iff_frequently.1 h2).and_eventually
      (hc.eventually_nhds.and (hDo.eventually_mem hD))).exists
    refine hnc x hxb (G (cis θ)) ?_
    filter_upwards [hx, isOpen_ball.mem_nhds hxb, hDo.mem_nhds hxD] with y a b d
    rw [← a, hGin y ⟨ball_subset_closedBall b, d⟩]
  have h2 := hGa.eventually_constant_or_nhds_le_map_nhds.resolve_left hGc
  rw [hGz] at h2
  refine absurd (mem_interior_iff_mem_nhds.2 ?_) hyi
  refine mem_of_superset (h2 (image_mem_map (hDo.mem_nhds hD))) ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total ‖x‖ 1 with h3 | h3
  · have h4 := mem_closedBall_zero_iff.2 h3
    exact ⟨x, h4, (hGin x ⟨h4, hx⟩).symm⟩
  · refine ⟨_, mem_closedBall_zero_iff.2 ?_, (hGout x hx h3).symm⟩
    rw [norm_div, norm_cis, one_div]
    exact inv_le_one_of_one_le₀ h3

/-- A function holomorphic in the disc, continuous up to the circle and glued is constant. -/
private lemma eq_const_of_glued {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (hcont : ContinuousOn H (closedBall 0 1))
    (hglue : ∀ k, ∀ θ ∈ P.arc k, H (cis (P.refl k θ)) = H (cis θ)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, H z = H 0 := by
  by_contra hne
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hnc := not_eventually_const_of_ne hH hcont hne
  set K := H '' closedBall 0 1
  have hKc : IsCompact K := (isCompact_closedBall 0 1).image_of_continuousOn hcont
  have hKf : K.Finite := finite_of_finite_frontier hKc
    (((finite_range P.node).image H).subset (frontier_image_subset_of_glued hH hcont hglue hnc))
  have hKp : IsPreconnected K := (convex_closedBall 0 1).isPreconnected.image H hcont
  have hsub : K.Subsingleton := by
    by_contra hs
    exact hKp.infinite_of_nontrivial (not_subsingleton_iff.1 hs) hKf
  exact hne fun z hz ↦ hsub (mem_image_of_mem H hz) (mem_image_of_mem H h0)

/-- **Uniqueness.** Two glued maps for the same partition differ by an affine map. -/
theorem unique {G : ℂ → ℂ} {d : ℂ} (hF : IsGluedMap P F c) (hG : IsGluedMap P G d) :
    ∃ b : ℂ, ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, G z = d / c * F z + b := by
  obtain ⟨hc0, f, hf, hFf⟩ := hF.hasSimplePole
  obtain ⟨-, f', hf', hGf⟩ := hG.hasSimplePole
  let H : ℂ → ℂ := Function.update (fun z ↦ G z - d / c * F z) 0 (f' 0 - d / c * f 0)
  have hHne : ∀ z : ℂ, z ≠ 0 → H z = G z - d / c * F z := fun z hz ↦
    Function.update_of_ne hz _ _
  have hHb : EqOn H (fun z ↦ f' z - d / c * f z) (ball 0 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · exact Function.update_self ..
    rw [hHne z h0, hFf z ⟨hz, h0⟩, hGf z ⟨hz, h0⟩]
    field_simp
    ring
  have hHd : DifferentiableOn ℂ H (ball 0 1) := (hf'.sub (hf.const_mul _)).congr hHb
  have hHc : ContinuousOn H (closedBall 0 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · exact (hHd.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt.continuousWithinAt
    have h1 : ContinuousWithinAt (fun z ↦ G z - d / c * F z) (closedBall 0 1 \ {0}) z :=
      (hG.continuousOn z ⟨hz, h0⟩).sub ((hF.continuousOn z ⟨hz, h0⟩).const_mul _)
    have h2 : closedBall (0 : ℂ) 1 \ {0} ∈ 𝓝[closedBall 0 1] z :=
      inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds h0)
    refine (h1.mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq ?_ (hHne z h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with x hx
    exact hHne x hx
  have hHg : ∀ k, ∀ θ ∈ P.arc k, H (cis (P.refl k θ)) = H (cis θ) := by
    intro k θ hθ
    rw [hHne _ (cis_ne_zero _), hHne _ (cis_ne_zero _), hF.glue k θ hθ, hG.glue k θ hθ]
  refine ⟨H 0, fun z hz ↦ ?_⟩
  rw [← eq_const_of_glued hHd hHc hHg z hz.1, hHne z hz.2]
  ring

end IsGluedMap

/-- An exterior welding map is a glued map. -/
lemma IsExteriorWelding.isGluedMap {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsExteriorWelding P F c) : IsGluedMap P F c :=
  ⟨h.hasSimplePole, h.continuousOn, h.glue⟩

end PolyaTchebotarev
