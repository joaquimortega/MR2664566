/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.LocalModel
public import PolyaTchebotarev.Extremal.Crossing
public import PolyaTchebotarev.Welding.Univalence

/-!
# The partition of an extremal continuum

From the differential equation to the nested partition (Theorem 1.1 of J. Ortega-Cerdà and
B. Pridhnani, *The Pólya–Tchebotaröv problem*): if `F` is a solution of Goluzin's differential
equation, continuous up to the circle, then `F` is the welding map of a nested partition whose
nodes are the points of the circle that are sent to `E` or to the zeros of `P`, and whose leaves are
sent to points of `E` that are not zeros of `P` (`IsGoluzinMap.exists_partition`).

The proof orders the finitely many such points along the circle. Each point of an open arc between
them has exactly one partner with the same value. On each arc the partner is a reflection
`θ ↦ s - θ` modulo `2π` (`exists_reflection`). The arc that contains the image and the real constant
`s` are found from the midpoint of the arc (`exists_reflected_arc`). The arcs are then paired, and
the pairs are nested by `IsExteriorMap.not_crossing`.

See `blueprint/M15_Extraction.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The elements of a finite set `A` of reals in a period `[α, α + 2π)` that contains `α`, in
increasing order, followed by `α + 2π`, subdivide the period in open arcs that do not meet `A`. -/
private lemma exists_strictMono_period {α : ℝ} {A : Finset ℝ} (hαA : α ∈ A)
    (hA : ∀ θ ∈ A, θ ∈ Ico α (α + 2 * π)) :
    ∃ (N : ℕ) (cut : Fin (N + 1) → ℝ), StrictMono cut ∧ cut (Fin.last N) = cut 0 + 2 * π ∧
      cut 0 = α ∧ (∀ k : Fin N, cut k.castSucc ∈ A) ∧ (∀ θ ∈ A, ∃ k : Fin N, cut k.castSucc = θ) ∧
      (∀ k : Fin N, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ), θ ∈ Ico α (α + 2 * π) ∧ θ ∉ A) ∧
      ∀ θ ∈ Ico α (α + 2 * π), θ ∉ A → ∃ k : Fin N, θ ∈ Ioo (cut k.castSucc) (cut k.succ) := by
  set N := A.card with hN
  have hN0 : 0 < N := Finset.card_pos.2 ⟨α, hαA⟩
  set e := A.orderEmbOfFin hN.symm with he
  have heA : ∀ i, e i ∈ A := fun i ↦ A.orderEmbOfFin_mem _ i
  have hAe : ∀ θ ∈ A, ∃ i, e i = θ := by
    intro θ hθ
    rw [← Set.mem_range, he, Finset.range_orderEmbOfFin]
    exact hθ
  have he0 : e ⟨0, hN0⟩ = α := by
    obtain ⟨j, hj⟩ := hAe α hαA
    refine le_antisymm ?_ (hA _ (heA _)).1
    rw [← hj]
    exact e.monotone (Fin.le_def.2 (Nat.zero_le _))
  set cut : Fin (N + 1) → ℝ := Fin.snoc e (α + 2 * π) with hcut
  have hc : ∀ i : Fin N, cut i.castSucc = e i := fun i ↦ by rw [hcut, Fin.snoc_castSucc]
  have hl : cut (Fin.last N) = α + 2 * π := by rw [hcut, Fin.snoc_last]
  have h00 : cut 0 = α := by
    rw [← he0, ← hc]
    rfl
  have hmono : StrictMono cut := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    rw [hc]
    rcases i.succ.eq_castSucc_or_eq_last with ⟨j, hj⟩ | hj
    · rw [hj, hc]
      refine e.strictMono ?_
      rw [← Fin.castSucc_lt_castSucc_iff, ← hj]
      exact Fin.castSucc_lt_succ
    · rw [hj, hl]
      exact (hA _ (heA i)).2
  have hge : ∀ i, α ≤ cut i := fun i ↦ h00 ▸ hmono.monotone (Fin.zero_le _)
  have hle : ∀ i, cut i ≤ α + 2 * π := fun i ↦ hl ▸ hmono.monotone (Fin.le_last _)
  refine ⟨N, cut, hmono, by rw [hl, h00], h00, fun k ↦ (hc k).symm ▸ heA k, ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨i, hi⟩ := hAe θ hθ
    exact ⟨i, by rw [hc, hi]⟩
  · intro k θ hθ
    refine ⟨⟨(hge _).trans hθ.1.le, hθ.2.trans_le (hle _)⟩, fun hθA ↦ ?_⟩
    obtain ⟨j, hj⟩ := hAe θ hθA
    rw [← hj, ← hc] at hθ
    have h1 := Fin.castSucc_lt_castSucc_iff.1 (hmono.lt_iff_lt.1 hθ.1)
    have h2 := Fin.le_castSucc_iff.2 (hmono.lt_iff_lt.1 hθ.2)
    exact absurd (Fin.castSucc_le_castSucc_iff.1 h2) (not_le.2 h1)
  · intro θ hθ hθA
    set S := Finset.univ.filter (fun k : Fin N ↦ cut k.castSucc ≤ θ)
    have hS : S.Nonempty := by
      refine ⟨⟨0, hN0⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hc, he0]
      exact hθ.1
    set k := S.max' hS
    have hk1 : cut k.castSucc ≤ θ := (Finset.mem_filter.1 (S.max'_mem hS)).2
    refine ⟨k, lt_of_le_of_ne hk1 fun h1 ↦ ?_, ?_⟩
    · exact hθA (h1 ▸ (hc k).symm ▸ heA k)
    · rcases k.succ.eq_castSucc_or_eq_last with ⟨j, hj⟩ | hj
      · rw [hj]
        by_contra h1
        have h2 : j ≤ k := S.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h1⟩)
        have h3 : k.castSucc < j.castSucc := hj ▸ Fin.castSucc_lt_succ
        exact absurd (Fin.castSucc_lt_castSucc_iff.1 h3) (not_lt.2 h2)
      · rw [hj, hl]
        exact hθ.2

/-- The points of a finite subset `Z` of the circle, ordered along one turn: they cut the circle
in open arcs that do not meet `Z`. -/
private lemma exists_cuts {Z : Set ℂ} (hZ : Z.Finite) (hne : Z.Nonempty)
    (hZn : ∀ ζ ∈ Z, ‖ζ‖ = 1) :
    ∃ (N : ℕ) (cut : Fin (N + 1) → ℝ), StrictMono cut ∧ cut (Fin.last N) = cut 0 + 2 * π ∧
      (∀ i, cis (cut i) ∈ Z) ∧ (∀ ζ ∈ Z, ∃ k : Fin N, ζ = cis (cut k.castSucc)) ∧
      (∀ k : Fin N, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ), cis θ ∉ Z) ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ∉ Z →
        ∃ k : Fin N, ∃ θ ∈ Ioo (cut k.castSucc) (cut k.succ), ζ = cis θ := by
  have hπ := Real.two_pi_pos
  obtain ⟨ζ₀, hζ₀⟩ := hne
  set α := ζ₀.arg
  set arg' : ℂ → ℝ := fun ζ ↦ toIcoMod hπ α ζ.arg with harg'
  have hmem : ∀ ζ, arg' ζ ∈ Ico α (α + 2 * π) := fun ζ ↦ toIcoMod_mem_Ico hπ _ _
  have hcis : ∀ ζ : ℂ, ‖ζ‖ = 1 → cis (arg' ζ) = ζ := fun ζ hζ ↦ by
    refine (cis_eq_cis_iff.2 ⟨-toIcoDiv hπ α ζ.arg, ?_⟩).trans (cis_arg_of_norm_eq_one hζ)
    rw [harg']
    simp only [toIcoMod, zsmul_eq_mul, Int.cast_neg]
    ring
  set A : Finset ℝ := hZ.toFinset.image arg'
  have hAZ : ∀ θ ∈ A, θ ∈ Ico α (α + 2 * π) ∧ cis θ ∈ Z := by
    intro θ hθ
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.1 hθ
    rw [hZ.mem_toFinset] at hζ
    exact ⟨hmem ζ, (hcis ζ (hZn ζ hζ)).symm ▸ hζ⟩
  have hZA : ∀ θ ∈ Ico α (α + 2 * π), cis θ ∈ Z → θ ∈ A := by
    intro θ hθ hθZ
    refine Finset.mem_image.2 ⟨cis θ, hZ.mem_toFinset.2 hθZ, ?_⟩
    exact cis_injOn_Ico α (hmem _) hθ (hcis _ (norm_cis θ))
  have hαA : α ∈ A := by
    refine hZA α ⟨le_rfl, by linarith⟩ ?_
    rwa [show cis α = ζ₀ from cis_arg_of_norm_eq_one (hZn ζ₀ hζ₀)]
  obtain ⟨N, cut, hmono, hlast, h00, hcutA, hsurj, harc, hcov⟩ :=
    exists_strictMono_period hαA fun θ hθ ↦ (hAZ θ hθ).1
  refine ⟨N, cut, hmono, hlast, fun i ↦ ?_, fun ζ hζ ↦ ?_,
    fun k θ hθ hθZ ↦ (harc k θ hθ).2 (hZA θ (harc k θ hθ).1 hθZ), fun ζ hζ hζZ ↦ ?_⟩
  · rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
    · exact (hAZ _ (hcutA j)).2
    · rw [hlast, h00, cis_add_two_pi]
      exact (hAZ _ hαA).2
  · obtain ⟨k, hk⟩ := hsurj (arg' ζ) (Finset.mem_image_of_mem _ (hZ.mem_toFinset.2 hζ))
    exact ⟨k, by rw [hk, hcis ζ (hZn ζ hζ)]⟩
  · have hθA : arg' ζ ∉ A := fun h ↦ hζZ (hcis ζ hζ ▸ (hAZ _ h).2)
    obtain ⟨k, hk⟩ := hcov _ (hmem ζ) hθA
    exact ⟨k, arg' ζ, hk, (hcis ζ hζ).symm⟩

/-- The arcs of a subdivision of one turn lie in the turn, and two of them that meet are equal. -/
private lemma arcs_disjoint {N : ℕ} {cut : Fin (N + 1) → ℝ} (hcut : StrictMono cut)
    {j k : Fin N} {θ : ℝ} (hj : θ ∈ Ioo (cut j.castSucc) (cut j.succ))
    (hk : θ ∈ Ioo (cut k.castSucc) (cut k.succ)) : j = k := by
  have h1 := Fin.le_castSucc_iff.2 (hcut.lt_iff_lt.1 (hj.1.trans hk.2))
  have h2 := Fin.le_castSucc_iff.2 (hcut.lt_iff_lt.1 (hk.1.trans hj.2))
  exact le_antisymm (Fin.castSucc_le_castSucc_iff.1 h1) (Fin.castSucc_le_castSucc_iff.1 h2)

/-- Two arguments in the arcs of one turn with the same point of the circle are equal. -/
private lemma eq_of_cis_eq {N : ℕ} {cut : Fin (N + 1) → ℝ} (hcut : StrictMono cut)
    (hlast : cut (Fin.last N) = cut 0 + 2 * π) {j k : Fin N} {θ φ : ℝ}
    (hθ : θ ∈ Ioo (cut j.castSucc) (cut j.succ)) (hφ : φ ∈ Ioo (cut k.castSucc) (cut k.succ))
    (h : cis θ = cis φ) : θ = φ := by
  have hmem : ∀ (i : Fin N) (x : ℝ), x ∈ Ioo (cut i.castSucc) (cut i.succ) →
      x ∈ Ico (cut 0) (cut 0 + 2 * π) := fun i x hx ↦
    ⟨(hcut.monotone (Fin.zero_le _)).trans hx.1.le,
      hlast ▸ hx.2.trans_le (hcut.monotone (Fin.le_last _))⟩
  exact cis_injOn_Ico _ (hmem j θ hθ) (hmem k φ hφ) h

/-- A point of the circle over a value that is neither in `E` nor a root of `P` has at most one
partner. -/
private lemma partner_unique {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {θ : ℝ}
    (hE : F (cis θ) ∉ E) (hP : ¬ P.IsRoot (F (cis θ))) {a b : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (haF : F a = F (cis θ)) (hbF : F b = F (cis θ)) (haθ : a ≠ cis θ)
    (hbθ : b ≠ cis θ) : a = b := by
  obtain ⟨φ, -, hφ, -⟩ := h.exists_partner hcont hE hP
  have key : ∀ x : ℂ, ‖x‖ = 1 → F x = F (cis θ) → x ≠ cis θ → x = cis φ := by
    intro x hx hxF hxθ
    have : x ∈ ({cis θ, cis φ} : Set ℂ) := hφ ▸ ⟨mem_sphere_zero_iff_norm.2 hx, hxF⟩
    exact this.resolve_left hxθ
  rw [key a ha haF haθ, key b hb hbF hbθ]

/-- On an arc where `F` does not meet `E` nor the roots of `P`, the partner is a reflection. -/
private lemma exists_reflection {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {a b : ℝ}
    (hab : a < b) (hZ : ∀ θ ∈ Ioo a b, F (cis θ) ∉ E ∧ ¬ P.IsRoot (F (cis θ))) :
    ∃ s : ℝ, ∀ θ ∈ Ioo a b, F (cis (s - θ)) = F (cis θ) ∧ cis (s - θ) ≠ cis θ := by
  have hex : ∀ θ : ℝ, ∃ ξ : ℂ, θ ∈ Ioo a b → ‖ξ‖ = 1 ∧ F ξ = F (cis θ) ∧ ξ ≠ cis θ := by
    intro θ
    by_cases hθ : θ ∈ Ioo a b
    swap
    · exact ⟨0, fun h1 ↦ absurd h1 hθ⟩
    obtain ⟨φ, hne, hφ, -⟩ := h.exists_partner hcont (hZ θ hθ).1 (hZ θ hθ).2
    have h1 : cis φ ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = F (cis θ)} := hφ ▸ Or.inr rfl
    exact ⟨cis φ, fun _ ↦ ⟨norm_cis φ, h1.2, hne⟩⟩
  choose τ hτ using hex
  set g : ℝ → ℂ := fun θ ↦ cis θ * τ θ with hg
  have hloc : ∀ θ ∈ Ioo a b, ∀ᶠ x in 𝓝 θ, g x = g θ := by
    intro θ hθ
    obtain ⟨φ, hne, hφ, hev⟩ := h.exists_partner hcont (hZ θ hθ).1 (hZ θ hθ).2
    have h1 : cis φ ∈ {ζ ∈ sphere (0 : ℂ) 1 | F ζ = F (cis θ)} := hφ ▸ Or.inr rfl
    have hτθ : τ θ = cis φ := partner_unique h hcont (hZ θ hθ).1 (hZ θ hθ).2 (hτ θ hθ).1
      (norm_cis φ) (hτ θ hθ).2.1 h1.2 (hτ θ hθ).2.2 hne
    have hne' : ∀ᶠ t in 𝓝 (0 : ℝ), cis (φ - t) ≠ cis (θ + t) := by
      have hc1 : Continuous fun t ↦ cis (φ - t) := continuous_cis.comp (by fun_prop)
      have hc2 : Continuous fun t ↦ cis (θ + t) := continuous_cis.comp (by fun_prop)
      refine (isOpen_ne_fun hc1 hc2).mem_nhds ?_
      simpa using hne
    have hin : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t ∈ Ioo a b := by
      have : Continuous fun t ↦ θ + t := by fun_prop
      refine (isOpen_Ioo.preimage this).mem_nhds ?_
      simpa using hθ
    have key : ∀ᶠ t in 𝓝 (0 : ℝ), g (θ + t) = g θ := by
      filter_upwards [hev, hne', hin] with t ht1 ht2 ht3
      have h2 : τ (θ + t) = cis (φ - t) := partner_unique h hcont (hZ _ ht3).1 (hZ _ ht3).2
        (hτ _ ht3).1 (norm_cis _) (hτ _ ht3).2.1 ht1.symm (hτ _ ht3).2.2 ht2
      simp only [hg]
      rw [h2, hτθ, ← cis_add, ← cis_add]
      congr 1
      ring
    have htend : Tendsto (fun x : ℝ ↦ x - θ) (𝓝 θ) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self θ)
    filter_upwards [htend.eventually key] with x hx
    rwa [add_sub_cancel] at hx
  set m := (a + b) / 2 with hm
  have hmI : m ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hconst : ∀ θ ∈ Ioo a b, g θ = g m := by
    intro θ hθ
    have hd : DifferentiableOn ℝ g (Ioo a b) := fun x hx ↦
      ((differentiableAt_const (g x)).congr_of_eventuallyEq (hloc x hx)).differentiableWithinAt
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd (fun x hx ↦ ?_) hθ hmI
    have h1 : g =ᶠ[𝓝 x] fun _ ↦ g x := hloc x hx
    rw [h1.deriv_eq]
    exact deriv_const _ _
  have hgn : ‖g m‖ = 1 := by rw [hg, norm_mul, norm_cis, (hτ m hmI).1, mul_one]
  refine ⟨(g m).arg, fun θ hθ ↦ ?_⟩
  have h1 : cis ((g m).arg - θ) = τ θ := by
    have h2 : cis (g m).arg = g m := cis_arg_of_norm_eq_one hgn
    rw [cis_sub, h2, ← hconst θ hθ, hg, mul_div_cancel_left₀ _ (cis_ne_zero θ)]
  rw [h1]
  exact (hτ θ hθ).2

/-- The reflection that takes the arc `k` into another arc. -/
private lemma exists_reflected_arc {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    {N : ℕ} {cut : Fin (N + 1) → ℝ} (hcut : StrictMono cut)
    (hnode : ∀ i, F (cis (cut i)) ∈ E ∨ P.IsRoot (F (cis (cut i))))
    (harc : ∀ k : Fin N, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
      F (cis θ) ∉ E ∧ ¬ P.IsRoot (F (cis θ)))
    (hcov : ∀ θ : ℝ, F (cis θ) ∉ E → ¬ P.IsRoot (F (cis θ)) →
      ∃ k : Fin N, ∃ φ ∈ Ioo (cut k.castSucc) (cut k.succ), cis θ = cis φ) (k : Fin N) :
    ∃ (k' : Fin N) (s : ℝ), ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
      s - θ ∈ Ioo (cut k'.castSucc) (cut k'.succ) ∧ F (cis (s - θ)) = F (cis θ) ∧
        cis (s - θ) ≠ cis θ := by
  have hlt : cut k.castSucc < cut k.succ := hcut Fin.castSucc_lt_succ
  obtain ⟨s₀, hs₀⟩ := exists_reflection h hcont hlt (harc k)
  set m := (cut k.castSucc + cut k.succ) / 2
  have hm : m ∈ Ioo (cut k.castSucc) (cut k.succ) := ⟨left_lt_add_div_two.2 hlt,
    add_div_two_lt_right.2 hlt⟩
  obtain ⟨k', φ, hφ, hφm⟩ := hcov (s₀ - m) ((hs₀ m hm).1.symm ▸ (harc k m hm).1)
    ((hs₀ m hm).1.symm ▸ (harc k m hm).2)
  set s := φ + m with hs
  have hcis : ∀ θ, cis (s - θ) = cis (s₀ - θ) := by
    intro θ
    have h1 : s - θ = φ + (m - θ) := by rw [hs]; ring
    have h2 : s₀ - θ = (s₀ - m) + (m - θ) := by ring
    rw [h1, h2, cis_add, cis_add (s₀ - m), hφm]
  refine ⟨k', s, fun θ hθ ↦ ?_⟩
  have hF := hs₀ θ hθ
  rw [← hcis θ] at hF
  refine ⟨?_, hF⟩
  -- the reflected arc does not meet the cut points
  have havoid : ∀ i, cut i ∉ Ioo (s - cut k.succ) (s - cut k.castSucc) := by
    intro i hi
    have h1 : s - cut i ∈ Ioo (cut k.castSucc) (cut k.succ) :=
      ⟨by linarith [hi.2], by linarith [hi.1]⟩
    have h2 := (hs₀ _ h1).1
    rw [← hcis, sub_sub_cancel] at h2
    rcases hnode i with h3 | h3
    · exact (harc k _ h1).1 (h2 ▸ h3)
    · exact (harc k _ h1).2 (h2 ▸ h3)
  have hφJ : φ ∈ Ioo (s - cut k.succ) (s - cut k.castSucc) :=
    ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hθJ : s - θ ∈ Ioo (s - cut k.succ) (s - cut k.castSucc) :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  constructor
  · by_contra hcon
    exact havoid k'.castSucc ⟨hθJ.1.trans_le (not_lt.1 hcon), hφ.1.trans hφJ.2⟩
  · by_contra hcon
    exact havoid k'.succ ⟨hφJ.1.trans hφ.2, (not_lt.1 hcon).trans_lt hθJ.2⟩

/-- The pairing of the arcs cut by the points of the circle over `E` and the roots of `P`. -/
private lemma exists_pairing {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    {N : ℕ} {cut : Fin (N + 1) → ℝ} (hcut : StrictMono cut)
    (hlast : cut (Fin.last N) = cut 0 + 2 * π)
    (hnode : ∀ i, F (cis (cut i)) ∈ E ∨ P.IsRoot (F (cis (cut i))))
    (harc : ∀ k : Fin N, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
      F (cis θ) ∉ E ∧ ¬ P.IsRoot (F (cis θ)))
    (hcov : ∀ θ : ℝ, F (cis θ) ∉ E → ¬ P.IsRoot (F (cis θ)) →
      ∃ k : Fin N, ∃ φ ∈ Ioo (cut k.castSucc) (cut k.succ), cis θ = cis φ) :
    ∃ pair : Fin N → Fin N, (∀ k, pair (pair k) = k) ∧ (∀ k, pair k ≠ k) ∧
      (∀ k, cut (pair k).succ - cut (pair k).castSucc = cut k.succ - cut k.castSucc) ∧
      ∀ k, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
        F (cis (cut k.castSucc + cut (pair k).succ - θ)) = F (cis θ) ∧
        cis (cut k.castSucc + cut (pair k).succ - θ) ≠ cis θ := by
  have hlt : ∀ k : Fin N, cut k.castSucc < cut k.succ := fun k ↦ hcut Fin.castSucc_lt_succ
  have hmid : ∀ k : Fin N, (cut k.castSucc + cut k.succ) / 2 ∈
      Ioo (cut k.castSucc) (cut k.succ) := fun k ↦
    ⟨by linarith [hlt k], by linarith [hlt k]⟩
  choose pair s hps using exists_reflected_arc h hcont hcut hnode harc hcov
  -- it is an involution
  have hinv : ∀ k, pair (pair k) = k ∧ s (pair k) = s k := by
    intro k
    have hback : ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
        cis (s (pair k) - (s k - θ)) = cis θ := by
      intro θ hθ
      obtain ⟨h1, h2, h3⟩ := hps k θ hθ
      obtain ⟨-, h4, h5⟩ := hps (pair k) _ h1
      have hF := harc (pair k) _ h1
      exact partner_unique h hcont hF.1 hF.2 (norm_cis _) (norm_cis _) h4 h2.symm h5 h3.symm
    have hm := hmid k
    set m := (cut k.castSucc + cut k.succ) / 2
    have h1 := (hps k m hm).1
    have h2 := (hps (pair k) _ h1).1
    have h3 := eq_of_cis_eq hcut hlast h2 hm (hback m hm)
    rw [h3] at h2
    exact ⟨arcs_disjoint hcut h2 hm, by linarith⟩
  have hsub : ∀ k, s k - cut k.succ ≥ cut (pair k).castSucc ∧
      s k - cut k.castSucc ≤ cut (pair k).succ := by
    intro k
    have h1 : Ioo (s k - cut k.succ) (s k - cut k.castSucc) ⊆
        Ioo (cut (pair k).castSucc) (cut (pair k).succ) := by
      intro x hx
      have := (hps k (s k - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).1
      rwa [sub_sub_cancel] at this
    exact (Ioo_subset_Ioo_iff (by linarith [hlt k])).1 h1
  have hs : ∀ k, s k = cut k.castSucc + cut (pair k).succ ∧
      s k = cut (pair k).castSucc + cut k.succ := by
    intro k
    have h1 := hsub k
    have h2 := hsub (pair k)
    rw [(hinv k).1, (hinv k).2] at h2
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  refine ⟨pair, fun k ↦ (hinv k).1, fun k hk ↦ ?_, fun k ↦ ?_, fun k θ hθ ↦ ?_⟩
  · have h1 := (hps k _ (hmid k)).2.2
    refine h1 (congrArg cis ?_)
    rw [(hs k).1, hk]
    ring
  · linarith [(hs k).1, (hs k).2]
  · rw [← (hs k).1]
    exact (hps k θ hθ).2

/-- If the chord from `cis θ` to `cis φ` passes through the origin, then `φ = θ + π`. -/
private lemma sub_eq_pi_of_zero_mem_segment {θ φ : ℝ} (h1 : θ < φ) (h2 : φ < θ + 2 * π)
    (h : (0 : ℂ) ∈ segment ℝ (cis θ) (cis φ)) : φ - θ = π := by
  have hπ := Real.pi_pos
  obtain ⟨a, b, ha, hb, hab, h0⟩ := h
  have h3 : a • cis θ = -(b • cis φ) := eq_neg_of_add_eq_zero_left h0
  have h4 : a = b := by
    have := congrArg norm h3
    rwa [norm_neg, norm_smul, norm_smul, norm_cis, norm_cis, mul_one, mul_one,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
  have h5 : cis (φ - θ) = cis π := by
    have h6 : cis π = -1 := by rw [cis, Complex.exp_pi_mul_I]
    have h7 : cis φ = -cis θ := by
      rw [← h4] at h3
      have ha0 : a ≠ 0 := by linarith
      have h8 := smul_right_injective ℂ ha0 (h3.trans (smul_neg a (cis φ)).symm)
      rw [h8, neg_neg]
    rw [cis_sub, h6, h7, neg_div, div_self (cis_ne_zero θ)]
  exact cis_injOn_Ico 0 ⟨by linarith, by linarith⟩ ⟨hπ.le, by linarith⟩ h5

/-- Each arc has a point whose chord to its partner does not pass through the origin. -/
private lemma exists_mem_arc_sub_ne_pi {a b s : ℝ} (hab : a < b) :
    ∃ θ ∈ Ioo a b, s - θ - θ ≠ π ∧ θ - (s - θ) ≠ π := by
  have hsub : (Ioo a b \ {(s - π) / 2, (s + π) / 2}).Nonempty :=
    ((Ioo_infinite hab).sdiff (toFinite _)).nonempty
  obtain ⟨θ, hθ, hθ'⟩ := hsub
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hθ'
  refine ⟨θ, hθ, fun h1 ↦ hθ'.1 ?_, fun h1 ↦ hθ'.2 ?_⟩ <;> linarith

/-- **The pairs of the arcs are nested.** -/
private lemma nested_pairing {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0}))
    {N : ℕ} {cut : Fin (N + 1) → ℝ} (hcut : StrictMono cut)
    (hlast : cut (Fin.last N) = cut 0 + 2 * π)
    (harc : ∀ k : Fin N, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
      F (cis θ) ∉ E ∧ ¬ P.IsRoot (F (cis θ)))
    {pair : Fin N → Fin N} (hpp : ∀ k, pair (pair k) = k)
    (hlen : ∀ k, cut (pair k).succ - cut (pair k).castSucc = cut k.succ - cut k.castSucc)
    (hrefl : ∀ k, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
      F (cis (cut k.castSucc + cut (pair k).succ - θ)) = F (cis θ) ∧
      cis (cut k.castSucc + cut (pair k).succ - θ) ≠ cis θ)
    (j k : Fin N) (hjk : j < k) (hkj : k < pair j) : j < pair k ∧ pair k < pair j := by
  have hlt : ∀ k : Fin N, cut k.castSucc < cut k.succ := fun k ↦ hcut Fin.castSucc_lt_succ
  have hord : ∀ {i l : Fin N}, i < l → cut i.succ ≤ cut l.castSucc := fun hil ↦
    hcut.monotone (Fin.succ_le_castSucc_iff.2 hil)
  have hlo : ∀ i, cut 0 ≤ cut i := fun i ↦ hcut.monotone (Fin.zero_le _)
  have hhi : ∀ i, cut i ≤ cut 0 + 2 * π := fun i ↦ hlast ▸ hcut.monotone (Fin.le_last _)
  have hmem : ∀ i : Fin N, ∀ θ ∈ Ioo (cut i.castSucc) (cut i.succ),
      cut i.castSucc + cut (pair i).succ - θ ∈
        Ioo (cut (pair i).castSucc) (cut (pair i).succ) := fun i θ hθ ↦
    ⟨by linarith [hθ.2, hlen i], by linarith [hθ.1]⟩
  have h1 : pair k ≠ j := fun he ↦ by
    rw [← he, hpp] at hkj
    exact lt_irrefl _ hkj
  have h2 : pair k ≠ pair j := fun he ↦ by
    have := congrArg pair he
    rw [hpp, hpp] at this
    exact hjk.ne' this
  obtain ⟨θ₁, hθ₁, hπ₁, -⟩ := exists_mem_arc_sub_ne_pi
    (s := cut j.castSucc + cut (pair j).succ) (hlt j)
  obtain ⟨θ₂, hθ₂, hπ₂, hπ₂'⟩ := exists_mem_arc_sub_ne_pi
    (s := cut k.castSucc + cut (pair k).succ) (hlt k)
  have hφ₁ := hmem j θ₁ hθ₁
  have hφ₂ := hmem k θ₂ hθ₂
  have hr₁ := hrefl j θ₁ hθ₁
  have hr₂ := hrefl k θ₂ hθ₂
  set φ₁ := cut j.castSucc + cut (pair j).succ - θ₁
  set φ₂ := cut k.castSucc + cut (pair k).succ - θ₂
  -- if the two pairs cross, the two values coincide
  have hfalse : F (cis θ₁) ≠ F (cis θ₂) := by
    intro he
    have hF := harc j θ₁ hθ₁
    have h3 : cis θ₂ ≠ cis θ₁ := fun h4 ↦ by
      have h5 := eq_of_cis_eq hcut hlast hθ₂ hθ₁ h4
      exact hjk.ne' (arcs_disjoint hcut hθ₂ (h5 ▸ hθ₁))
    have h4 := partner_unique h hcont hF.1 hF.2 (norm_cis θ₂) (norm_cis φ₁) he.symm hr₁.1 h3
      hr₁.2
    have h5 := eq_of_cis_eq hcut hlast hθ₂ hφ₁ h4
    exact hkj.ne (arcs_disjoint hcut hθ₂ (h5 ▸ hφ₁))
  have hθθ : θ₁ < θ₂ := hθ₁.2.trans_le ((hord hjk).trans hθ₂.1.le)
  have hθφ : θ₂ < φ₁ := hθ₂.2.trans_le ((hord hkj).trans hφ₁.1.le)
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have h3 : pair k < j := lt_of_le_of_ne (not_lt.1 hcon) h1
    have h4 : φ₂ < θ₁ := hφ₂.2.trans_le ((hord h3).trans hθ₁.1.le)
    have h5 : φ₁ < φ₂ + 2 * π := by
      linarith [hφ₁.2, hφ₂.1, hhi (pair j).succ, hlo (pair k).castSucc]
    have h6 : (0 : ℂ) ∉ segment ℝ (cis φ₂) (cis θ₂) := fun h7 ↦ hπ₂'
      (sub_eq_pi_of_zero_mem_segment (h4.trans hθθ) (hθφ.trans h5) h7)
    have h7 := h.toIsExteriorMap.not_crossing hcont h.interior_eq h4 hθθ hθφ h5 h6 hr₂.1
      hr₁.1.symm
    exact hfalse (h7.symm.trans hr₂.1)
  · by_contra hcon
    have h3 : pair j < pair k := lt_of_le_of_ne (not_lt.1 hcon) h2.symm
    have h4 : φ₁ < φ₂ := hφ₁.2.trans_le ((hord h3).trans hφ₂.1.le)
    have h5 : φ₂ < θ₁ + 2 * π := by
      linarith [hφ₂.2, hθ₁.1, hhi (pair k).succ, hlo j.castSucc]
    have h6 : (0 : ℂ) ∉ segment ℝ (cis θ₁) (cis φ₁) := fun h7 ↦ hπ₁
      (sub_eq_pi_of_zero_mem_segment (hθθ.trans hθφ) (h4.trans h5) h7)
    exact hfalse (h.toIsExteriorMap.not_crossing hcont h.interior_eq hθθ hθφ h4 h5 h6 hr₁.1.symm
      hr₂.1.symm)

/-- A finite set `Fin N` with a fixed point free involution has even cardinality. -/
private lemma even_of_involutive_of_ne {N : ℕ} {pair : Fin N → Fin N} (hpp : ∀ k, pair (pair k) = k)
    (hne : ∀ k, pair k ≠ k) : Even N := by
  have h1 : ∑ _k : Fin N, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ ↦ pair a) (fun _ _ ↦ by decide) (fun a _ _ ↦ hne a)
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ ↦ hpp a)
  rw [even_iff_two_dvd, ← CharP.cast_eq_zero_iff (ZMod 2)]
  simpa using h1

/-- **The partition of a solution of the differential equation**: `F` is the welding map of a
nested partition whose nodes are the points of the circle sent to `E` or to the zeros of `P`, and
whose leaves are sent to points of `E` which are not zeros of `P`. -/
theorem IsGoluzinMap.exists_partition {E : Finset ℂ} {P : ℂ[X]} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGoluzinMap E P F c) (hcont : ContinuousOn F (closedBall 0 1 \ {0})) :
    ∃ (n : ℕ) (Q : NestedPartition n), IsExteriorWelding Q F c ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ((∃ k, ζ = Q.node k) ↔ F ζ ∈ E ∨ P.IsRoot (F ζ))) ∧
      ∀ ζ ∈ Q.leafPoints, F ζ ∈ E ∧ ¬ P.IsRoot (F ζ) := by
  have hP : P ≠ 0 := h.monic.ne_zero
  set Z : Set ℂ := {ζ | ‖ζ‖ = 1 ∧ (F ζ ∈ E ∨ P.IsRoot (F ζ))}
  have hZfin : Z.Finite := by
    have hfin : ((E : Set ℂ) ∪ {w | P.IsRoot w}).Finite :=
      E.finite_toSet.union (Polynomial.finite_setOfPred_isRoot hP)
    refine (hfin.biUnion fun w _ ↦ h.finite_preimage hcont w).subset fun ζ hζ ↦ ?_
    exact mem_biUnion (x := F ζ) hζ.2 ⟨mem_sphere_zero_iff_norm.2 hζ.1, rfl⟩
  have hZne : Z.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (two_pos.trans_le h.two_le)
    have h1 : a ∈ F '' sphere 0 1 := by
      rw [h.toIsExteriorMap.image_sphere hcont h.interior_eq]
      exact h.subset ha
    obtain ⟨ζ, hζ, rfl⟩ := h1
    exact ⟨ζ, mem_sphere_zero_iff_norm.1 hζ, Or.inl ha⟩
  obtain ⟨N, cut, hcut, hlast, hcutZ, hZcut, harcZ, hcovZ⟩ :=
    exists_cuts hZfin hZne fun ζ hζ ↦ hζ.1
  have harc : ∀ k : Fin N, ∀ θ ∈ Ioo (cut k.castSucc) (cut k.succ),
      F (cis θ) ∉ E ∧ ¬ P.IsRoot (F (cis θ)) := fun k θ hθ ↦
    not_or.1 fun h1 ↦ harcZ k θ hθ ⟨norm_cis θ, h1⟩
  obtain ⟨pair, hpp, hne, hlen, hrefl⟩ := exists_pairing h hcont hcut hlast
    (fun i ↦ (hcutZ i).2) harc fun θ hE hr ↦
      hcovZ (cis θ) (norm_cis θ) fun h1 ↦ h1.2.elim hE hr
  have heven : Even N := even_of_involutive_of_ne hpp hne
  obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n := heven.two_dvd
  set Q : NestedPartition n :=
    { cut := cut
      strictMono_cut := hcut
      cut_last := hlast
      pair := pair
      pair_pair := hpp
      pair_ne := hne
      length_eq := hlen
      nested := nested_pairing h hcont hcut hlast harc hpp hlen hrefl }
  have hglue : ∀ k, ∀ θ ∈ Q.arc k, F (cis (Q.refl k θ)) = F (cis θ) := fun k θ hθ ↦
    (hrefl k θ hθ).1
  refine ⟨n, Q, { h.toIsExteriorMap with continuousOn := hcont, glue := hglue }, ?_, ?_⟩
  · intro ζ hζ
    constructor
    · rintro ⟨k, rfl⟩
      exact (hcutZ k.castSucc).2
    · exact fun h1 ↦ hZcut ζ ⟨hζ, h1⟩
  · intro ζ hζ
    obtain ⟨⟨j, hj⟩, r, hr, hrefl'⟩ := Q.exists_of_mem_leafPoints hζ
    have hζ1 : ‖ζ‖ = 1 := by rw [hj]; exact norm_cis _
    have hpos : ∀ t ∈ Ioo (0 : ℝ) r, F (ζ * cis t) = F (ζ * cis (-t)) := by
      intro t ht
      obtain ⟨k, θ, hθ, h1, h2⟩ := hrefl' t ht
      rw [← h1, ← h2]
      exact hglue k θ hθ
    have heven : ∀ᶠ t in 𝓝 (0 : ℝ), F (ζ * cis t) = F (ζ * cis (-t)) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr) hr] with t ht
      rcases lt_trichotomy t 0 with h1 | h1 | h1
      · have := hpos (-t) ⟨neg_pos.2 h1, neg_lt.1 ht.1⟩
        rwa [neg_neg, eq_comm] at this
      · rw [h1, neg_zero]
      · exact hpos t ⟨h1, ht.2⟩
    exact (localOrder_eq_one_iff hP).1 (h.localOrder_eq_one_of_even hcont hζ1 heven)

end PolyaTchebotarev
