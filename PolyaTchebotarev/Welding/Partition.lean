/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Defs

/-!
# Nested partitions of the circle

Elementary properties of the function `cis θ = e^{iθ}` and of the partitions of Definition 2.2 of
the paper with their involution `τ`:

* the open intervals are disjoint, have length less than `2π`, and together with the cut points
  cover the circle (`disjoint_arc`, `exists_eq_node_or_mem_arc`);
* the integral along the circle of a function which is odd with respect to `τ` vanishes, and its
  primitive is even (`integral_eq_zero`, `integral_refl`); this is where the partition has to be
  nested;
* there is a pair of adjacent intervals, and `τ` is a reflection near the common end point
  (`leafPoints_nonempty`, `exists_of_mem_leafPoints`).

See `blueprint/M01_Partition.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The point `e^{iθ}` is on the unit circle. -/
lemma norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I θ

/-- `e^{iθ}` is not zero. -/
lemma cis_ne_zero (θ : ℝ) : cis θ ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- `cis` turns sums into products. -/
lemma cis_add (θ φ : ℝ) : cis (θ + φ) = cis θ * cis φ := by
  rw [cis, cis, cis, ← Complex.exp_add]
  push_cast
  ring_nf

/-- `cis` turns differences into quotients. -/
lemma cis_sub (θ φ : ℝ) : cis (θ - φ) = cis θ / cis φ := by
  rw [cis, cis, cis, ← Complex.exp_sub]
  push_cast
  ring_nf

/-- `cis` has period `2π`. -/
lemma cis_add_two_pi (θ : ℝ) : cis (θ + 2 * π) = cis θ := by
  rw [cis_add]
  have : cis (2 * π) = 1 := by
    rw [cis]
    push_cast
    exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

/-- `cis` is continuous. -/
lemma continuous_cis : Continuous cis := by
  unfold cis
  fun_prop

/-- Two arguments give the same point if and only if they differ by a multiple of `2π`. -/
lemma cis_eq_cis_iff {θ φ : ℝ} : cis θ = cis φ ↔ ∃ k : ℤ, θ = φ + k * (2 * π) := by
  rw [cis, cis, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ?_
  have h : (φ : ℂ) * I + k * (2 * π * I) = ((φ + k * (2 * π) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, mul_left_inj' I_ne_zero, ofReal_inj]

/-- On an interval of length `2π` without one of its end points the argument is unique. -/
lemma cis_injOn_Ico (α : ℝ) : InjOn cis (Ico α (α + 2 * π)) := by
  intro θ hθ φ hφ h
  obtain ⟨k, hk⟩ := cis_eq_cis_iff.1 h
  have hπ := Real.two_pi_pos
  have h1 : (-1 : ℝ) < k := by
    by_contra h'
    push Not at h'
    have := mul_le_mul_of_nonneg_right h' hπ.le
    linarith [hθ.1, hφ.2]
  have h2 : (k : ℝ) < 1 := by
    by_contra h'
    push Not at h'
    have := mul_le_mul_of_nonneg_right h' hπ.le
    linarith [hθ.2, hφ.1]
  have h3 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    lia
  simpa [h3] using hk

/-- A point of the unit circle is `cis` of its argument. -/
lemma cis_arg {z : ℂ} (hz : ‖z‖ = 1) : cis z.arg = z := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, ofReal_one, one_mul] at this

/-- Reducing the argument modulo `2π` does not change the point. -/
lemma cis_toIocMod (a θ : ℝ) : cis (toIocMod Real.two_pi_pos a θ) = cis θ := by
  refine cis_eq_cis_iff.2 ⟨-toIocDiv Real.two_pi_pos a θ, ?_⟩
  rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
  push_cast
  ring

namespace NestedPartition

variable {n : ℕ} (P : NestedPartition n)

include P in
/-- A nested partition has at least one pair of intervals. -/
lemma pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 : P.cut (Fin.last (2 * 0)) = P.cut 0 := rfl
    linarith [P.cut_last, Real.two_pi_pos]
  · exact h

/-- `τ` is an involution. -/
lemma refl_refl (k : Fin (2 * n)) (θ : ℝ) : P.refl k (P.refl k θ) = θ := by
  simp only [refl]
  linarith [P.length_eq k]

/-- The paired interval has the same reflection. -/
lemma refl_pair (k : Fin (2 * n)) : P.refl (P.pair k) = P.refl k := by
  funext θ
  simp only [refl, P.pair_pair]
  linarith [P.length_eq k]

/-- `τ` sends an interval to its paired interval. -/
lemma refl_mem_arc {k : Fin (2 * n)} {θ : ℝ} (h : θ ∈ P.arc k) : P.refl k θ ∈ P.arc (P.pair k) := by
  have := P.length_eq k
  simp only [arc, refl, mem_Ioo] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- On the circle, `τ` is `z ↦ e^{is} / z`, with `s` the sum of the end points. -/
lemma cis_refl (k : Fin (2 * n)) (θ : ℝ) :
    cis (P.refl k θ) = cis (P.cut k.castSucc + P.cut (P.pair k).succ) / cis θ := by
  rw [refl, cis_sub]

/-- The open intervals are contained in the turn that starts at the first cut point. -/
lemma arc_subset (k : Fin (2 * n)) : P.arc k ⊆ Ioo (P.cut 0) (P.cut 0 + 2 * π) := by
  intro θ hθ
  rw [← P.cut_last]
  exact ⟨(P.strictMono_cut.monotone (Fin.zero_le _)).trans_lt hθ.1,
    hθ.2.trans_le (P.strictMono_cut.monotone (Fin.le_last _))⟩

/-- The length of an interval is less than `2π`. -/
lemma cut_succ_lt (k : Fin (2 * n)) : P.cut k.succ < P.cut k.castSucc + 2 * π := by
  have hpos : P.cut (P.pair k).castSucc < P.cut (P.pair k).succ :=
    P.strictMono_cut Fin.castSucc_lt_succ
  have := P.length_eq k
  have h0 : ∀ i, P.cut 0 ≤ P.cut i := fun i ↦ P.strictMono_cut.monotone (Fin.zero_le _)
  have h1 : ∀ i, P.cut i ≤ P.cut 0 + 2 * π := fun i ↦
    P.cut_last ▸ P.strictMono_cut.monotone (Fin.le_last _)
  rcases lt_or_gt_of_ne (P.pair_ne k) with h | h
  · have : P.cut (P.pair k).succ ≤ P.cut k.castSucc :=
      P.strictMono_cut.monotone (Fin.succ_le_castSucc_iff.2 h)
    linarith [h0 (P.pair k).castSucc, h1 k.succ]
  · have : P.cut k.succ ≤ P.cut (P.pair k).castSucc :=
      P.strictMono_cut.monotone (Fin.succ_le_castSucc_iff.2 h)
    linarith [h0 k.castSucc, h1 (P.pair k).succ]

/-- Different open intervals are disjoint. -/
lemma disjoint_arc {j k : Fin (2 * n)} (h : j ≠ k) : Disjoint (P.arc j) (P.arc k) := by
  wlog hlt : j < k generalizing j k
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  have : P.cut j.succ ≤ P.cut k.castSucc :=
    P.strictMono_cut.monotone (Fin.succ_le_castSucc_iff.2 hlt)
  refine Set.disjoint_left.2 fun θ hj hk ↦ ?_
  exact lt_irrefl θ (hj.2.trans_le (this.trans hk.1.le))

/-- Points of different intervals, or different points of an interval, are different points of the
circle. -/
lemma eq_of_cis_eq {j k : Fin (2 * n)} {θ φ : ℝ} (hθ : θ ∈ P.arc j) (hφ : φ ∈ P.arc k)
    (h : cis θ = cis φ) : j = k ∧ θ = φ := by
  have h3 : θ = φ := cis_injOn_Ico (P.cut 0) (Ioo_subset_Ico_self (P.arc_subset j hθ))
    (Ioo_subset_Ico_self (P.arc_subset k hφ)) h
  refine ⟨?_, h3⟩
  by_contra hjk
  exact Set.disjoint_left.1 (P.disjoint_arc hjk) hθ (h3 ▸ hφ)

/-- The involution has no fixed points on the circle. -/
lemma cis_refl_ne {k : Fin (2 * n)} {θ : ℝ} (h : θ ∈ P.arc k) : cis (P.refl k θ) ≠ cis θ := by
  intro he
  exact P.pair_ne k (P.eq_of_cis_eq (P.refl_mem_arc h) h he).1

/-- The end of each interval is a cut point. -/
lemma exists_node_eq_cut (i : Fin (2 * n + 1)) : ∃ j, P.node j = cis (P.cut i) := by
  induction i using Fin.lastCases with
  | last =>
    have := P.pos
    refine ⟨⟨0, by lia⟩, ?_⟩
    rw [P.cut_last, cis_add_two_pi]
    rfl
  | cast i => exact ⟨i, rfl⟩

/-- The first end points of the intervals are in the turn that starts at the first cut point. -/
private lemma cut_castSucc_mem_Ico (i : Fin (2 * n)) :
    P.cut i.castSucc ∈ Ico (P.cut 0) (P.cut 0 + 2 * π) :=
  ⟨P.strictMono_cut.monotone (Fin.zero_le _),
    P.cut_last ▸ P.strictMono_cut (Fin.castSucc_lt_last _)⟩

/-- The nodes are on the unit circle. -/
lemma norm_node (j : Fin (2 * n)) : ‖P.node j‖ = 1 := norm_cis _

/-- The nodes are different. -/
lemma node_injective : Function.Injective P.node := by
  intro j k h
  exact Fin.castSucc_injective _ (P.strictMono_cut.injective
    (cis_injOn_Ico _ (P.cut_castSucc_mem_Ico j) (P.cut_castSucc_mem_Ico k) h))

/-- Every point of the circle is a cut point or is in one of the open intervals. -/
lemma exists_eq_node_or_mem_arc {ζ : ℂ} (h : ‖ζ‖ = 1) :
    (∃ k, ζ = P.node k) ∨ ∃ k, ∃ θ ∈ P.arc k, ζ = cis θ := by
  have hπ := Real.two_pi_pos
  set θ := toIcoMod hπ (P.cut 0) ζ.arg with hθdef
  have hθ := toIcoMod_mem_Ico hπ (P.cut 0) ζ.arg
  rw [← hθdef] at hθ
  have hζ : ζ = cis θ := by
    rw [← cis_arg h, cis_eq_cis_iff]
    refine ⟨toIcoDiv hπ (P.cut 0) ζ.arg, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul hπ (P.cut 0) ζ.arg
    rw [zsmul_eq_mul, ← hθdef] at this
    exact this.symm
  have hn := P.pos
  set S := Finset.univ.filter (fun k : Fin (2 * n) ↦ P.cut k.castSucc ≤ θ)
  have hne : S.Nonempty := ⟨⟨0, by lia⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hθ.1⟩⟩
  set k := S.max' hne
  have hkθ : P.cut k.castSucc ≤ θ := (Finset.mem_filter.1 (S.max'_mem hne)).2
  rcases hkθ.eq_or_lt with he | hlt
  · exact Or.inl ⟨k, by rw [hζ, node, he]⟩
  refine Or.inr ⟨k, θ, ⟨hlt, ?_⟩, hζ⟩
  by_contra hcon
  push Not at hcon
  have hlast : k.succ ≠ Fin.last (2 * n) := by
    intro he
    rw [he, P.cut_last] at hcon
    exact absurd hθ.2 (not_lt.2 hcon)
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hlast
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj ▸ hcon⟩
  have hjk : j ≤ k := S.le_max' j hjS
  have : j.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.2 hjk
  rw [hj] at this
  exact absurd this (not_le.2 Fin.castSucc_lt_succ)

/-- A node is not a point of an open interval. -/
lemma node_ne_cis (j : Fin (2 * n)) {k : Fin (2 * n)} {θ : ℝ} (h : θ ∈ P.arc k) :
    P.node j ≠ cis θ := by
  intro he
  have h1 := cis_injOn_Ico _ (P.cut_castSucc_mem_Ico j)
    (Ioo_subset_Ico_self (P.arc_subset _ h)) he
  rw [← h1] at h
  have h2 := P.strictMono_cut.lt_iff_lt.1 h.1
  have h3 := P.strictMono_cut.lt_iff_lt.1 h.2
  rw [Fin.castSucc_lt_castSucc_iff] at h2
  rw [Fin.castSucc_lt_succ_iff] at h3
  exact absurd h2 (not_lt.2 h3)

/-- The function `ψ` is odd with respect to the involution of `P`. -/
def IsOdd (ψ : ℝ → ℂ) : Prop := ∀ k, ∀ θ ∈ P.arc k, ψ (P.refl k θ) = -ψ θ

/-- A function integrable along one turn is integrable between two points of the turn. -/
private lemma intervalIntegrable_of_mem {ψ : ℝ → ℂ}
    (hψ : IntervalIntegrable ψ volume (P.cut 0) (P.cut 0 + 2 * π)) {a b : ℝ}
    (ha : a ∈ Icc (P.cut 0) (P.cut 0 + 2 * π)) (hb : b ∈ Icc (P.cut 0) (P.cut 0 + 2 * π)) :
    IntervalIntegrable ψ volume a b := by
  refine hψ.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
    rwa [uIcc_of_le (by linarith [Real.two_pi_pos])]

private lemma cut_mem (i : Fin (2 * n + 1)) : P.cut i ∈ Icc (P.cut 0) (P.cut 0 + 2 * π) :=
  ⟨P.strictMono_cut.monotone (Fin.zero_le _),
    P.cut_last ▸ P.strictMono_cut.monotone (Fin.le_last _)⟩

private lemma mem_turn {k : Fin (2 * n)} {θ : ℝ} (h : θ ∈ P.arc k) :
    θ ∈ Icc (P.cut 0) (P.cut 0 + 2 * π) :=
  Ioo_subset_Icc_self (P.arc_subset k h)

/-- The substitution `θ ↦ τ θ` for an odd function. -/
private lemma integral_sub_of_isOdd {ψ : ℝ → ℂ} (h : P.IsOdd ψ) (k : Fin (2 * n)) {a b : ℝ}
    (ha : a ∈ Icc (P.cut k.castSucc) (P.cut k.succ))
    (hb : b ∈ Icc (P.cut k.castSucc) (P.cut k.succ)) :
    ∫ t in (P.cut k.castSucc + P.cut (P.pair k).succ - b)..
        (P.cut k.castSucc + P.cut (P.pair k).succ - a), ψ t = -∫ t in a..b, ψ t := by
  rw [← intervalIntegral.integral_comp_sub_left, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ P.cut k.succ := Measure.ae_ne volume _
  filter_upwards [hne] with t ht htm
  refine h k t ?_
  have h1 := uIoc_subset_uIcc htm
  have h2 : uIcc a b ⊆ Icc (P.cut k.castSucc) (P.cut k.succ) := uIcc_subset_Icc ha hb
  have h3 : P.cut k.castSucc < t := by
    rcases mem_uIoc.1 htm with h | h
    · exact ha.1.trans_lt h.1
    · exact hb.1.trans_lt h.1
  exact ⟨h3, lt_of_le_of_ne (h2 h1).2 ht⟩

/-- The integrals of an odd function on two paired intervals are opposite. -/
private lemma integral_pair {ψ : ℝ → ℂ} (h : P.IsOdd ψ) (k : Fin (2 * n)) :
    ∫ t in P.cut (P.pair k).castSucc..P.cut (P.pair k).succ, ψ t =
      -∫ t in P.cut k.castSucc..P.cut k.succ, ψ t := by
  have hlt : P.cut k.castSucc ≤ P.cut k.succ := (P.strictMono_cut Fin.castSucc_lt_succ).le
  have := P.integral_sub_of_isOdd h k (left_mem_Icc.2 hlt) (right_mem_Icc.2 hlt)
  rw [← this]
  congr 1 <;> linarith [P.length_eq k]

/-- The integrals of an odd function on a family of intervals stable by the pairing add to zero. -/
private lemma sum_eq_zero_of_isOdd {ψ : ℝ → ℂ} (h : P.IsOdd ψ) (S : Finset (Fin (2 * n)))
    (hS : ∀ k ∈ S, P.pair k ∈ S) :
    ∑ k ∈ S, ∫ t in P.cut k.castSucc..P.cut k.succ, ψ t = 0 := by
  refine Finset.sum_involution (fun k _ ↦ P.pair k) (fun k _ ↦ ?_) (fun k _ _ ↦ P.pair_ne k)
    (fun k hk ↦ hS k hk) (fun k _ ↦ P.pair_pair k)
  rw [P.integral_pair h k, add_neg_cancel]

/-- Chasles' relation along consecutive intervals. -/
private lemma sum_integral_Ico {ψ : ℝ → ℂ}
    (hψ : IntervalIntegrable ψ volume (P.cut 0) (P.cut 0 + 2 * π)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ 2 * n) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ a ≤ k.val ∧ k.val < b),
        ∫ t in P.cut k.castSucc..P.cut k.succ, ψ t =
      ∫ t in P.cut ⟨a, by lia⟩..P.cut ⟨b, by lia⟩, ψ t := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [intervalIntegral.integral_same, Finset.sum_eq_zero]
    intro k hk
    have := (Finset.mem_filter.1 hk).2
    lia
  | succ m ham ih =>
    have hm : m < 2 * n := by lia
    have hins : Finset.univ.filter (fun k : Fin (2 * n) ↦ a ≤ k.val ∧ k.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin (2 * n) ↦ a ≤ k.val ∧ k.val < m)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      lia
    rw [hins, Finset.sum_insert (by simp), ih (by lia), add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (P.intervalIntegrable_of_mem hψ (P.cut_mem _) (P.cut_mem _))
      (P.intervalIntegrable_of_mem hψ (P.cut_mem _) (P.cut_mem _))

/-- The integral of an odd function along the circle is zero. -/
lemma integral_eq_zero {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume (P.cut 0) (P.cut 0 + 2 * π))
    (h : P.IsOdd ψ) : ∫ θ in P.cut 0..P.cut 0 + 2 * π, ψ θ = 0 := by
  have h1 := P.sum_integral_Ico hψ (a := 0) (b := 2 * n) (Nat.zero_le _) le_rfl
  have h2 : Finset.univ.filter (fun k : Fin (2 * n) ↦ 0 ≤ k.val ∧ k.val < 2 * n) =
      Finset.univ := Finset.filter_true_of_mem fun k _ ↦ ⟨Nat.zero_le _, k.isLt⟩
  rw [h2, P.sum_eq_zero_of_isOdd h _ fun _ _ ↦ Finset.mem_univ _] at h1
  rw [← P.cut_last]
  exact h1.symm

/-- The primitive of an odd function takes the same value at `θ` and `τ θ`. -/
lemma integral_refl {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume (P.cut 0) (P.cut 0 + 2 * π))
    (h : P.IsOdd ψ) (k : Fin (2 * n)) {θ : ℝ} (hθ : θ ∈ P.arc k) :
    ∫ t in P.cut 0..P.refl k θ, ψ t = ∫ t in P.cut 0..θ, ψ t := by
  wlog hlt : k < P.pair k generalizing k θ
  · have h1 : P.pair k < k := lt_of_le_of_ne (not_lt.1 hlt) (P.pair_ne k)
    have h2 := this (P.pair k) (P.refl_mem_arc hθ) (by rwa [P.pair_pair])
    rw [P.refl_pair, P.refl_refl] at h2
    exact h2.symm
  set k' := P.pair k with hk'
  have hθ' : P.refl k θ ∈ P.arc k' := P.refl_mem_arc hθ
  have hint : ∀ {a b : ℝ}, a ∈ Icc (P.cut 0) (P.cut 0 + 2 * π) →
      b ∈ Icc (P.cut 0) (P.cut 0 + 2 * π) → IntervalIntegrable ψ volume a b :=
    fun ha hb ↦ P.intervalIntegrable_of_mem hψ ha hb
  have h0 : P.cut 0 ∈ Icc (P.cut 0) (P.cut 0 + 2 * π) := P.cut_mem 0
  have hθm := P.mem_turn hθ
  have hθm' := P.mem_turn hθ'
  -- the two end pieces cancel
  have hends : ∫ t in P.cut k'.castSucc..P.refl k θ, ψ t = -∫ t in θ..P.cut k.succ, ψ t := by
    have := P.integral_sub_of_isOdd h k (Ioo_subset_Icc_self hθ)
      (right_mem_Icc.2 (P.strictMono_cut Fin.castSucc_lt_succ).le)
    rw [← this]
    congr 1
    linarith [P.length_eq k]
  -- the intervals in between are permuted by the pairing
  have hmid : ∫ t in P.cut k.succ..P.cut k'.castSucc, ψ t = 0 := by
    have hkk : k.val + 1 ≤ k'.val := hlt
    have h1 := P.sum_integral_Ico hψ hkk k'.isLt.le
    rw [P.sum_eq_zero_of_isOdd h] at h1
    · exact h1.symm
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := P.nested k j (Fin.lt_def.2 (by lia)) (hk' ▸ Fin.lt_def.2 hj.2)
    rw [← hk'] at this
    exact ⟨Fin.lt_def.1 this.1, Fin.lt_def.1 this.2⟩
  rw [← sub_eq_zero, intervalIntegral.integral_interval_sub_left (hint h0 hθm') (hint h0 hθm),
    ← intervalIntegral.integral_add_adjacent_intervals (hint hθm (P.cut_mem k.succ))
      (hint (P.cut_mem k.succ) hθm'),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (P.cut_mem k.succ)
      (P.cut_mem k'.castSucc)) (hint (P.cut_mem k'.castSucc) hθm'), hmid, hends, zero_add,
    add_neg_cancel]

/-- There is a pair of adjacent intervals. -/
lemma leafPoints_nonempty : P.leafPoints.Nonempty := by
  have := P.pos
  set S := Finset.univ.filter (fun k : Fin (2 * n) ↦ k < P.pair k)
  have hne : S.Nonempty := by
    let z : Fin (2 * n) := ⟨0, by lia⟩
    refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne ?_ (P.pair_ne z).symm⟩⟩
    exact Fin.le_def.2 (Nat.zero_le _)
  obtain ⟨k, hkS, hmin⟩ := S.exists_min_image (fun k ↦ (P.pair k).val - k.val) hne
  have hk : k < P.pair k := (Finset.mem_filter.1 hkS).2
  have hadj : (P.pair k).val = k.val + 1 := by
    by_contra hcon
    have hk1 : k.val + 1 < (P.pair k).val := by
      have : k.val < (P.pair k).val := hk
      lia
    let j : Fin (2 * n) := ⟨k.val + 1, by lia⟩
    have hj := P.nested k j (Fin.lt_def.2 (by simp [j])) (Fin.lt_def.2 hk1)
    have : k.val < (P.pair j).val := hj.1
    have : (P.pair j).val < (P.pair k).val := hj.2
    have h3 : (P.pair j).val ≠ k.val + 1 := fun he ↦ P.pair_ne j (Fin.ext he)
    have hjS : j ∈ S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 ?_⟩
      change k.val + 1 < (P.pair j).val
      lia
    have := hmin j hjS
    change (P.pair k).val - k.val ≤ (P.pair j).val - (k.val + 1) at this
    lia
  refine ⟨cis (P.cut k.succ), k, rfl, ?_⟩
  have : k.succ = (P.pair k).castSucc := Fin.ext (by simp [hadj])
  rw [this]

/-- There are finitely many leaves. -/
lemma leafPoints_finite : P.leafPoints.Finite := by
  refine (Set.finite_range fun i ↦ cis (P.cut i)).subset ?_
  rintro ζ ⟨k, hk, -⟩
  exact ⟨k.succ, hk.symm⟩

/-- A leaf is a cut point, and `τ` is the reflection `θ ↦ -θ` near it. -/
lemma exists_of_mem_leafPoints {ζ : ℂ} (h : ζ ∈ P.leafPoints) :
    (∃ j, ζ = P.node j) ∧ ∃ r > 0, ∀ t ∈ Ioo (0 : ℝ) r, ∃ k, ∃ θ ∈ P.arc k,
      cis θ = ζ * cis (-t) ∧ cis (P.refl k θ) = ζ * cis t := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨?_, P.cut k.succ - P.cut k.castSucc,
    sub_pos.2 (P.strictMono_cut Fin.castSucc_lt_succ), fun t ht ↦ ?_⟩
  · obtain ⟨j, hj⟩ := P.exists_node_eq_cut k.succ
    exact ⟨j, h1.trans hj.symm⟩
  refine ⟨k, P.cut k.succ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩
  · rw [h1, ← cis_add, ← sub_eq_add_neg]
  · have : P.refl k (P.cut k.succ - t) = P.cut (P.pair k).castSucc + t := by
      rw [refl]
      linarith [P.length_eq k]
    rw [this, cis_add, ← h2]

end NestedPartition

end PolyaTchebotarev
