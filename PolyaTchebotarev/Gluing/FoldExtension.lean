/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.Defs

/-!
# Extension of a fold from one period

Common tools for the two lemmas of the paper on the identification of arcs.

* `IsArcIdentification.exists_inverse`: the inverse of an arc identification;
* `IsArcIdentification.exists_fold_period`: a bi-Lipschitz identification as a decreasing involution
  of the interval `[α - m, α + ℓ]`;
* `exists_antitone_lipschitz_extension`: a function on one period with the right values at the two
  ends extends to `ℝ` as a decreasing Lipschitz function with `σ (x + 2π) = σ x - 2π`.

See `blueprint/M29_Gluing.md`.
-/

open Set
open scoped Real NNReal

public section

namespace PolyaTchebotarev

variable {ℓ m : ℝ} {s : ℝ → ℝ}

/-- A function with `F (x + p) = F x + c` that is monotone on one period is monotone. -/
lemma monotone_of_monotoneOn_period {F : ℝ → ℝ} {a p c : ℝ} (hp : 0 < p)
    (hF : ∀ x, F (x + p) = F x + c) (h : MonotoneOn F (Icc a (a + p))) : Monotone F := by
  have hper : Function.Periodic (fun x ↦ F x - x * (c / p)) p := fun x ↦ by
    simp only [hF x]
    field_simp
    ring
  have hk : ∀ (k : ℤ) (x : ℝ), F (x + k * p) = F x + k * c := fun k x ↦ by
    have h1 : F (x + k * p) - (x + k * p) * (c / p) = F x - x * (c / p) := hper.int_mul k x
    have h2 : (x + k * p) * (c / p) = x * (c / p) + k * c := by
      field_simp
    linarith
  have hcell : ∀ k : ℤ, MonotoneOn F (Icc (a + k * p) (a + k * p + p)) := by
    intro k x hx y hy hxy
    have h1 := h (a := x - k * p) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (b := y - k * p) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    have hx' := hk k (x - k * p)
    have hy' := hk k (y - k * p)
    rw [sub_add_cancel] at hx' hy'
    linarith
  have hmany : ∀ (k : ℤ) (n : ℕ), MonotoneOn F (Icc (a + k * p) (a + k * p + (n + 1) * p)) := by
    intro k n
    induction n with
    | zero => simpa using hcell k
    | succ n ih =>
      have h1 := hcell (k + (n + 1))
      have e : a + ((k + (n + 1) : ℤ) : ℝ) * p = a + k * p + (n + 1) * p := by
        push_cast
        ring
      rw [e] at h1
      have h0 : 0 ≤ ((n : ℝ) + 1) * p := by positivity
      have h2 := ih.union_right h1 (isGreatest_Icc (by linarith)) (isLeast_Icc (by linarith))
      rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h2
      have e' : a + k * p + (((n + 1 : ℕ) : ℝ) + 1) * p = a + k * p + (n + 1) * p + p := by
        push_cast
        ring
      rw [e']
      exact h2
  intro x y hxy
  obtain ⟨k, hk1⟩ : ∃ k : ℤ, a + k * p ≤ x := by
    refine ⟨⌊(x - a) / p⌋, ?_⟩
    have := (le_div_iff₀ hp).1 (Int.floor_le ((x - a) / p))
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((y - (a + k * p)) / p)
  have hy : y ≤ a + k * p + (n + 1) * p := by
    have := (div_le_iff₀ hp).1 hn
    linarith
  exact hmany k n ⟨hk1, hxy.trans hy⟩ ⟨hk1.trans hxy, hy⟩ hxy

/-- A decreasing function on one period `[a, a + 2π]`, with `g a = g (a + 2π) + 2π` and such that
`g x + K x` increases, extends to a `K`-Lipschitz decreasing function on `ℝ` with
`σ (x + 2π) = σ x - 2π`. -/
lemma exists_antitone_lipschitz_extension {g : ℝ → ℝ} {a K : ℝ} (hK : 0 ≤ K)
    (hend : g a = g (a + 2 * π) + 2 * π) (hanti : AntitoneOn g (Icc a (a + 2 * π)))
    (hmono : MonotoneOn (fun x ↦ g x + K * x) (Icc a (a + 2 * π))) :
    ∃ σ : ℝ → ℝ, LipschitzWith K.toNNReal σ ∧ Antitone σ ∧
      (∀ x, σ (x + 2 * π) = σ x - 2 * π) ∧ EqOn σ g (Icc a (a + 2 * π)) := by
  have hp := Real.two_pi_pos
  set σ : ℝ → ℝ := fun x ↦ g (toIocMod hp a x) - toIocDiv hp a x • (2 * π) with hσ
  have hper : ∀ x, σ (x + 2 * π) = σ x - 2 * π := fun x ↦ by
    simp only [hσ, toIocMod_add_right, toIocDiv_add_right, add_smul, one_smul]
    ring
  have hIoc : ∀ x ∈ Ioc a (a + 2 * π), σ x = g x := fun x hx ↦ by
    simp only [hσ, (toIocMod_eq_self hp).2 hx, toIocDiv_eq_of_sub_zsmul_mem_Ioc hp
      (n := 0) (by rw [zero_smul, sub_zero]; exact hx), zero_smul, sub_zero]
  have hIcc : EqOn σ g (Icc a (a + 2 * π)) := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | h
    · have h1 := hper a
      rw [hIoc _ (right_mem_Ioc.2 (by linarith))] at h1
      linarith
    · exact hIoc x ⟨h, hx.2⟩
  have hanti' : Antitone σ := by
    have : Monotone fun x ↦ -σ x := by
      refine monotone_of_monotoneOn_period (a := a) (c := 2 * π) hp
        (fun x ↦ by rw [hper]; ring) fun x hx y hy h ↦ ?_
      simp only [hIcc hx, hIcc hy, neg_le_neg_iff]
      exact hanti hx hy h
    exact fun x y h ↦ neg_le_neg_iff.1 (this h)
  have hmono' : Monotone fun x ↦ σ x + K * x := by
    refine monotone_of_monotoneOn_period (a := a) (c := (K - 1) * (2 * π)) hp
      (fun x ↦ by rw [hper]; ring) fun x hx y hy h ↦ ?_
    simp only [hIcc hx, hIcc hy]
    exact hmono hx hy h
  refine ⟨σ, LipschitzWith.of_le_add_mul' K fun x y ↦ ?_, hanti', hper, hIcc⟩
  rw [Real.dist_eq]
  rcases le_total x y with h | h
  · have h1 : σ x + K * x ≤ σ y + K * y := hmono' h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    linarith
  · have h1 := hanti' h
    have h2 := mul_nonneg hK (abs_nonneg (x - y))
    linarith

namespace IsArcIdentification

/-- The second arc of an identification has positive length. -/
lemma pos_right (hs : IsArcIdentification ℓ m s) : 0 < m := by
  have h := hs.strictMonoOn (left_mem_Icc.2 hs.length_pos.le) (right_mem_Icc.2 hs.length_pos.le)
    hs.length_pos
  rwa [hs.map_zero, hs.map_length] at h

/-- An identification maps `[0, ℓ]` into `[0, m]`. -/
lemma mem_Icc (hs : IsArcIdentification ℓ m s) {x : ℝ} (hx : x ∈ Icc 0 ℓ) : s x ∈ Icc 0 m := by
  have h := hs.strictMonoOn.monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← hs.map_zero]
    exact h (left_mem_Icc.2 hs.length_pos.le) hx hx.1
  · rw [← hs.map_length]
    exact h hx (right_mem_Icc.2 hs.length_pos.le) hx.2

/-- The inverse of an arc identification: a function `t` from `[0, m]` to `[0, ℓ]`. -/
lemma exists_inverse (hs : IsArcIdentification ℓ m s) :
    ∃ t : ℝ → ℝ, MapsTo t (Icc 0 m) (Icc 0 ℓ) ∧ (∀ y ∈ Icc 0 m, s (t y) = y) ∧
      ∀ x ∈ Icc 0 ℓ, t (s x) = x := by
  have hsurj : SurjOn s (Icc 0 ℓ) (Icc 0 m) := by
    have := intermediate_value_Icc hs.length_pos.le hs.continuousOn
    rwa [hs.map_zero, hs.map_length] at this
  exact ⟨Function.invFunOn s (Icc 0 ℓ), hsurj.mapsTo_invFunOn,
    fun y hy ↦ hsurj.rightInvOn_invFunOn hy,
    fun x hx ↦ hs.strictMonoOn.injOn.leftInvOn_invFunOn hx⟩

/-- The fold of a bi-Lipschitz arc identification on one period `[α - m, α + ℓ]`: a decreasing
involution `g` of this interval with `g (α + x) = α - s x`, such that `g x + K x` increases. -/
lemma exists_fold_period (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (α : ℝ) :
    ∃ (g : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ x ∈ Icc 0 ℓ, g (α + x) = α - s x) ∧
      g (α - m) = α + ℓ ∧ MapsTo g (Icc (α - m) (α + ℓ)) (Icc (α - m) (α + ℓ)) ∧
      (∀ x ∈ Icc (α - m) (α + ℓ), g (g x) = x) ∧ AntitoneOn g (Icc (α - m) (α + ℓ)) ∧
      MonotoneOn (fun x ↦ g x + K * x) (Icc (α - m) (α + ℓ)) := by
  obtain ⟨t, htm, hst, hts⟩ := hs.exists_inverse
  have hsm : MapsTo s (Icc 0 ℓ) (Icc 0 m) := fun _ ↦ hs.mem_Icc
  obtain ⟨L, hL⟩ := hL
  have hℓ := hs.length_pos.le
  have hm : 0 ≤ m := hs.pos_right.le
  have ht0 : t 0 = 0 := by
    have := hts 0 (left_mem_Icc.2 hℓ)
    rwa [hs.map_zero] at this
  have htl : t m = ℓ := by
    have := hts ℓ (right_mem_Icc.2 hℓ)
    rwa [hs.map_length] at this
  set g : ℝ → ℝ := fun x ↦ if α ≤ x then α - s (x - α) else α + t (α - x) with hg
  set K := max L 0
  have hR : ∀ x ∈ Icc 0 ℓ, g (α + x) = α - s x := fun x hx ↦ by
    simp only [hg, le_add_iff_nonneg_right, hx.1, ite_true, add_sub_cancel_left]
  have hLf : ∀ y ∈ Icc 0 m, g (α - y) = α + t y := fun y hy ↦ by
    rcases hy.1.eq_or_lt with rfl | h0
    · simp [hg, hs.map_zero, ht0]
    · have : ¬α ≤ α - y := by linarith
      simp only [hg, this, ite_false, sub_sub_cancel]
  have hsplit : ∀ x ∈ Icc (α - m) (α + ℓ),
      (∃ u ∈ Icc 0 ℓ, x = α + u) ∨ ∃ y ∈ Icc 0 m, x = α - y := by
    intro x hx
    rcases le_total α x with h | h
    · exact .inl ⟨x - α, ⟨by linarith, by linarith [hx.2]⟩, by ring⟩
    · exact .inr ⟨α - x, ⟨by linarith, by linarith [hx.1]⟩, by ring⟩
  have hanti : ∀ x y, x ≤ y → 0 ≤ g x - g y → g x - g y ≤ K * (y - x) →
      g y ≤ g x ∧ g x + K * x ≤ g y + K * y := fun x y _ h1 h2 ↦
    ⟨by linarith, by linarith⟩
  have hright : ∀ u ∈ Icc 0 ℓ, ∀ v ∈ Icc 0 ℓ, u ≤ v →
      g (α + v) ≤ g (α + u) ∧ g (α + u) + K * (α + u) ≤ g (α + v) + K * (α + v) := by
    intro u hu v hv huv
    have h1 := hs.strictMonoOn.monotoneOn hu hv huv
    have h2 := (hL v hv u hu).1
    rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 huv)] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left L 0) (sub_nonneg.2 huv)
    refine hanti _ _ (by linarith) ?_ ?_ <;> rw [hR u hu, hR v hv] <;> linarith
  have hleft : ∀ u ∈ Icc 0 m, ∀ v ∈ Icc 0 m, u ≤ v →
      g (α - u) ≤ g (α - v) ∧ g (α - v) + K * (α - v) ≤ g (α - u) + K * (α - u) := by
    intro u hu v hv huv
    have h1 : t u ≤ t v := by
      refine (hs.strictMonoOn.le_iff_le (htm hu) (htm hv)).1 ?_
      rwa [hst u hu, hst v hv]
    have h2 := (hL (t v) (htm hv) (t u) (htm hu)).2
    rw [hst u hu, hst v hv, abs_of_nonneg (sub_nonneg.2 h1),
      abs_of_nonneg (sub_nonneg.2 huv)] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left L 0) (sub_nonneg.2 huv)
    refine hanti _ _ (by linarith) ?_ ?_ <;> rw [hLf u hu, hLf v hv] <;> linarith
  have hmono : AntitoneOn g (Icc (α - m) α) ∧ MonotoneOn (fun x ↦ g x + K * x) (Icc (α - m) α) := by
    have key : ∀ x ∈ Icc (α - m) α, ∀ y ∈ Icc (α - m) α, x ≤ y →
        g y ≤ g x ∧ g x + K * x ≤ g y + K * y := by
      intro x hx y hy hxy
      have h := hleft (α - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        (α - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
      simpa only [sub_sub_cancel] using h
    exact ⟨fun x hx y hy h ↦ (key x hx y hy h).1, fun x hx y hy h ↦ (key x hx y hy h).2⟩
  have hmono' : AntitoneOn g (Icc α (α + ℓ)) ∧
      MonotoneOn (fun x ↦ g x + K * x) (Icc α (α + ℓ)) := by
    have key : ∀ x ∈ Icc α (α + ℓ), ∀ y ∈ Icc α (α + ℓ), x ≤ y →
        g y ≤ g x ∧ g x + K * x ≤ g y + K * y := by
      intro x hx y hy hxy
      have h := hright (x - α) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (y - α) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
      simpa only [add_sub_cancel] using h
    exact ⟨fun x hx y hy h ↦ (key x hx y hy h).1, fun x hx y hy h ↦ (key x hx y hy h).2⟩
  have hU : Icc (α - m) α ∪ Icc α (α + ℓ) = Icc (α - m) (α + ℓ) :=
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  have hG : IsGreatest (Icc (α - m) α) α := isGreatest_Icc (by linarith)
  have hLe : IsLeast (Icc α (α + ℓ)) α := isLeast_Icc (by linarith)
  have hinv : ∀ x ∈ Icc (α - m) (α + ℓ), g x ∈ Icc (α - m) (α + ℓ) ∧ g (g x) = x := by
    intro x hx
    rcases hsplit x hx with ⟨u, hu, rfl⟩ | ⟨y, hy, rfl⟩
    · have h := hsm hu
      rw [hR u hu, hLf _ h, hts u hu]
      exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, rfl⟩
    · have h := htm hy
      rw [hLf y hy, hR _ h, hst y hy]
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, rfl⟩
  refine ⟨g, K, le_max_right _ _, hR, ?_, fun x hx ↦ (hinv x hx).1, fun x hx ↦ (hinv x hx).2,
    ?_, ?_⟩
  · rw [hLf m (right_mem_Icc.2 hm), htl]
  · exact hU ▸ hmono.1.union_right hmono'.1 hG hLe
  · exact hU ▸ hmono.2.union_right hmono'.2 hG hLe

end IsArcIdentification

end PolyaTchebotarev
