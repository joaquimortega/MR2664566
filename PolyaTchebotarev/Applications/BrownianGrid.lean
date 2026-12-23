/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.BrownianIncrements

/-!
# The dyadic grid stopping argument

Planar Brownian motion is observed at the dyadic times of `[0, t]` until it comes close to the
closed set `K`, and the estimate of the increments controls the expectation of
`f (x + B_S) - 2 λ S`. No stochastic integrals and no strong Markov property are used. The result,
`exists_stopping_drift`, is used for Lemma 5.3 of the paper; see `blueprint/M25_ExitTime.md`.

Adapted from `UnavoidableBalls/Brownian.lean` of the formalization of the paper MR2297888 (license
Apache-2.0, same author): transferred from `ℝᵈ` to `ℂ`, and the harmonic case (`λ = 0`)
generalized to `λ ≥ 0`. The stopping time does not depend on the function.

## Implementation notes

For one path `w`, `gridTime` is the first point of a dyadic grid at which `x + w` is in a closed set
`L`, `hitTime` is its limit as the grid gets finer, and `stopTime` is the limit of `hitTime` for the
closed neighbourhoods of `K`. The limits are defined for every `ω` from `B` itself, without
choosing a continuous modification; continuity of the paths is only used almost surely.
-/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PolyaTchebotarev

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℂ}

/-! ### The dyadic grid of `[0, t]` -/

/-- The `k`-th point `k t / 2ᵐ` of the `m`-th dyadic grid of `[0, t]`. -/
private def grid (t : ℝ≥0) (m k : ℕ) : ℝ≥0 := k * (t / 2 ^ m)

/-- The first point `u` of the `m`-th grid with `x + w u ∈ L`, or `t` if there is none. -/
private def gridTime (L : Set (ℂ)) (x : ℂ) (t : ℝ≥0) (w : ℝ≥0 → ℂ)
    (m : ℕ) : ℝ≥0 :=
  open scoped Classical in
  (Finset.range (2 ^ m + 1)).inf' Finset.nonempty_range_add_one
    fun k ↦ if x + w (grid t m k) ∈ L then grid t m k else t

variable {L K : Set (ℂ)} {x : ℂ} {t : ℝ≥0} {w : ℝ≥0 → ℂ} {m k : ℕ}

/-- The grid starts at `0`. -/
private lemma grid_zero : grid t m 0 = 0 := by simp [grid]

/-- The last point of the grid is `t`. -/
private lemma grid_last : grid t m (2 ^ m) = t := by
  rw [grid, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀]
  positivity

/-- The points of the grid are increasing. -/
private lemma grid_strictMono (ht : 0 < t) : StrictMono (grid t m) := fun a b hab ↦
  mul_lt_mul_of_pos_right (by exact_mod_cast hab) (div_pos ht (by positivity))

/-- The grid lies in `[0, t]`. -/
private lemma grid_le (hk : k ≤ 2 ^ m) : grid t m k ≤ t := by
  calc grid t m k ≤ grid t m (2 ^ m) := by unfold grid; gcongr
    _ = t := grid_last

/-- Every point of a grid is a point of the next one. -/
private lemma grid_succ_level : grid t (m + 1) (2 * k) = grid t m k := by
  simp only [grid, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

/-- `gridTime` is at most `t`. -/
private lemma gridTime_le : gridTime L x t w m ≤ t := by
  refine (Finset.inf'_le _ (Finset.self_mem_range_succ (2 ^ m))).trans ?_
  split_ifs
  exacts [grid_last.le, le_rfl]

/-- `gridTime` is at most every grid point at which the path is in `L`. -/
private lemma gridTime_le_grid (hk : k ≤ 2 ^ m) (h : x + w (grid t m k) ∈ L) :
    gridTime L x t w m ≤ grid t m k :=
  (Finset.inf'_le _ (Finset.mem_range_succ_iff.2 hk)).trans_eq (ite_eq_left h)

/-- `gridTime` is a grid point, and the path is in `L` there unless it is the last one. -/
private lemma exists_gridTime_eq : ∃ n ≤ 2 ^ m, gridTime L x t w m = grid t m n ∧
    (gridTime L x t w m < t → x + w (gridTime L x t w m) ∈ L) := by
  classical
  obtain ⟨n, hn, h⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := 2 ^ m))
    fun k ↦ if x + w (grid t m k) ∈ L then grid t m k else t
  change gridTime L x t w m = _ at h
  by_cases hL : x + w (grid t m n) ∈ L
  · rw [ite_eq_left hL] at h
    exact ⟨n, Finset.mem_range_succ_iff.1 hn, h, fun _ ↦ h ▸ hL⟩
  · rw [ite_eq_right hL] at h
    exact ⟨2 ^ m, le_rfl, h.trans grid_last.symm, fun hlt ↦ absurd h hlt.ne⟩

/-- A grid point is before `gridTime` if and only if the path is outside `L` up to that point. -/
private lemma grid_lt_gridTime_iff (ht : 0 < t) (hk : k < 2 ^ m) :
    grid t m k < gridTime L x t w m ↔ ∀ l ≤ k, x + w (grid t m l) ∉ L := by
  have hkt : grid t m k < t := (grid_strictMono ht hk).trans_eq grid_last
  constructor
  · intro h l hl hL
    exact (h.trans_le (gridTime_le_grid (hl.trans hk.le) hL)).not_ge
      ((grid_strictMono ht).monotone hl)
  · intro h
    refine (Finset.lt_inf'_iff _).2 fun l _ ↦ ?_
    split_ifs with hL
    · exact grid_strictMono ht (lt_of_not_ge fun hl ↦ h l hl hL)
    · exact hkt

/-- `gridTime` decreases as the grid gets finer. -/
private lemma antitone_gridTime : Antitone (gridTime L x t w) := by
  refine antitone_nat_of_succ_le fun m ↦ Finset.le_inf' _ _ fun k hk ↦ ?_
  split_ifs with hL
  · rw [← grid_succ_level] at hL ⊢
    refine gridTime_le_grid ?_ hL
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Finset.mem_range_succ_iff.1 hk)
  · exact gridTime_le

/-- `gridTime` decreases as the set gets larger. -/
private lemma gridTime_anti_set {L' : Set (ℂ)} (h : L ⊆ L') :
    gridTime L' x t w m ≤ gridTime L x t w m := by
  refine Finset.le_inf' _ _ fun k hk ↦ ?_
  split_ifs with hL
  · exact gridTime_le_grid (Finset.mem_range_succ_iff.1 hk) (h hL)
  · exact gridTime_le

/-! ### The two limits, for one path -/

/-- The limit of `gridTime` as the grid gets finer. -/
private def hitTime (L : Set (ℂ)) (x : ℂ) (t : ℝ≥0) (w : ℝ≥0 → ℂ) : ℝ≥0 :=
  ⨅ m, gridTime L x t w m

/-- `gridTime` converges to `hitTime` as the grid gets finer. -/
private lemma tendsto_gridTime :
    Tendsto (gridTime L x t w) atTop (𝓝 (hitTime L x t w)) :=
  tendsto_atTop_ciInf antitone_gridTime (OrderBot.bddBelow _)

/-- `hitTime` is at most `t`. -/
private lemma hitTime_le : hitTime L x t w ≤ t :=
  (ciInf_le (OrderBot.bddBelow _) 0).trans gridTime_le

/-- The limit of `hitTime` for the closed neighbourhoods of `K` of radius `1 / (j + 1)`. -/
private def stopTime (K : Set (ℂ)) (x : ℂ) (t : ℝ≥0) (w : ℝ≥0 → ℂ) : ℝ≥0 :=
  ⨆ j : ℕ, hitTime (cthickening (1 / (j + 1)) K) x t w

/-- `hitTime` increases as the neighbourhood of `K` shrinks. -/
private lemma monotone_hitTime :
    Monotone fun j : ℕ ↦ hitTime (cthickening (1 / (j + 1)) K) x t w := fun _ _ hij ↦
  ciInf_mono (OrderBot.bddBelow _) fun _ ↦
    gridTime_anti_set (cthickening_mono (Nat.one_div_le_one_div hij) K)

/-- The times `hitTime` for the neighbourhoods of `K` are bounded. -/
private lemma bddAbove_hitTime :
    BddAbove (range fun j : ℕ ↦ hitTime (cthickening (1 / (j + 1)) K) x t w) :=
  ⟨t, forall_mem_range.2 fun _ ↦ hitTime_le⟩

/-- `hitTime` converges to `stopTime` as the neighbourhood of `K` shrinks. -/
private lemma tendsto_hitTime :
    Tendsto (fun j : ℕ ↦ hitTime (cthickening (1 / (j + 1)) K) x t w) atTop
      (𝓝 (stopTime K x t w)) :=
  tendsto_atTop_ciSup monotone_hitTime bddAbove_hitTime

/-- `stopTime` is at most `t`. -/
private lemma stopTime_le : stopTime K x t w ≤ t := ciSup_le fun _ ↦ hitTime_le

/-- If `hitTime < t`, the path is in the closed set `L` at that time. -/
private lemma mem_of_hitTime_lt (hw : Continuous w) (hL : IsClosed L)
    (h : hitTime L x t w < t) : x + w (hitTime L x t w) ∈ L := by
  refine hL.mem_of_tendsto (((hw.tendsto _).comp tendsto_gridTime).const_add x) ?_
  filter_upwards [tendsto_gridTime.eventually_lt_const h] with m hm
  obtain ⟨n, -, -, hmem⟩ := exists_gridTime_eq (L := L) (x := x) (t := t) (w := w) (m := m)
  exact hmem hm

/-- If `stopTime < t`, the path is in the closed set `K` at that time. -/
private lemma mem_of_stopTime_lt (hw : Continuous w) (hK : IsClosed K)
    (h : stopTime K x t w < t) : x + w (stopTime K x t w) ∈ K := by
  have hmem (j : ℕ) : x + w (stopTime K x t w) ∈ cthickening (1 / (j + 1)) K := by
    refine isClosed_cthickening.mem_of_tendsto
      (((hw.tendsto _).comp tendsto_hitTime).const_add x) ?_
    filter_upwards [eventually_ge_atTop j] with i hi
    refine cthickening_mono (Nat.one_div_le_one_div (α := ℝ) hi) K ?_
    exact mem_of_hitTime_lt hw isClosed_cthickening
      ((le_ciSup bddAbove_hitTime i).trans_lt h)
  suffices x + w (stopTime K x t w) ∈ closure K by rwa [hK.closure_eq] at this
  rw [mem_closure_iff_infEDist_zero]
  have h0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / (j + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h0 fun j ↦ mem_cthickening_iff.1 (hmem j))

/-- If the path is in `K` at the time `s`, then `hitTime` for a neighbourhood of `K` is at most
`s`. -/
private lemma hitTime_le_of_mem (hw : Continuous w) (ht : 0 < t) {s : ℝ≥0} (hs : s ≤ t)
    (hsK : x + w s ∈ K) {η : ℝ} (hη : 0 < η) : hitTime (cthickening η K) x t w ≤ s := by
  set n : ℕ → ℕ := fun m ↦ ⌈s / (t / 2 ^ m)⌉₊
  have hδ (m : ℕ) : 0 < t / 2 ^ m := div_pos ht (by positivity)
  have hn (m : ℕ) : n m ≤ 2 ^ m := by
    refine Nat.ceil_le.2 ((div_le_iff₀ (hδ m)).2 (hs.trans_eq ?_))
    exact grid_last.symm
  have hlow (m : ℕ) : s ≤ grid t m (n m) := (div_le_iff₀ (hδ m)).1 (Nat.le_ceil _)
  have hupp (m : ℕ) : grid t m (n m) ≤ s + t / 2 ^ m := by
    refine (mul_le_mul_left (Nat.ceil_lt_add_one zero_le).le _).trans_eq ?_
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hδ m).ne']
  have h0 : Tendsto (fun m : ℕ ↦ t / 2 ^ m) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).const_mul t
  have hu : Tendsto (fun m ↦ grid t m (n m)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.const_add s) hlow hupp
  refine ge_of_tendsto hu ?_
  filter_upwards [(((hw.tendsto _).comp hu).const_add x).eventually (ball_mem_nhds _ hη)]
    with m hm
  refine (ciInf_le (OrderBot.bddBelow _) m).trans (gridTime_le_grid (hn m) ?_)
  exact mem_cthickening_of_dist_le _ _ _ _ hsK (mem_ball.1 hm).le

/-- Before `stopTime` the path is not in `K`. -/
private lemma notMem_of_lt_stopTime (hw : Continuous w) (ht : 0 < t) {s : ℝ≥0}
    (hs : s < stopTime K x t w) : x + w s ∉ K := fun hsK ↦
  hs.not_ge <| ciSup_le fun _ ↦ hitTime_le_of_mem hw ht (hs.le.trans stopTime_le) hsK
    (by positivity)

/-! ### Measurability and the expectation -/

/-- `gridTime` is almost everywhere measurable. -/
private lemma aemeasurable_gridTime (hB : IsPlanarBrownianMotion B P) (hL : MeasurableSet L) :
    AEMeasurable (fun ω ↦ gridTime L x t (B · ω) m) P := by
  classical
  have h : AEMeasurable ((Finset.range (2 ^ m + 1)).inf' Finset.nonempty_range_add_one
      fun k ω ↦ if x + B (grid t m k) ω ∈ L then grid t m k else t) P := by
    refine Finset.inf'_induction _ _ (p := fun g ↦ AEMeasurable g P)
      (fun _ h₁ _ h₂ ↦ h₁.inf h₂) fun k _ ↦ ?_
    have hm : Measurable fun z : ℂ ↦ if x + z ∈ L then grid t m k else t :=
      Measurable.ite (hL.preimage (measurable_const_add x)) measurable_const measurable_const
    exact hm.comp_aemeasurable (hB.aemeasurable _)
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  rw [Finset.inf'_apply]
  rfl

/-- The position of Brownian motion at `gridTime` is almost everywhere measurable. -/
private lemma aemeasurable_apply_gridTime (hB : IsPlanarBrownianMotion B P) (hL : MeasurableSet L)
    (ht : 0 < t) : AEMeasurable (fun ω ↦ B (gridTime L x t (B · ω) m) ω) P := by
  set T : Ω → ℝ≥0 := fun ω ↦ gridTime L x t (B · ω) m
  have h : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m + 1),
      (T ⁻¹' {grid t m k}).indicator (B (grid t m k)) ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hB.aemeasurable _).indicator₀
      ((aemeasurable_gridTime hB hL).nullMeasurableSet_preimage (measurableSet_singleton _))
  refine h.congr (ae_of_all _ fun ω ↦ ?_)
  obtain ⟨n, hn, he, -⟩ :=
    exists_gridTime_eq (L := L) (x := x) (t := t) (w := (B · ω)) (m := m)
  change T ω = grid t m n at he
  change _ = B (T ω) ω
  beta_reduce
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range_succ_iff.2 hn),
    indicator_of_mem (by exact he), he]
  intro k _ hkn
  refine indicator_of_notMem (fun hk : T ω = grid t m k ↦ hkn ?_) _
  exact (grid_strictMono ht).injective (hk.symm.trans he)

/-- One term of the telescoping sum: the increment after the time `k t / 2ᵐ`, minus its drift, on
the event that the path has not been seen in the `η`-neighbourhood of `K` up to that time. -/
private lemma abs_integral_step_le (hB : IsPlanarBrownianMotion B P) {f : ℂ → ℝ} {M η E c : ℝ}
    (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (hE : 0 ≤ E) (s δ : ℝ≥0)
    (hC : ∀ y, ball y η ⊆ Kᶜ → |∫ ω, f (y + (B (s + δ) ω - B s ω)) ∂P - f y - c| ≤ E)
    (T : Finset ℝ≥0) (hT : ∀ u ∈ T, u ≤ s) (hs : s ∈ T) (A : Set (T → ℂ))
    (hA : MeasurableSet A) (hAs : ∀ v ∈ A, x + v ⟨s, hs⟩ ∉ cthickening η K) :
    |∫ ω, A.indicator
        (fun v ↦ f (x + v ⟨s, hs⟩ + (B (s + δ) ω - B s ω)) - f (x + v ⟨s, hs⟩) - c)
        (fun u : T ↦ B u ω) ∂P| ≤ E := by
  have := hB.isProbabilityMeasure
  set Y : Ω → ℂ := fun ω ↦ B (s + δ) ω - B s ω
  set V : Ω → T → ℂ := fun ω u ↦ B u ω
  have hY : AEMeasurable Y P := (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hV : AEMeasurable V P := AEMeasurable.of_eval fun _ ↦ hB.aemeasurable _
  set z : (T → ℂ) → ℂ := fun v ↦ x + v ⟨s, hs⟩
  have hz : Measurable z := measurable_const.add (measurable_pi_apply (⟨s, hs⟩ : T))
  set F : ℂ × (T → ℂ) → ℝ := fun p ↦
    A.indicator (fun v ↦ f (z v + p.1) - f (z v) - c) p.2 with hFdef
  have hFm : Measurable F := by
    have : F = (Prod.snd ⁻¹' A).indicator fun p ↦ f (z p.2 + p.1) - f (z p.2) - c := by
      ext p
      rfl
    rw [this]
    refine Measurable.indicator ?_ (hA.preimage measurable_snd)
    exact ((hf.measurable.comp ((hz.comp measurable_snd).add measurable_fst)).sub
      (hf.measurable.comp (hz.comp measurable_snd))).sub_const c
  have hFb (p) : ‖F p‖ ≤ 2 * M + ‖c‖ := by
    refine (norm_indicator_le_norm_self _ _).trans ((norm_sub_le _ _).trans ?_)
    rw [two_mul]
    exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) le_rfl
  have hFi : Integrable F ((P.map Y).prod (P.map V)) :=
    Integrable.of_bound hFm.aestronglyMeasurable _ (ae_of_all _ hFb)
  have hind : IndepFun Y V P := hB.indepFun_increment s δ T hT
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY hV).1 hind
  have heq : ∫ ω, F (Y ω, V ω) ∂P = ∫ v, ∫ y, F (y, v) ∂(P.map Y) ∂(P.map V) := by
    rw [← integral_prod_symm F hFi, ← hmap,
      integral_map (hY.prodMk hV) hFm.aestronglyMeasurable]
  change |∫ ω, F (Y ω, V ω) ∂P| ≤ _
  rw [heq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := E) (ae_of_all _ fun v ↦ ?_)).trans (by simp)
  by_cases hv : v ∈ A
  · have hball : ball (z v) η ⊆ Kᶜ := fun y hy hyK ↦
      hAs v hv (mem_cthickening_of_dist_le _ _ _ _ hyK (mem_ball'.1 hy).le)
    have hint : Integrable (fun y ↦ f (z v + y)) (P.map Y) :=
      Integrable.of_bound (hf.comp (continuous_const_add _)).aestronglyMeasurable M
        (ae_of_all _ fun _ ↦ hM _)
    have : ∫ y, F (y, v) ∂(P.map Y) = ∫ ω, f (z v + Y ω) ∂P - f (z v) - c := by
      simp only [hFdef, indicator_of_mem hv]
      rw [integral_sub (f := fun y ↦ f (z v + y) - f (z v)) (hint.sub (integrable_const _))
          (integrable_const _), integral_sub hint (integrable_const _), integral_const,
        integral_const, probReal_univ, one_smul, one_smul,
        integral_map (f := fun y ↦ f (z v + y)) hY
          (hf.comp (continuous_const_add _)).aestronglyMeasurable]
    rw [this, Real.norm_eq_abs]
    exact hC (z v) hball
  · simp only [hFdef, indicator_of_notMem hv, integral_zero, norm_zero]
    exact hE

/-- The expectation estimate for one grid. -/
private lemma abs_integral_gridTime_sub_le (hB : IsPlanarBrownianMotion B P) {f : ℂ → ℝ}
    {M η E lam : ℝ} (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (ht : 0 < t)
    (hE : 0 ≤ E) (m : ℕ)
    (hC : ∀ y, ball y η ⊆ Kᶜ → ∀ s : ℝ≥0,
      |∫ ω, f (y + (B (s + t / 2 ^ m) ω - B s ω)) ∂P - f y
        - lam * (2 * ((t / 2 ^ m : ℝ≥0) : ℝ))| ≤ E) :
    |∫ ω, (f (x + B (gridTime (cthickening η K) x t (B · ω) m) ω)
        - 2 * lam * (gridTime (cthickening η K) x t (B · ω) m : ℝ)) ∂P - f x| ≤ 2 ^ m * E := by
  classical
  have := hB.isProbabilityMeasure
  set L := cthickening η K
  have hLm : MeasurableSet L := isClosed_cthickening.measurableSet
  set δ := t / 2 ^ m with hδ
  set T : Ω → ℝ≥0 := fun ω ↦ gridTime L x t (B · ω) m
  set c : ℝ := lam * (2 * (δ : ℝ)) with hc
  set D : ℕ → Ω → ℝ := fun k ↦ {ω | grid t m k < T ω}.indicator
    fun ω ↦ f (x + B (grid t m (k + 1)) ω) - f (x + B (grid t m k) ω) - c with hDdef
  have hfm (u : Ω → ℂ) (hu : AEMeasurable u P) : Integrable (fun ω ↦ f (x + u ω)) P :=
    Integrable.of_bound (hf.comp_aestronglyMeasurable (hu.const_add x).aestronglyMeasurable) M
      (ae_of_all _ fun _ ↦ hM _)
  have hTm : AEMeasurable T P := aemeasurable_gridTime hB hLm
  have hTi : Integrable (fun ω ↦ 2 * lam * (T ω : ℝ)) P := by
    refine (Integrable.of_bound hTm.coe_nnreal_real.aestronglyMeasurable (t : ℝ)
      (ae_of_all _ fun ω ↦ ?_)).const_mul _
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_le_coe]
    exact gridTime_le
  have hDi (k : ℕ) : Integrable (D k) P :=
    (((hfm _ (hB.aemeasurable _)).sub (hfm _ (hB.aemeasurable _))).sub
      (integrable_const _)).indicator₀
      (hTm.nullMeasurableSet_preimage (measurableSet_Ioi (a := grid t m k)))
  have htel : ∫ ω, (f (x + B (T ω) ω) - 2 * lam * (T ω : ℝ)) ∂P - f x
      = ∑ k ∈ Finset.range (2 ^ m), ∫ ω, D k ω ∂P := by
    have hi : Integrable (fun ω ↦ f (x + B (T ω) ω) - 2 * lam * (T ω : ℝ)) P :=
      (hfm _ (aemeasurable_apply_gridTime hB hLm ht)).sub hTi
    have h1 : ∫ ω, (f (x + B (T ω) ω) - 2 * lam * (T ω : ℝ)) ∂P - f x
        = ∫ ω, (f (x + B (T ω) ω) - 2 * lam * (T ω : ℝ) - f x) ∂P := by
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h1, ← integral_finsetSum _ fun k _ ↦ hDi k]
    refine integral_congr_ae ?_
    filter_upwards [hB.ae_continuous] with ω hω
    obtain ⟨n, hn, he, -⟩ :=
      exists_gridTime_eq (L := L) (x := x) (t := t) (w := (B · ω)) (m := m)
    change T ω = grid t m n at he
    have hD (k : ℕ) : D k ω = if k < n then
        f (x + B (grid t m (k + 1)) ω) - f (x + B (grid t m k) ω) - c else 0 := by
      simp only [hDdef, indicator_apply, mem_ofPred_eq, he, (grid_strictMono ht).lt_iff_lt]
    have hfilter : (Finset.range (2 ^ m)).filter (· < n) = Finset.range n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hTn : (T ω : ℝ) = n * (δ : ℝ) := by
      rw [he, grid, NNReal.coe_mul, NNReal.coe_natCast]
    simp only [hD]
    rw [← Finset.sum_filter, hfilter, Finset.sum_sub_distrib,
      Finset.sum_range_sub fun k ↦ f (x + B (grid t m k) ω), grid_zero, hω.2, add_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hTn, ← he, hc]
    ring
  have hstep : ∀ k ∈ Finset.range (2 ^ m), |∫ ω, D k ω ∂P| ≤ E := by
    intro k hk
    rw [Finset.mem_range] at hk
    set G : Finset ℝ≥0 := (Finset.range (k + 1)).image (grid t m)
    have hmem (l : ℕ) (hl : l ≤ k) : grid t m l ∈ G :=
      Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hl)
    have hGle : ∀ u ∈ G, u ≤ grid t m k := by
      intro u hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hu
      exact (grid_strictMono ht).monotone (Finset.mem_range_succ_iff.1 hl)
    set A : Set (G → ℂ) := {v | ∀ l (hl : l ≤ k), x + v ⟨_, hmem l hl⟩ ∉ L} with hAdef
    have hA : MeasurableSet A := by
      simp only [hAdef, ofPred_forall]
      exact .iInter fun l ↦ .iInter fun hl ↦
        (hLm.preimage (measurable_const.add (measurable_pi_apply (⟨_, hmem l hl⟩ : G)))).compl
    have hsucc : grid t m (k + 1) = grid t m k + δ := by
      simp only [grid, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hδ]
    have key := abs_integral_step_le hB (x := x) (K := K) (c := c) hf hM hE (grid t m k) δ
      (fun y hy ↦ hC y hy _) G hGle (hmem k le_rfl) A hA (fun v hv ↦ hv k le_rfl)
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))) key
    have hiff : grid t m k < T ω ↔ (fun u : G ↦ B u ω) ∈ A := grid_lt_gridTime_iff ht hk
    simp only [hDdef, indicator_apply, mem_ofPred_eq, hiff, hsucc, add_add_sub_cancel]
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The position of the path converges along convergent random times. -/
private lemma aemeasurable_apply_of_tendsto (hB : IsPlanarBrownianMotion B P)
    {T : ℕ → Ω → ℝ≥0} {S : Ω → ℝ≥0} (hT : ∀ n, AEMeasurable (fun ω ↦ B (T n ω) ω) P)
    (h : ∀ ω, Tendsto (fun n ↦ T n ω) atTop (𝓝 (S ω))) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ B (T n ω) ω) atTop (𝓝 (B (S ω) ω))) ∧
      AEMeasurable (fun ω ↦ B (S ω) ω) P := by
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B (T n ω) ω) atTop (𝓝 (B (S ω) ω)) := by
    filter_upwards [hB.ae_continuous] with ω hω
    exact (hω.1.tendsto _).comp (h ω)
  exact ⟨hae, aemeasurable_of_tendsto_metrizable_ae atTop hT hae⟩

/-- Dominated convergence for `f (x + B_T) - 2 λ T` along convergent random times `T ≤ t`. -/
private lemma tendsto_integral_stopped (hB : IsPlanarBrownianMotion B P) {f : ℂ → ℝ} {M lam : ℝ}
    (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (hlam : 0 ≤ lam) {T : ℕ → Ω → ℝ≥0}
    {S : Ω → ℝ≥0} (hTm : ∀ n, AEMeasurable (T n) P) (hTt : ∀ n ω, T n ω ≤ t)
    (hT : ∀ n, AEMeasurable (fun ω ↦ B (T n ω) ω) P)
    (h : ∀ ω, Tendsto (fun n ↦ T n ω) atTop (𝓝 (S ω))) :
    Tendsto (fun n ↦ ∫ ω, (f (x + B (T n ω) ω) - 2 * lam * (T n ω : ℝ)) ∂P) atTop
      (𝓝 (∫ ω, (f (x + B (S ω) ω) - 2 * lam * (S ω : ℝ)) ∂P)) := by
  have := hB.isProbabilityMeasure
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M + 2 * lam * t)
    (fun n ↦ ((hf.comp_aestronglyMeasurable ((hT n).const_add x).aestronglyMeasurable).sub
      ((hTm n).coe_nnreal_real.const_mul _).aestronglyMeasurable))
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
  · refine (norm_sub_le _ _).trans (add_le_add (hM _) ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hTt n ω)) (by positivity)
  · filter_upwards [(aemeasurable_apply_of_tendsto hB hT h).1] with ω hω
    exact ((hf.tendsto _).comp (hω.const_add x)).sub
      ((NNReal.tendsto_coe.2 (h ω)).const_mul _)

/-- The identity `E (f (x + B_S) - 2 λ S) = f x` for the limit `S` of the grid times of one
closed neighbourhood of `K`. -/
private lemma integral_hitTime (hB : IsPlanarBrownianMotion B P) {f : ℂ → ℝ} {M η lam : ℝ}
    (hf : Continuous f) (hM : ∀ y, |f y| ≤ M) (hη : 0 < η) (hlam : 0 ≤ lam) (ht : 0 < t)
    (hloc : ∀ (y : ℂ) (ρ : ℝ), 0 < ρ → closedBall y ρ ⊆ Kᶜ →
      ∫ z in ball 0 ρ, (f (y + z) - f y - lam * ‖z‖ ^ 2) = 0) :
    ∫ ω, (f (x + B (hitTime (cthickening η K) x t (B · ω)) ω)
      - 2 * lam * (hitTime (cthickening η K) x t (B · ω) : ℝ)) ∂P = f x := by
  have := hB.isProbabilityMeasure
  have hLm : MeasurableSet (cthickening η K) := isClosed_cthickening.measurableSet
  have h2 := tendsto_integral_stopped hB (x := x) (t := t) hf hM hlam
    (T := fun m ω ↦ gridTime (cthickening η K) x t (B · ω) m)
    (fun _ ↦ aemeasurable_gridTime hB hLm) (fun _ _ ↦ gridTime_le)
    (fun _ ↦ aemeasurable_apply_gridTime hB hLm ht) (fun _ ↦ tendsto_gridTime)
  refine tendsto_nhds_unique h2 (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_increment_sub_le
  set A : ℝ := C * (M / η ^ 4 + lam / η ^ 2)
  have : 0 ≤ A := by positivity
  have h0 : Tendsto (fun m : ℕ ↦ A * (t : ℝ) ^ 2 * (1 / 2) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (A * (t : ℝ) ^ 2)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
  refine (abs_integral_gridTime_sub_le hB (lam := lam)
    (E := A * ((t / 2 ^ m : ℝ≥0) : ℝ) ^ 2) hf hM ht (by positivity) m
    fun y hy s ↦ ?_).trans_eq ?_
  · exact hC hB hf hM hη hlam
      (fun ρ hρ hρη ↦ hloc y ρ hρ ((closedBall_subset_ball hρη).trans hy)) s _
  have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
  have h3 : (t : ℝ) / 2 ^ m = t * (1 / 2) ^ m := by rw [div_pow, one_pow, mul_one_div]
  rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, h3]
  linear_combination (A * (t : ℝ) ^ 2 * (1 / 2) ^ m) * h2

/-- **Optional stopping.** Let `K` be a closed set and `t ≥ 0`. There is a random time `S ≤ t` such
that almost surely either `S` is the first time at which `x + B` is in `K`, or `S = t` and the path
does not meet `K` before the time `t`, and such that `E (f (x + B_S) - 2 λ S) = f x` for every
bounded continuous `f` for which `z ↦ f (y + z) - f y - λ ‖z‖²` has integral zero over the discs
`|z| < ρ` with the closed disc `|z - y| ≤ ρ` outside `K`. -/
theorem exists_stopping_drift (hB : IsPlanarBrownianMotion B P) {K : Set ℂ} (hK : IsClosed K)
    (x : ℂ) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧ (∀ ω, S ω ≤ t) ∧
      (∀ᵐ ω ∂P, (∀ s < S ω, x + B s ω ∉ K) ∧ (x + B (S ω) ω ∈ K ∨ S ω = t)) ∧
      ∀ (f : ℂ → ℝ) (lam : ℝ), Continuous f → (∃ M, ∀ y, |f y| ≤ M) → 0 ≤ lam →
        (∀ (y : ℂ) (ρ : ℝ), 0 < ρ → closedBall y ρ ⊆ Kᶜ →
          ∫ z in ball 0 ρ, (f (y + z) - f y - lam * ‖z‖ ^ 2) = 0) →
        ∫ ω, (f (x + B (S ω) ω) - 2 * lam * (S ω : ℝ)) ∂P = f x := by
  have := hB.isProbabilityMeasure
  rcases eq_zero_or_pos t with rfl | ht
  · refine ⟨fun _ ↦ 0, aemeasurable_const, hB.aemeasurable 0, fun _ ↦ le_rfl,
      ae_of_all _ fun _ ↦ ⟨fun s hs ↦ absurd hs not_lt_zero, Or.inr rfl⟩, ?_⟩
    intro f lam _ _ _ _
    have h : (fun ω ↦ f (x + B 0 ω) - 2 * lam * ((0 : ℝ≥0) : ℝ)) =ᵐ[P] fun _ ↦ f x := by
      filter_upwards [hB.ae_continuous] with ω hω
      rw [hω.2, add_zero, NNReal.coe_zero, mul_zero, sub_zero]
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
  set L : ℕ → Set ℂ := fun j ↦ cthickening (1 / (j + 1)) K
  have hLm (j : ℕ) : MeasurableSet (L j) := isClosed_cthickening.measurableSet
  have hS1 (j : ℕ) : AEMeasurable (fun ω ↦ B (hitTime (L j) x t (B · ω)) ω) P :=
    (aemeasurable_apply_of_tendsto hB (T := fun m ω ↦ gridTime (L j) x t (B · ω) m)
      (fun _ ↦ aemeasurable_apply_gridTime hB (hLm j) ht) (fun _ ↦ tendsto_gridTime)).2
  have hhitm (j : ℕ) : AEMeasurable (fun ω ↦ hitTime (L j) x t (B · ω)) P :=
    AEMeasurable.iInf fun _ ↦ aemeasurable_gridTime hB (hLm j)
  have hstop : AEMeasurable (fun ω ↦ stopTime K x t (B · ω)) P := AEMeasurable.iSup hhitm
  have hS2 : AEMeasurable (fun ω ↦ B (stopTime K x t (B · ω)) ω) P :=
    (aemeasurable_apply_of_tendsto hB (T := fun j ω ↦ hitTime (L j) x t (B · ω)) hS1
      (fun _ ↦ tendsto_hitTime)).2
  refine ⟨fun ω ↦ stopTime K x t (B · ω), hstop, hS2, fun _ ↦ stopTime_le, ?_, ?_⟩
  · filter_upwards [hB.ae_continuous] with ω hω
    refine ⟨fun s hs ↦ notMem_of_lt_stopTime hω.1 ht hs, ?_⟩
    rcases stopTime_le.lt_or_eq with h | h
    exacts [Or.inl (mem_of_stopTime_lt hω.1 hK h), Or.inr h]
  intro f lam hf ⟨M, hM⟩ hlam hloc
  have hhit (j : ℕ) : ∫ ω, (f (x + B (hitTime (L j) x t (B · ω)) ω)
      - 2 * lam * (hitTime (L j) x t (B · ω) : ℝ)) ∂P = f x :=
    integral_hitTime hB hf hM (by positivity) hlam ht hloc
  have h2 := tendsto_integral_stopped hB (x := x) (t := t) hf hM hlam
    (T := fun j ω ↦ hitTime (L j) x t (B · ω))
    (S := fun ω ↦ stopTime K x t (B · ω)) hhitm (fun _ _ ↦ hitTime_le) hS1
    (fun _ ↦ tendsto_hitTime)
  refine tendsto_nhds_unique h2 ?_
  simp only [hhit, tendsto_const_nhds]

end PolyaTchebotarev
