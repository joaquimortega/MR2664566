/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.HalfCircleFold
public import PolyaTchebotarev.Gluing.Rigidity

/-!
# Lemma 3.1 for bi-Lipschitz identifications: the solution

Two adjacent arcs `{cis (α + x) | 0 ≤ x ≤ ℓ}` and `{cis (α - y) | 0 ≤ y ≤ m}` with `ℓ + m < 2π`
and a bi-Lipschitz identification `cis (α + x) ~ cis (α - s x)`.

The disc is mapped onto the half disc so that the two arcs go to the half circle. The identification
and its mirror image give a fold of the circle, and the glued map of this fold, which is real on the
real axis, gives the solution in the half disc (`exists_solution`). The uniqueness is in
`PolyaTchebotarev.Gluing.DiscWelding`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {α ℓ m : ℝ} {s : ℝ → ℝ} {σ : ℝ → ℝ} {L : ℝ≥0}

/-! ### The arguments on the half circle -/

/-- The properties of the fold of `exists_isFold_halfCircle`, with `μ` and `T` as parameters. -/
structure IsHalfFold (α ℓ m : ℝ) (s σ : ℝ → ℝ) (L : ℝ≥0) (μ T : ℝ) : Prop where
  /-- The identification of the arcs. -/
  arc : IsArcIdentification ℓ m s
  /-- The two arcs do not cover the circle. -/
  lt : ℓ + m < 2 * π
  /-- The parameter of the half disc map is positive. -/
  pos : 0 < T
  /-- The point `1` of the half disc goes to the end of the second arc. -/
  left : halfDiscArg μ T 0 = α - m
  /-- The point `-1` of the half disc goes to the end of the first arc. -/
  right : halfDiscArg μ T π = α + ℓ
  /-- `σ` is a fold. -/
  isFold : IsFold σ L
  /-- The fold preserves the upper half circle. -/
  mapsTo : MapsTo σ (Icc 0 π) (Icc 0 π)
  /-- The fold exchanges the ends of the half circle. -/
  zero : σ 0 = π
  /-- The fold commutes with the conjugation. -/
  neg : ∀ φ, σ (-φ) = 2 * π - σ φ
  /-- On the half circle the fold is the identification of the arcs. -/
  conj : ∀ φ ∈ Icc 0 π, ∀ x ∈ Icc 0 ℓ,
    halfDiscArg μ T φ = α + x → halfDiscArg μ T (σ φ) = α - s x

/-- The fold given by a bi-Lipschitz identification of the half circle. -/
lemma exists_isHalfFold (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) (α : ℝ) :
    ∃ (σ : ℝ → ℝ) (L : ℝ≥0) (μ T : ℝ), IsHalfFold α ℓ m s σ L μ T := by
  obtain ⟨hT, harc⟩ := hs.arctan_tan hℓm
  obtain ⟨σ, L, h1, h2, h3, h4, h5⟩ := exists_isFold_halfCircle hs hL hℓm α
  refine ⟨σ, L, _, _, hs, hℓm, hT, ?_, ?_, h1, h2, h3, h4, h5⟩
  · rw [halfDiscArg, Real.cos_zero, mul_one, harc]
    ring
  · rw [halfDiscArg, Real.cos_pi, mul_neg_one, Real.arctan_neg, mul_neg, harc]
    ring

variable {μ T : ℝ}

/-- The argument increases along the half circle. -/
private lemma strictMonoOn_halfDiscArg (hT : 0 < T) : StrictMonoOn (halfDiscArg μ T) (Icc 0 π) := by
  intro a ha b hb hab
  have h1 := Real.strictAntiOn_cos ha hb hab
  have h2 := Real.arctan_strictMono (mul_lt_mul_of_pos_left h1 hT)
  unfold halfDiscArg
  linarith

/-- The argument on the half circle is continuous. -/
private lemma continuous_halfDiscArg : Continuous (halfDiscArg μ T) :=
  continuous_const.sub (continuous_const.mul
    (Real.continuous_arctan.comp (continuous_const.mul Real.continuous_cos)))

namespace IsHalfFold

/-- On the half circle the arguments lie on the two arcs. -/
private lemma mem_arg (H : IsHalfFold α ℓ m s σ L μ T) {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    halfDiscArg μ T φ ∈ Icc (α - m) (α + ℓ) := by
  have h := (strictMonoOn_halfDiscArg (μ := μ) H.pos).monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← H.left]
    exact h (left_mem_Icc.2 Real.pi_pos.le) hφ hφ.1
  · rw [← H.right]
    exact h hφ (right_mem_Icc.2 Real.pi_pos.le) hφ.2

/-- Every argument on the two arcs comes from the half circle. -/
private lemma exists_arg (H : IsHalfFold α ℓ m s σ L μ T) {θ : ℝ} (hθ : θ ∈ Icc (α - m) (α + ℓ)) :
    ∃ φ ∈ Icc 0 π, halfDiscArg μ T φ = θ :=
  intermediate_value_Icc Real.pi_pos.le continuous_halfDiscArg.continuousOn
    (by rwa [H.left, H.right])

/-- Each point of the half circle and its image are a pair of identified points. -/
private lemma cases (H : IsHalfFold α ℓ m s σ L μ T) {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    ∃ x ∈ Icc 0 ℓ,
      (halfDiscArg μ T φ = α + x ∧ halfDiscArg μ T (σ φ) = α - s x) ∨
        (halfDiscArg μ T (σ φ) = α + x ∧ halfDiscArg μ T φ = α - s x) := by
  have hs := H.arc
  have hm := H.mem_arg hφ
  have hm0 := hs.pos_right
  rcases le_or_gt α (halfDiscArg μ T φ) with hle | hlt
  · have hx : halfDiscArg μ T φ - α ∈ Icc 0 ℓ := ⟨by linarith, by linarith [hm.2]⟩
    have he : halfDiscArg μ T φ = α + (halfDiscArg μ T φ - α) := by ring
    exact ⟨_, hx, Or.inl ⟨he, H.conj φ hφ _ hx he⟩⟩
  · obtain ⟨x, hx, hsx⟩ : α - halfDiscArg μ T φ ∈ s '' Icc 0 ℓ := by
      refine intermediate_value_Icc hs.length_pos.le hs.continuousOn ?_
      rw [hs.map_zero, hs.map_length]
      exact ⟨by linarith, by linarith [hm.1]⟩
    obtain ⟨ψ, hψ, hψx⟩ := H.exists_arg (θ := α + x)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := H.conj ψ hψ x hx hψx
    rw [hsx, sub_sub_cancel] at h1
    have h2 : σ ψ = φ := (strictMonoOn_halfDiscArg H.pos).injOn (H.mapsTo hψ) hφ h1
    refine ⟨x, hx, Or.inr ⟨?_, by rw [hsx, sub_sub_cancel]⟩⟩
    rw [← h2, H.isFold.involutive, hψx]

/-- The identification of the arcs in the half disc. -/
lemma glue_iff {β : Type*} (H : IsHalfFold α ℓ m s σ L μ T) (f : ℂ → β) :
    (∀ x ∈ Icc 0 ℓ, f (cis (α + x)) = f (cis (α - s x))) ↔
      ∀ φ ∈ Icc 0 π, f (halfDiscMap μ T (cis (σ φ))) = f (halfDiscMap μ T (cis φ)) := by
  simp only [halfDiscMap_cis]
  constructor
  · intro h φ hφ
    obtain ⟨x, hx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := H.cases hφ
    · rw [h1, h2, h x hx]
    · rw [h1, h2, h x hx]
  · intro h x hx
    have hs := H.arc
    obtain ⟨φ, hφ, he⟩ := H.exists_arg (θ := α + x)
      ⟨by linarith [hx.1, hs.pos_right], by linarith [hx.2]⟩
    rw [← he, ← h φ hφ, H.conj φ hφ x hx he]

end IsHalfFold

/-! ### Points of the circle and of the half disc -/

/-- The conjugate of `cis θ`. -/
lemma conj_cis (θ : ℝ) : (starRingEnd ℂ) (cis θ) = cis (-θ) := by
  simp [cis, ← Complex.exp_conj, Complex.conj_ofReal, neg_mul]

/-- The imaginary part of `cis θ`. -/
lemma cis_im (θ : ℝ) : (cis θ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

/-- The half circle is in the closed half disc. -/
lemma cis_mem_halfDisc {φ : ℝ} (hφ : φ ∈ Icc 0 π) : cis φ ∈ closedHalfDisc :=
  ⟨(norm_cis φ).le, by rw [cis_im]; exact Real.sin_nonneg_of_mem_Icc hφ⟩

/-- A point of the upper half circle has an argument in `[0, π]`. -/
private lemma exists_cis_of_im_nonneg {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.im) :
    ∃ φ ∈ Icc 0 π, z = cis φ :=
  ⟨z.arg, ⟨arg_nonneg_iff.2 h, arg_le_pi z⟩, (cis_arg hz).symm⟩

/-- The diameter is in the closed half disc. -/
private lemma ofReal_mem_halfDisc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (t : ℂ) ∈ closedHalfDisc :=
  ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ht, by simp⟩

/-- The point `-1` is in the closed half disc. -/
lemma neg_one_mem_halfDisc : (-1 : ℂ) ∈ closedHalfDisc := ⟨by simp, by simp⟩

namespace IsHalfFold

/-- The point `-1` of the half disc goes to the end of the first arc. -/
lemma map_neg_one (H : IsHalfFold α ℓ m s σ L μ T) :
    halfDiscMap μ T (-1) = cis (α + ℓ) := by
  have h : cis π = -1 := by rw [cis, Complex.exp_pi_mul_I]
  rw [← h, halfDiscMap_cis, H.right]

/-- Invariance on the circle follows from invariance on the two half circles. -/
lemma invariant_of_half (H : IsHalfFold α ℓ m s σ L μ T) {u : ℂ → ℂ}
    (hup : ∀ φ ∈ Icc 0 π, u (cis (σ φ)) = u (cis φ))
    (hlow : ∀ φ ∈ Icc 0 π, u (cis (-σ φ)) = u (cis (-φ))) (θ : ℝ) :
    u (cis (σ θ)) = u (cis θ) := by
  set ψ := toIcoMod Real.two_pi_pos (-π) θ with hψ
  have hψI := toIcoMod_mem_Ico Real.two_pi_pos (-π) θ
  rw [← hψ] at hψI
  set k := toIcoDiv Real.two_pi_pos (-π) θ with hk
  have hθ : θ = ψ + k * (2 * π) := by
    rw [hψ, hk, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have hcis : cis (ψ + k * (2 * π)) = cis ψ := cis_eq_cis_iff.2 ⟨k, rfl⟩
  rw [hθ, H.isFold.cis_eq_cis hcis, hcis]
  rcases le_or_gt 0 ψ with h0 | h0
  · exact hup ψ ⟨h0, by linarith [hψI.2]⟩
  · have hφ : -ψ ∈ Icc 0 π := ⟨by linarith, by linarith [hψI.1]⟩
    have h1 : cis (σ ψ) = cis (-σ (-ψ)) := by
      have h2 := H.neg (-ψ)
      rw [neg_neg] at h2
      refine cis_eq_cis_iff.2 ⟨1, ?_⟩
      rw [h2, Int.cast_one, one_mul]
      ring
    rw [h1, hlow _ hφ, neg_neg]

/-- On the half circle `σ φ` is the conjugate point only at the end points. -/
private lemma im_cis_eq_zero (H : IsHalfFold α ℓ m s σ L μ T) {φ : ℝ} (hφ : φ ∈ Icc 0 π)
    (h : cis (σ φ) = cis (-φ)) : (cis φ).im = 0 := by
  obtain ⟨k, hk⟩ := cis_eq_cis_iff.1 h
  have hσ := H.mapsTo hφ
  have hπ := Real.pi_pos
  have h0 : (0 : ℝ) ≤ k := by nlinarith [hσ.1, hφ.1]
  have h1 : (k : ℝ) ≤ 1 := by nlinarith [hσ.2, hφ.2]
  have h0' : 0 ≤ k := by exact_mod_cast h0
  have h1' : k ≤ 1 := by exact_mod_cast h1
  rw [cis_im]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have : φ = 0 := by
      rw [Int.cast_zero, zero_mul, add_zero] at hk
      linarith [hσ.1, hφ.1]
    rw [this, Real.sin_zero]
  · have : φ = π := by
      rw [Int.cast_one, one_mul] at hk
      linarith [hσ.2, hφ.2]
    rw [this, Real.sin_pi]

end IsHalfFold

/-! ### The symmetric glued map -/

/-- The conjugation preserves the Lebesgue integral on the plane. -/
lemma lintegral_comp_conj (u : Set ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in (starRingEnd ℂ) ⁻¹' u, g ((starRingEnd ℂ) z) = ∫⁻ z in u, g z :=
  Complex.conjLIE.measurePreserving.setLIntegral_comp_preimage_emb
    Complex.conjLIE.toHomeomorph.measurableEmbedding g u

/-- A disc centred at `0` is invariant under the conjugation. -/
private lemma conj_preimage_ball (r : ℝ) : (starRingEnd ℂ) ⁻¹' ball 0 r = ball 0 r := by
  ext z
  simp

/-- The reflection of a fold map in the real axis is a fold map. -/
private lemma isFoldMap_conj (H : IsHalfFold α ℓ m s σ L μ T) {F : ℂ → ℂ} (hF : IsFoldMap σ F 1) :
    IsFoldMap σ (fun z ↦ (starRingEnd ℂ) (F ((starRingEnd ℂ) z))) 1 := by
  obtain ⟨h, hc, hd, hE, he⟩ := hF.exists_eq
  refine ⟨one_ne_zero, ⟨(starRingEnd ℂ) ∘ h ∘ (starRingEnd ℂ), ?_, ?_, ?_, ?_⟩, fun θ ↦ ?_⟩
  · refine continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn fun z hz ↦ ?_)
    simpa using hz
  · intro z hz
    have h1 : (starRingEnd ℂ) z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have h2 := (hd.differentiableAt (isOpen_ball.mem_nhds h1)).conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableWithinAt
  · simp only [deriv_conj_conj, Function.comp_apply, RCLike.eNorm_conj]
    have h1 := lintegral_comp_conj (ball 0 1) fun z ↦ ‖deriv h z‖ₑ ^ 2
    rw [conj_preimage_ball] at h1
    exact ne_of_eq_of_ne h1 hE
  · intro z hz
    have h1 : (starRingEnd ℂ) z ∈ closedBall (0 : ℂ) 1 \ {0} := by simpa using hz
    rw [he _ h1]
    simp
  · have h1 : cis (-σ θ) = cis (σ (-θ)) := by
      refine cis_eq_cis_iff.2 ⟨-1, ?_⟩
      rw [H.neg, Int.cast_neg, Int.cast_one]
      ring
    simp only [conj_cis, h1, hF.glue]

/-- There is a glued map of the fold that commutes with the conjugation. -/
private lemma exists_symm_isFoldMap (H : IsHalfFold α ℓ m s σ L μ T) :
    ∃ F, IsFoldMap σ F 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1 \ {0},
      F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z) := by
  obtain ⟨F, hF⟩ := H.isFold.exists_isFoldMap
  obtain ⟨b, hb⟩ := H.isFold.isFoldMap_unique hF (isFoldMap_conj H hF)
  simp only [div_one, one_mul] at hb
  have hsymm : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0},
      (starRingEnd ℂ) z ∈ closedBall (0 : ℂ) 1 \ {0} := fun z hz ↦ by simpa using hz
  have hb0 : (starRingEnd ℂ) b = -b := by
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := by simp
    have h2 := hb 1 h1
    rw [map_one] at h2
    have h3 := congrArg (starRingEnd ℂ) h2
    rw [Complex.conj_conj, map_add] at h3
    linear_combination -h2 - h3
  obtain ⟨h, hc, hd, hE, he⟩ := hF.exists_eq
  refine ⟨fun z ↦ F z + b / 2, ⟨one_ne_zero, ⟨fun z ↦ h z + b / 2, hc.add continuousOn_const,
    hd.add_const _, by simpa only [deriv_add_const] using hE, fun z hz ↦ ?_⟩, fun θ ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · simp only [he z hz, add_assoc]
  · simp only [hF.glue]
  · change F ((starRingEnd ℂ) z) + b / 2 = (starRingEnd ℂ) (F z + b / 2)
    have h1 := hb _ (hsymm z hz)
    rw [Complex.conj_conj] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [Complex.conj_conj, map_add, hb0] at h2
    rw [map_add, map_div₀, map_ofNat, hb0]
    linear_combination -h1

/-! ### The sign of the imaginary part -/

/-- The symmetric glued map is real only on the real axis. -/
private lemma im_eq_zero_of_im_map (H : IsHalfFold α ℓ m s σ L μ T) {F : ℂ → ℂ}
    (hF : IsFoldMap σ F 1)
    (hsym : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ {0})
    (h : (F z).im = 0) : z.im = 0 := by
  have h1 : F ((starRingEnd ℂ) z) = F z := by
    rw [hsym z hz, Complex.conj_eq_iff_im.2 h]
  have hz' : (starRingEnd ℂ) z ∈ closedBall (0 : ℂ) 1 \ {0} := by simpa using hz
  rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hlt | heq
  · have h2 := hF.eq_of_eq H.isFold ⟨mem_ball_zero_iff.2 hlt, hz.2⟩ hz' h1
    exact Complex.conj_eq_iff_im.1 h2
  obtain ⟨θ, rfl, hθ⟩ : ∃ θ, z = cis θ ∧ θ ∈ Ioc (-π) π :=
    ⟨z.arg, (cis_arg heq).symm, arg_mem_Ioc z⟩
  rw [conj_cis] at h1
  rcases hF.eq_or_eq H.isFold h1.symm with h2 | h2
  · rw [← conj_cis] at h2
    exact Complex.conj_eq_iff_im.1 h2
  rcases le_or_gt 0 θ with h0 | h0
  · exact H.im_cis_eq_zero ⟨h0, hθ.2⟩ h2.symm
  · have hφ : -θ ∈ Icc 0 π := ⟨by linarith, by linarith [hθ.1]⟩
    have h3 : cis (σ (-θ)) = cis (- -θ) := by
      refine (cis_eq_cis_iff.2 ⟨1, ?_⟩ : cis (σ (-θ)) = cis (-σ θ)).trans ?_
      · rw [H.neg, Int.cast_one]
        ring
      · rw [← conj_cis, ← h2, conj_cis]
    have h4 : (cis (-θ)).im = 0 := H.im_cis_eq_zero hφ h3
    rw [← conj_cis, Complex.conj_im, neg_eq_zero] at h4
    exact h4

/-- The symmetric glued map sends the upper side to the lower half plane. -/
private lemma im_map_neg (H : IsHalfFold α ℓ m s σ L μ T) {F : ℂ → ℂ}
    (hF : IsFoldMap σ F 1)
    (hsym : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hi : 0 < z.im) :
    (F z).im < 0 := by
  set S : Set ℂ := closedBall 0 1 ∩ {z | 0 < z.im}
  have hSsub : S ⊆ closedBall 0 1 \ {0} := by
    refine fun w hw ↦ ⟨hw.1, fun h0 ↦ ?_⟩
    have h1 : 0 < w.im := hw.2
    rw [mem_singleton_iff.1 h0, zero_im] at h1
    exact h1.false
  obtain ⟨h, hc, -, -, he⟩ := hF.exists_eq
  have hcont : ContinuousOn (fun w ↦ (F w).im) S := by
    refine continuous_im.comp_continuousOn (ContinuousOn.congr ?_ fun w hw ↦ he w (hSsub hw))
    exact (continuousOn_const.div continuousOn_id fun w hw ↦ (hSsub hw).2).add
      (hc.mono inter_subset_left)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  set t : ℝ := (|M| + 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg M])
  have hpS : (t : ℂ) * I ∈ S := by
    refine ⟨?_, by simpa using ht0⟩
    simpa [abs_of_pos ht0] using ht1
  have hp : (F (t * I)).im < 0 := by
    rw [he _ (hSsub hpS), Complex.add_im]
    have h1 : (1 / ((t : ℂ) * I)).im = -(|M| + 2) := by
      rw [one_div, mul_inv, Complex.inv_I, ← Complex.ofReal_inv, ht, inv_inv]
      simp
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (hM _ hpS.1))).2
    linarith [le_abs_self M]
  refine not_le.1 fun hle ↦ ?_
  have hconv : Convex ℝ S := (convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)
  obtain ⟨w, hw, hw0⟩ := hconv.isPreconnected.intermediate_value hpS ⟨hz, hi⟩ hcont
    ⟨hp.le, hle⟩
  exact (show 0 < w.im from hw.2).ne' (im_eq_zero_of_im_map H hF hsym (hSsub hw) hw0)


/-! ### The solution in the half disc -/

/-- `(F - w) / (F - conj w)` for `F = 1 / ζ + h`, written without the pole. -/
private def cayleyMap (h : ℂ → ℂ) (w ζ : ℂ) : ℂ :=
  (1 + ζ * (h ζ - w)) / (1 + ζ * (h ζ - (starRingEnd ℂ) w))

/-- The data of the solution: the symmetric glued map `F = 1 / ζ + h` and the value `w = F z₀` at
the point `z₀` that goes to the centre. -/
private structure IsSol (α ℓ m : ℝ) (s σ : ℝ → ℝ) (L : ℝ≥0) (μ T : ℝ) (F h : ℂ → ℂ) (w : ℂ) :
    Prop extends IsHalfFold α ℓ m s σ L μ T where
  /-- `F` is a glued map of the fold. -/
  foldMap : IsFoldMap σ F 1
  /-- `F` commutes with the conjugation. -/
  symm : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)
  /-- The regular part of `F` is continuous up to the circle. -/
  cont : ContinuousOn h (closedBall 0 1)
  /-- The regular part of `F` is holomorphic. -/
  diff : DifferentiableOn ℂ h (ball 0 1)
  /-- `F` has a simple pole at `0` with residue `1`. -/
  eq : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F z = 1 / z + h z
  /-- The value `w` is in the lower half plane. -/
  im_neg : w.im < 0

namespace IsSol

variable {F h : ℂ → ℂ} {w : ℂ}

/-- A nonzero point of the closed half disc is in the punctured closed disc. -/
private lemma mem_sdiff {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc) (h0 : ζ ≠ 0) :
    ζ ∈ closedBall (0 : ℂ) 1 \ {0} :=
  ⟨mem_closedBall_zero_iff.2 hζ.1, h0⟩

/-- `F` sends the closed half disc to the closed lower half plane. -/
private lemma im_map_le (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc)
    (h0 : ζ ≠ 0) : (F ζ).im ≤ 0 := by
  rcases hζ.2.lt_or_eq with hlt | heq
  · exact (im_map_neg H.toIsHalfFold H.foldMap H.symm (mem_sdiff hζ h0).1 hlt).le
  have h1 : (starRingEnd ℂ) ζ = ζ := Complex.conj_eq_iff_im.2 heq.symm
  have h2 := H.symm ζ (mem_sdiff hζ h0)
  rw [h1] at h2
  exact (Complex.conj_eq_iff_im.1 h2.symm).le

/-- `F` does not take the value `conj w` on the closed half disc. -/
private lemma sub_ne_zero' (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc)
    (h0 : ζ ≠ 0) : F ζ - (starRingEnd ℂ) w ≠ 0 := by
  intro h1
  have h2 := H.im_map_le hζ h0
  rw [sub_eq_zero.1 h1, Complex.conj_im] at h2
  linarith [H.im_neg]

/-- `cayleyMap` in terms of `F`. -/
private lemma cayley_eq (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc)
    (h0 : ζ ≠ 0) : cayleyMap h w ζ = (F ζ - w) / (F ζ - (starRingEnd ℂ) w) := by
  have h1 : ∀ v : ℂ, 1 + ζ * (h ζ - v) = ζ * (F ζ - v) := by
    intro v
    rw [H.eq ζ (mem_sdiff hζ h0)]
    field_simp
    ring
  rw [cayleyMap, h1, h1, mul_div_mul_left _ _ h0]

/-- The denominator of `cayleyMap` does not vanish on the closed half disc. -/
private lemma den_ne_zero (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc) :
    1 + ζ * (h ζ - (starRingEnd ℂ) w) ≠ 0 := by
  by_cases h0 : ζ = 0
  · simp [h0]
  have h1 : 1 + ζ * (h ζ - (starRingEnd ℂ) w) = ζ * (F ζ - (starRingEnd ℂ) w) := by
    rw [H.eq ζ (mem_sdiff hζ h0)]
    field_simp
    ring
  rw [h1]
  exact mul_ne_zero h0 (H.sub_ne_zero' hζ h0)

/-- The value of `cayleyMap` at `0`. -/
private lemma cayley_zero : cayleyMap h w 0 = 1 := by simp [cayleyMap]

/-- `cayleyMap` is continuous on the closed half disc. -/
private lemma continuousOn_cayley (H : IsSol α ℓ m s σ L μ T F h w) :
    ContinuousOn (cayleyMap h w) closedHalfDisc := by
  have hc : ContinuousOn h closedHalfDisc :=
    H.cont.mono fun z hz ↦ mem_closedBall_zero_iff.2 hz.1
  exact (continuousOn_const.add (continuousOn_id.mul (hc.sub continuousOn_const))).div
    (continuousOn_const.add (continuousOn_id.mul (hc.sub continuousOn_const)))
    fun z hz ↦ H.den_ne_zero hz

/-- `cayleyMap` is holomorphic in the open half disc. -/
private lemma differentiableAt_cayley (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ}
    (hζ : ζ ∈ openHalfDisc) : DifferentiableAt ℂ (cayleyMap h w) ζ := by
  have hd : DifferentiableAt ℂ h ζ :=
    H.diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζ.1))
  exact ((differentiableAt_fun_id.mul (hd.sub_const _)).const_add 1).div
    ((differentiableAt_fun_id.mul (hd.sub_const _)).const_add 1)
    (H.den_ne_zero ⟨hζ.1.le, hζ.2.le⟩)

/-- A point of the upper half plane is not `0`. -/
private lemma ne_zero_of_im_pos {ζ : ℂ} (h : 0 < ζ.im) : ζ ≠ 0 := by
  rintro rfl
  simp at h

/-- `cayleyMap` identifies only what `F` identifies. -/
private lemma map_eq_of_cayley_eq (H : IsSol α ℓ m s σ L μ T F h w) {a b : ℂ}
    (ha : a ∈ closedHalfDisc) (ha0 : a ≠ 0) (hb : b ∈ closedHalfDisc) (hb0 : b ≠ 0)
    (hab : cayleyMap h w a = cayleyMap h w b) : F a = F b := by
  rw [H.cayley_eq ha ha0, H.cayley_eq hb hb0,
    div_eq_div_iff (H.sub_ne_zero' ha ha0) (H.sub_ne_zero' hb hb0)] at hab
  have h1 : (F a - F b) * (w - (starRingEnd ℂ) w) = 0 := by linear_combination hab
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right fun h2 ↦ ?_)
  have h3 := Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h2).symm
  exact H.im_neg.ne h3

/-- A point of the open half disc is separated from all other points of the closed half disc. -/
private lemma eq_of_cayley_eq (H : IsSol α ℓ m s σ L μ T F h w) {a b : ℂ} (ha : a ∈ openHalfDisc)
    (hb : b ∈ closedHalfDisc) (hb0 : b ≠ 0) (hab : cayleyMap h w b = cayleyMap h w a) : b = a := by
  have ha' : a ∈ closedHalfDisc := ⟨ha.1.le, ha.2.le⟩
  have ha0 := ne_zero_of_im_pos ha.2
  exact H.foldMap.eq_of_eq H.isFold ⟨mem_ball_zero_iff.2 ha.1, ha0⟩ (mem_sdiff hb hb0)
    (H.map_eq_of_cayley_eq hb hb0 ha' ha0 hab)

/-- `cayleyMap` sends the diameter to the circle. -/
private lemma norm_cayley_of_im_eq_zero (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ}
    (hζ : ζ ∈ closedHalfDisc) (hi : ζ.im = 0) : ‖cayleyMap h w ζ‖ = 1 := by
  by_cases h0 : ζ = 0
  · rw [h0, cayley_zero, norm_one]
  have h1 : (starRingEnd ℂ) (F ζ) = F ζ := by
    rw [← H.symm ζ (mem_sdiff hζ h0), Complex.conj_eq_iff_im.2 hi]
  have h2 : F ζ - (starRingEnd ℂ) w = (starRingEnd ℂ) (F ζ - w) := by rw [map_sub, h1]
  have h3 := H.sub_ne_zero' hζ h0
  rw [H.cayley_eq hζ h0, norm_div, h2, RCLike.norm_conj, div_self]
  rw [h2] at h3
  exact norm_ne_zero_iff.2 fun h4 ↦ h3 (by rw [h4, map_zero])

/-- `cayleyMap` sends the points off the diameter into the disc. -/
private lemma norm_cayley_lt_one (H : IsSol α ℓ m s σ L μ T F h w) {ζ : ℂ}
    (hζ : ζ ∈ closedHalfDisc) (hi : 0 < ζ.im) : ‖cayleyMap h w ζ‖ < 1 := by
  have h0 := ne_zero_of_im_pos hi
  have h1 := im_map_neg H.toIsHalfFold H.foldMap H.symm (mem_sdiff hζ h0).1 hi
  rw [H.cayley_eq hζ h0, norm_div, div_lt_one (norm_pos_iff.2 (H.sub_ne_zero' hζ h0))]
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos_of_neg_of_neg h1 H.im_neg]

/-- The invariance of `cayleyMap` under the fold. -/
private lemma cayley_fold (H : IsSol α ℓ m s σ L μ T F h w) {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    cayleyMap h w (cis (σ φ)) = cayleyMap h w (cis φ) := by
  rw [H.cayley_eq (cis_mem_halfDisc (H.mapsTo hφ)) (cis_ne_zero _),
    H.cayley_eq (cis_mem_halfDisc hφ) (cis_ne_zero _), H.foldMap.glue]

/-- The image of the open half disc. -/
private lemma image_cayley (H : IsSol α ℓ m s σ L μ T F h w) :
    cayleyMap h w '' openHalfDisc
      = ball 0 1 \ (fun φ ↦ cayleyMap h w (cis φ)) '' Icc 0 π := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ' : ζ ∈ closedHalfDisc := ⟨hζ.1.le, hζ.2.le⟩
    refine ⟨mem_ball_zero_iff.2 (H.norm_cayley_lt_one hζ' hζ.2), fun ⟨φ, hφ, h1⟩ ↦ ?_⟩
    have h2 := H.eq_of_cayley_eq hζ (cis_mem_halfDisc hφ) (cis_ne_zero _) h1
    have h3 := hζ.1
    rw [← h2, norm_cis] at h3
    exact h3.false
  · rintro ⟨hv, hv'⟩
    have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
    have h1v : 1 - v ≠ 0 := sub_ne_zero.2 fun h1 ↦ by simp [← h1] at hv1
    set u := (w - v * (starRingEnd ℂ) w) / (1 - v) with hu
    have hu1 : u - w = v * (w - (starRingEnd ℂ) w) / (1 - v) := by
      rw [hu]
      field_simp
      ring
    have hu2 : u - (starRingEnd ℂ) w = (w - (starRingEnd ℂ) w) / (1 - v) := by
      rw [hu]
      field_simp
      ring
    have hww : w - (starRingEnd ℂ) w ≠ 0 := fun h2 ↦
      H.im_neg.ne (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h2).symm)
    have huim : u.im < 0 := by
      have h2 : u.im = w.im * (1 - Complex.normSq v) / Complex.normSq (1 - v) := by
        rw [hu, Complex.div_im, ← sub_div]
        congr 1
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
        ring
      have h3 : Complex.normSq v < 1 := by
        rw [← Complex.sq_norm]
        exact pow_lt_one₀ (norm_nonneg _) hv1 two_ne_zero
      rw [h2]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos H.im_neg (by linarith))
        (Complex.normSq_pos.2 h1v)
    obtain ⟨z, hz, hzu⟩ : u ∈ F '' (closedBall 0 1 \ {0}) := by
      rw [H.foldMap.image_eq H.isFold]
      exact mem_univ _
    have hzi : 0 < z.im := by
      refine not_le.1 fun hle ↦ ?_
      have h2 : (starRingEnd ℂ) z ∈ closedHalfDisc :=
        ⟨by simpa using hz.1, by simpa using hle⟩
      have h3 := H.im_map_le h2 (by simpa using hz.2)
      rw [H.symm z hz, hzu, Complex.conj_im] at h3
      linarith
    have hzH : z ∈ closedHalfDisc := ⟨mem_closedBall_zero_iff.1 hz.1, hzi.le⟩
    have hgz : cayleyMap h w z = v := by
      rw [H.cayley_eq hzH hz.2, hzu, hu1, hu2, div_div_div_cancel_right₀ h1v,
        mul_div_cancel_right₀ _ hww]
    rcases hzH.1.lt_or_eq with hlt | heq
    · exact ⟨z, ⟨hlt, hzi⟩, hgz⟩
    · obtain ⟨φ, hφ, hzφ⟩ := exists_cis_of_im_nonneg heq hzi.le
      exact absurd ⟨φ, hφ, (congrArg (cayleyMap h w) hzφ).symm.trans hgz⟩ hv'

end IsSol

/-! ### The solution in the disc -/

/-- The inverse `E` of the half disc map, as in `exists_halfDiscInv`. -/
structure IsHalfInv (μ T : ℝ) (E : ℂ → ℂ) : Prop where
  /-- `E` is continuous up to the circle. -/
  cont : ContinuousOn E (closedBall 0 1)
  /-- `E` is holomorphic in the disc. -/
  diff : DifferentiableOn ℂ E (ball 0 1)
  /-- `E` maps the disc into the open half disc. -/
  ball : MapsTo E (ball 0 1) openHalfDisc
  /-- `E` maps the closed disc into the closed half disc. -/
  closed : MapsTo E (closedBall 0 1) closedHalfDisc
  /-- `E` is a right inverse. -/
  right : ∀ z ∈ closedBall (0 : ℂ) 1, halfDiscMap μ T (E z) = z
  /-- `E` is a left inverse on the closed half disc. -/
  left : ∀ ζ ∈ closedHalfDisc, halfDiscMap μ T ζ ∈ closedBall 0 1 ∧ E (halfDiscMap μ T ζ) = ζ
  /-- The half disc map sends the open half disc into the disc. -/
  opens : ∀ ζ ∈ openHalfDisc, halfDiscMap μ T ζ ∈ Metric.ball 0 1

/-- The half disc map has an inverse. -/
lemma exists_isHalfInv (μ : ℝ) (hT : 0 < T) : ∃ E, IsHalfInv μ T E := by
  obtain ⟨E, h1, h2, h3, h4, h5, h6, h7⟩ := exists_halfDiscInv μ hT
  exact ⟨E, h1, h2, h3, h4, h5, h6, h7⟩

namespace IsHalfInv

variable {E : ℂ → ℂ}

/-- The points of the rest of the circle come from the diameter. -/
private lemma rest (hE : IsHalfInv μ T E) (H : IsHalfFold α ℓ m s σ L μ T) {θ : ℝ}
    (hθ : θ ∈ Icc (α + ℓ) (α + 2 * π - m)) :
    ∃ t ∈ Icc (-1 : ℝ) 1, halfDiscMap μ T t = cis θ ∧ E (cis θ) = t := by
  have h1 := H.left
  have h2 := H.right
  rw [halfDiscArg, Real.cos_zero, mul_one] at h1
  rw [halfDiscArg, Real.cos_pi, mul_neg_one, Real.arctan_neg] at h2
  obtain ⟨t, ht, he⟩ := exists_halfDiscMap_ofReal_eq (μ := μ) (θ := θ) H.pos
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  exact ⟨t, ht, he, by rw [← he]; exact (hE.left _ (ofReal_mem_halfDisc ht)).2⟩

/-- The diameter goes to the rest of the circle. -/
lemma ofReal (hE : IsHalfInv μ T E) (H : IsHalfFold α ℓ m s σ L μ T) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ θ ∈ Icc (α + ℓ) (α + 2 * π - m), halfDiscMap μ T t = cis θ := by
  have hπ := Real.two_pi_pos
  have hn : ‖halfDiscMap μ T t‖ = 1 := norm_halfDiscMap_ofReal H.pos t
  set a := toIcoMod hπ (α - m) (halfDiscMap μ T t).arg with ha
  have haI := toIcoMod_mem_Ico hπ (α - m) (halfDiscMap μ T t).arg
  rw [← ha] at haI
  have hcis : halfDiscMap μ T t = cis a := by
    conv_lhs => rw [← cis_arg hn]
    refine cis_eq_cis_iff.2 ⟨toIcoDiv hπ (α - m) (halfDiscMap μ T t).arg, ?_⟩
    rw [ha, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  rcases le_or_gt (α + ℓ) a with h1 | h1
  · exact ⟨a, ⟨h1, by linarith [haI.2]⟩, hcis⟩
  rcases haI.1.lt_or_eq with h2 | h2
  · obtain ⟨φ, hφ, he⟩ := H.exists_arg (θ := a) ⟨h2.le, h1.le⟩
    have h3 : (t : ℂ) = cis φ := by
      have h4 := (hE.left _ (cis_mem_halfDisc hφ)).2
      rw [halfDiscMap_cis, he, ← hcis, (hE.left _ (ofReal_mem_halfDisc ht)).2] at h4
      exact h4
    have h4 : (cis φ).im = 0 := by rw [← h3, ofReal_im]
    rw [cis_im] at h4
    have h5 : φ = 0 ∨ φ = π := by
      rcases hφ.1.lt_or_eq with h6 | h6
      · rcases hφ.2.lt_or_eq with h7 | h7
        · exact absurd h4 (Real.sin_pos_of_pos_of_lt_pi h6 h7).ne'
        · exact Or.inr h7
      · exact Or.inl h6.symm
    rcases h5 with rfl | rfl
    · rw [H.left] at he
      exact absurd he h2.ne
    · rw [H.right] at he
      exact absurd he h1.ne'
  · have h3 := H.lt
    refine ⟨α + 2 * π - m, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [hcis, ← h2]
    exact cis_eq_cis_iff.2 ⟨-1, by push_cast; ring⟩

end IsHalfInv

/-- The solution built from the glued map and the inverse `E` of the half disc map. -/
private def solMap (h : ℂ → ℂ) (w : ℂ) (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  (cayleyMap h w (-1))⁻¹ * cayleyMap h w (E z)

/-- The hypotheses under which `solMap` is the solution. -/
private structure IsData (α ℓ m : ℝ) (s σ : ℝ → ℝ) (L : ℝ≥0) (μ T : ℝ) (F h : ℂ → ℂ) (w : ℂ)
    (E : ℂ → ℂ) : Prop extends IsSol α ℓ m s σ L μ T F h w where
  /-- `E` is the inverse of the half disc map. -/
  inv : IsHalfInv μ T E
  /-- `w` is the value of `F` at the point that goes to the centre. -/
  value : w = F (E 0)

/-- The data of the solution exist. -/
private lemma exists_isData (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) (α : ℝ) :
    ∃ (σ : ℝ → ℝ) (L : ℝ≥0) (μ T : ℝ) (F h : ℂ → ℂ) (w : ℂ) (E : ℂ → ℂ),
      IsData α ℓ m s σ L μ T F h w E := by
  obtain ⟨σ, L, μ, T, H⟩ := exists_isHalfFold hs hL hℓm α
  obtain ⟨E, hE⟩ := exists_isHalfInv μ H.pos
  obtain ⟨F, hF, hsym⟩ := exists_symm_isFoldMap H
  obtain ⟨h, hc, hd, -, he⟩ := hF.exists_eq
  have hz₀ : E 0 ∈ openHalfDisc := hE.ball (mem_ball_self one_pos)
  have hw : (F (E 0)).im < 0 :=
    im_map_neg H hF hsym (mem_closedBall_zero_iff.2 hz₀.1.le) hz₀.2
  exact ⟨σ, L, μ, T, F, h, _, E, ⟨H, hF, hsym, hc, hd, he, hw⟩, hE, rfl⟩

namespace IsData

variable {F h E : ℂ → ℂ} {w : ℂ}

/-- The normalizing factor has modulus `1`. -/
private lemma norm_factor (D : IsData α ℓ m s σ L μ T F h w E) :
    ‖(cayleyMap h w (-1))⁻¹‖ = 1 := by
  rw [norm_inv, D.norm_cayley_of_im_eq_zero neg_one_mem_halfDisc (by simp), inv_one]

/-- The normalizing factor is not `0`. -/
private lemma factor_ne_zero (D : IsData α ℓ m s σ L μ T F h w E) :
    (cayleyMap h w (-1))⁻¹ ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [D.norm_factor]; exact one_ne_zero)

/-- The solution in the coordinate of the half disc. -/
private lemma map_half (D : IsData α ℓ m s σ L μ T F h w E) {ζ : ℂ} (hζ : ζ ∈ closedHalfDisc) :
    solMap h w E (halfDiscMap μ T ζ) = (cayleyMap h w (-1))⁻¹ * cayleyMap h w ζ := by
  rw [solMap, (D.inv.left ζ hζ).2]

/-- The solution on the two arcs. -/
private lemma map_arg (D : IsData α ℓ m s σ L μ T F h w E) {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    solMap h w E (cis (halfDiscArg μ T φ))
      = (cayleyMap h w (-1))⁻¹ * cayleyMap h w (cis φ) := by
  rw [← halfDiscMap_cis, D.map_half (cis_mem_halfDisc hφ)]

/-- The points of the first arc come from the half circle. -/
private lemma exists_arg_add (D : IsData α ℓ m s σ L μ T F h w E) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    ∃ φ ∈ Icc 0 π, halfDiscArg μ T φ = α + x :=
  D.toIsHalfFold.exists_arg ⟨by linarith [hx.1, D.arc.pos_right], by linarith [hx.2]⟩

/-- The solution takes the same value at the identified points. -/
private lemma glue (D : IsData α ℓ m s σ L μ T F h w E) : ∀ x ∈ Icc 0 ℓ,
    solMap h w E (cis (α + x)) = solMap h w E (cis (α - s x)) := by
  refine (D.toIsHalfFold.glue_iff _).2 fun φ hφ ↦ ?_
  rw [D.map_half (cis_mem_halfDisc (D.mapsTo hφ)), D.map_half (cis_mem_halfDisc hφ),
    D.cayley_fold hφ]

/-- The solution is injective in the disc. -/
private lemma injOn_ball (D : IsData α ℓ m s σ L μ T F h w E) :
    InjOn (solMap h w E) (ball 0 1) := by
  intro a ha b hb hab
  have haH := D.inv.ball ha
  have hbH := D.inv.ball hb
  have h1 := D.eq_of_cayley_eq haH ⟨hbH.1.le, hbH.2.le⟩ (IsSol.ne_zero_of_im_pos hbH.2)
    (mul_left_cancel₀ D.factor_ne_zero hab).symm
  rw [← D.inv.right a (ball_subset_closedBall ha), ← D.inv.right b (ball_subset_closedBall hb),
    h1]

/-- `solMap` is a disc welding. -/
private lemma isDiscWelding (D : IsData α ℓ m s σ L μ T F h w E) :
    IsDiscWelding α ℓ m s (solMap h w E) := by
  have hz₀ : E 0 ∈ openHalfDisc := D.inv.ball (mem_ball_self one_pos)
  refine ⟨?_, fun z hz ↦ ?_, D.injOn_ball, ?_, fun θ hθ ↦ ?_, ?_, D.glue⟩
  · exact continuousOn_const.mul (D.continuousOn_cayley.comp D.inv.cont D.inv.closed)
  · exact (((D.differentiableAt_cayley (D.inv.ball hz)).comp z
      (D.inv.diff.differentiableAt (isOpen_ball.mem_nhds hz))).const_mul _).differentiableWithinAt
  · have h1 : cayleyMap h w (E 0) = 0 := by
      rw [D.cayley_eq ⟨hz₀.1.le, hz₀.2.le⟩ (IsSol.ne_zero_of_im_pos hz₀.2), ← D.value, sub_self,
        zero_div]
    rw [solMap, h1, mul_zero]
  · obtain ⟨t, ht, -, h1⟩ := D.inv.rest D.toIsHalfFold hθ
    rw [solMap, h1, norm_mul, D.norm_factor, one_mul]
    exact D.norm_cayley_of_im_eq_zero (ofReal_mem_halfDisc ht) (ofReal_im t)
  · rw [← D.map_neg_one, D.map_half neg_one_mem_halfDisc,
      inv_mul_cancel₀ (show cayleyMap h w (-1) ≠ 0 from
        fun h0 ↦ D.factor_ne_zero (by rw [h0, inv_zero]))]

/-- The solution is injective on the first arc. -/
private lemma injOn_arc (D : IsData α ℓ m s σ L μ T F h w E) :
    InjOn (fun x ↦ solMap h w E (cis (α + x))) (Icc 0 ℓ) := by
  have hs := D.arc
  intro x hx y hy hxy
  obtain ⟨φ, hφ, hφx⟩ := D.exists_arg_add hx
  obtain ⟨ψ, hψ, hψy⟩ := D.exists_arg_add hy
  simp only at hxy
  rw [← hφx, ← hψy, D.map_arg hφ, D.map_arg hψ] at hxy
  have h1 := D.map_eq_of_cayley_eq (cis_mem_halfDisc hφ) (cis_ne_zero _)
    (cis_mem_halfDisc hψ) (cis_ne_zero _) (mul_left_cancel₀ D.factor_ne_zero hxy)
  have hinj : InjOn cis (Icc 0 π) := (cis_injOn_Ico 0).mono
    (Icc_subset_Ico_right (by linarith [Real.pi_pos]))
  rcases D.foldMap.eq_or_eq D.isFold h1 with h2 | h2
  · rw [hinj hψ hφ h2, hφx] at hψy
    exact add_left_cancel hψy
  · rw [hinj hψ (D.mapsTo hφ) h2, D.conj φ hφ x hx hφx] at hψy
    have h4 := hs.mem_Icc hx
    have h5 : s x = s 0 := by
      rw [hs.map_zero]
      linarith [h4.1, hy.1]
    have h6 := hs.strictMonoOn.injOn hx (left_mem_Icc.2 hs.length_pos.le) h5
    linarith [hy.1, h4.1]

/-- The value at the point `0` of the diameter is not taken at another point of the diameter. -/
private lemma eq_zero_of_cayley_eq (D : IsData α ℓ m s σ L μ T F h w E) {v : ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hgv : cayleyMap h w v = cayleyMap h w (0 : ℝ)) : v = 0 := by
  by_contra h0
  have hv0 : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  have h1 := D.cayley_eq (ofReal_mem_halfDisc hv) hv0
  rw [hgv, ofReal_zero, IsSol.cayley_zero,
    eq_div_iff (D.sub_ne_zero' (ofReal_mem_halfDisc hv) hv0), one_mul, sub_right_inj] at h1
  exact D.im_neg.ne (Complex.conj_eq_iff_im.1 h1)

/-- `cayleyMap` is injective on the diameter without its right end point. -/
private lemma injOn_diameter (D : IsData α ℓ m s σ L μ T F h w E) :
    InjOn (fun t : ℝ ↦ cayleyMap h w t) (Ico (-1 : ℝ) 1) := by
  intro t ht u hu hgtu
  simp only at hgtu
  have htI := Ico_subset_Icc_self ht
  have huI := Ico_subset_Icc_self hu
  by_cases ht0 : t = 0
  · rw [ht0, D.eq_zero_of_cayley_eq huI (by rw [← hgtu, ht0])]
  by_cases hu0 : u = 0
  · exact absurd (D.eq_zero_of_cayley_eq htI (by rw [hgtu, hu0])) ht0
  have hinner : ∀ c d : ℝ, c ∈ Ioo (-1 : ℝ) 1 → d ∈ Icc (-1 : ℝ) 1 → c ≠ 0 → d ≠ 0 →
      cayleyMap h w c = cayleyMap h w d → c = d := by
    intro c d hcI hdI hc0 hd0 hcd
    have hcb : (c : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, ofReal_ne_zero.2 hc0⟩
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
      exact hcI
    have hdH := ofReal_mem_halfDisc hdI
    have h1 := D.foldMap.eq_of_eq D.isFold hcb (IsSol.mem_sdiff hdH (ofReal_ne_zero.2 hd0))
      (D.map_eq_of_cayley_eq (ofReal_mem_halfDisc (Ioo_subset_Icc_self hcI))
        (ofReal_ne_zero.2 hc0) hdH (ofReal_ne_zero.2 hd0) hcd).symm
    exact_mod_cast h1.symm
  rcases ht.1.lt_or_eq with h1 | h1
  · exact hinner t u ⟨h1, ht.2⟩ huI ht0 hu0 hgtu
  rcases hu.1.lt_or_eq with h2 | h2
  · exact (hinner u t ⟨h2, hu.2⟩ htI hu0 ht0 hgtu.symm).symm
  rw [← h1, ← h2]

/-- A point of the rest of the circle, without its last end point, comes from `[-1, 1)`. -/
private lemma rest_Ico (D : IsData α ℓ m s σ L μ T F h w E) {θ : ℝ}
    (hθ : θ ∈ Ico (α + ℓ) (α + 2 * π - m)) :
    ∃ t ∈ Ico (-1 : ℝ) 1, halfDiscMap μ T t = cis θ ∧ E (cis θ) = t := by
  have hs := D.arc
  obtain ⟨t, ht, h1, h2⟩ := D.inv.rest D.toIsHalfFold (Ico_subset_Icc_self hθ)
  refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, h1, h2⟩
  rintro rfl
  have h0 : cis 0 = 1 := by simp [cis]
  rw [ofReal_one, ← h0, halfDiscMap_cis, D.left] at h1
  have h3 : cis (α + 2 * π - m) = cis θ := by
    rw [← h1]
    exact cis_eq_cis_iff.2 ⟨1, by push_cast; ring⟩
  have h4 : α + 2 * π - m ∈ Ico (α + ℓ) (α + ℓ + 2 * π) :=
    ⟨by linarith [D.lt], by linarith [hs.length_pos, hs.pos_right]⟩
  have h5 : θ ∈ Ico (α + ℓ) (α + ℓ + 2 * π) :=
    ⟨hθ.1, by linarith [hθ.2, hs.length_pos, hs.pos_right]⟩
  exact hθ.2.ne' (cis_injOn_Ico _ h4 h5 h3)

/-- The solution is injective on the rest of the circle. -/
private lemma injOn_rest (D : IsData α ℓ m s σ L μ T F h w E) :
    InjOn (fun θ ↦ solMap h w E (cis θ)) (Ico (α + ℓ) (α + 2 * π - m)) := by
  have hs := D.arc
  intro a ha b hb hab
  obtain ⟨t, ht, hta, hEa⟩ := D.rest_Ico ha
  obtain ⟨u, hu, hub, hEb⟩ := D.rest_Ico hb
  have hsub : Ico (α + ℓ) (α + 2 * π - m) ⊆ Ico (α + ℓ) (α + ℓ + 2 * π) :=
    Ico_subset_Ico_right (by linarith [hs.length_pos, hs.pos_right])
  refine cis_injOn_Ico _ (hsub ha) (hsub hb) ?_
  rw [← hta, ← hub]
  congr 2
  refine D.injOn_diameter ht hu ?_
  simp only [solMap, hEa, hEb] at hab
  exact mul_left_cancel₀ D.factor_ne_zero hab

/-- The first arc, without its end, goes into the open disc. -/
private lemma norm_lt_one (D : IsData α ℓ m s σ L μ T F h w E) {x : ℝ} (hx : x ∈ Ico 0 ℓ) :
    ‖solMap h w E (cis (α + x))‖ < 1 := by
  obtain ⟨φ, hφ, hφx⟩ := D.exists_arg_add (Ico_subset_Icc_self hx)
  rw [← hφx, D.map_arg hφ, norm_mul, D.norm_factor, one_mul]
  refine D.norm_cayley_lt_one (cis_mem_halfDisc hφ) ?_
  rw [cis_im]
  refine Real.sin_pos_of_pos_of_lt_pi (hφ.1.lt_of_ne fun h0 ↦ ?_) (hφ.2.lt_of_ne fun h0 ↦ ?_)
  · rw [← h0, D.left] at hφx
    linarith [hx.1, D.arc.pos_right]
  · rw [h0, D.right] at hφx
    linarith [hx.2]

/-- The image of the first arc is the image of the half circle. -/
private lemma image_arc (D : IsData α ℓ m s σ L μ T F h w E) :
    (fun x ↦ solMap h w E (cis (α + x))) '' Icc 0 ℓ
      = (fun v ↦ (cayleyMap h w (-1))⁻¹ * v) ''
        ((fun φ : ℝ ↦ cayleyMap h w (cis φ)) '' Icc 0 π) := by
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨φ, hφ, hφx⟩ := D.exists_arg_add hx
    exact ⟨φ, hφ, by simp only [← hφx, D.map_arg hφ]⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨x, hx, ⟨h1, -⟩ | ⟨-, h2⟩⟩ := D.toIsHalfFold.cases hφ
    · exact ⟨x, hx, by simp only [← h1, D.map_arg hφ]⟩
    · exact ⟨x, hx, by simp only [D.glue x hx, ← h2, D.map_arg hφ]⟩

/-- The solution maps the disc onto the complement of the arc. -/
private lemma image_ball (D : IsData α ℓ m s σ L μ T F h w E) :
    solMap h w E '' ball 0 1
      = ball 0 1 \ (fun x ↦ solMap h w E (cis (α + x))) '' Icc 0 ℓ := by
  set κ := (cayleyMap h w (-1))⁻¹ with hκ
  have hκ0 : κ ≠ 0 := D.factor_ne_zero
  have hκ1 : ‖κ‖ = 1 := D.norm_factor
  have himE : solMap h w E '' Metric.ball 0 1
      = (fun v ↦ κ * v) '' (cayleyMap h w '' openHalfDisc) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨E z, D.inv.ball hz, rfl⟩
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact ⟨_, D.inv.opens ζ hζ, D.map_half ⟨hζ.1.le, hζ.2.le⟩⟩
  have hball : (fun v ↦ κ * v) '' Metric.ball (0 : ℂ) 1 = Metric.ball 0 1 := by
    refine Subset.antisymm ?_ fun v hv ↦ ⟨κ⁻¹ * v, ?_, mul_inv_cancel_left₀ hκ0 v⟩
    · rintro _ ⟨v, hv, rfl⟩
      simpa [hκ1] using hv
    · simpa [hκ1] using hv
  rw [himE, D.image_arc, D.toIsSol.image_cayley, image_sdiff (mul_right_injective₀ hκ0), ← hκ,
    hball]

end IsData

/-- The solution and its properties. -/
lemma exists_solution (hs : IsArcIdentification ℓ m s)
    (hL : IsBiLipschitzOn s (Icc 0 ℓ)) (hℓm : ℓ + m < 2 * π) (α : ℝ) :
    ∃ f, IsDiscWelding α ℓ m s f ∧ InjOn (fun x ↦ f (cis (α + x))) (Icc 0 ℓ) ∧
      InjOn (fun θ ↦ f (cis θ)) (Ico (α + ℓ) (α + 2 * π - m)) ∧
      (∀ x ∈ Ico 0 ℓ, ‖f (cis (α + x))‖ < 1) ∧
      f '' ball 0 1 = ball 0 1 \ (fun x ↦ f (cis (α + x))) '' Icc 0 ℓ := by
  obtain ⟨σ, L, μ, T, F, h, w, E, D⟩ := exists_isData hs hL hℓm α
  exact ⟨_, D.isDiscWelding, D.injOn_arc, D.injOn_rest, fun x hx ↦ D.norm_lt_one hx,
    D.image_ball⟩

end PolyaTchebotarev
