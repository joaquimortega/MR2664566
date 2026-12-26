/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.ContinuityAux

/-!
# Continuity up to the circle of the solutions of the linear problem

`IsFold.exists_continuous_solution`: the solution with pole at `z₀` extends continuously to the
closed disc, and the extension is invariant under the fold. For `θ₀` on the circle one takes two
boxes, with sides on radii, around `θ₀` and `σ θ₀`, whose ends on the circle correspond by `σ` and
such that the images of their sides in the disc are short (length-area argument). The maximum
principle for the union of the boxes bounds the oscillation of the solution.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {σ : ℝ → ℝ} {L : ℝ≥0}

/-- The norm of the derivative along the circle of radius `r` at the angle `θ`. -/
private def speed (F : ℂ → ℂ) (θ r : ℝ) : ℝ≥0∞ := ‖deriv F (circleMap 0 r θ)‖ₑ

/-- `speed` is measurable. -/
private lemma measurable_speed (F : ℂ → ℂ) : Measurable (Function.uncurry (speed F)) :=
  (measurable_deriv F).eNorm.comp
    (by simp only [circleMap]; fun_prop :
      Continuous fun p : ℝ × ℝ => circleMap 0 p.2 p.1).measurable

/-- The part of the disc of radius `> s`. -/
private def annulus (s : ℝ) : Set ℂ := {z | s < ‖z‖ ∧ ‖z‖ < 1}

/-- The annuli are measurable. -/
private lemma measurableSet_annulus (s : ℝ) : MeasurableSet (annulus s) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-- Cauchy-Schwarz for a double integral. -/
private lemma sq_lintegral_lintegral_le {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (W I : Set ℝ) :
    (∫⁻ x in W, ∫⁻ y in I, f x y) ^ 2 ≤
      volume W * volume I * ∫⁻ x in W, ∫⁻ y in I, f x y ^ 2 := by
  set μ := (volume.restrict W).prod (volume.restrict I)
  have h1 : ∫⁻ x in W, ∫⁻ y in I, f x y = ∫⁻ p, Function.uncurry f p ∂μ :=
    (lintegral_prod _ hf.aemeasurable).symm
  have h2 : ∫⁻ x in W, ∫⁻ y in I, f x y ^ 2 = ∫⁻ p, Function.uncurry f p ^ 2 ∂μ :=
    (lintegral_prod (fun p ↦ Function.uncurry f p ^ 2) (hf.pow_const 2).aemeasurable).symm
  have h3 : volume W * volume I = μ univ := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  rw [h1, h2, h3, mul_comm]
  refine (pow_le_pow_left h 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

/-- The energy of the sector of angles `W`, near the circle, in polar coordinates. -/
private lemma lintegral_speed_sq_le (F : ℂ → ℂ) {s t : ℝ} (hs : 1 / 2 ≤ s) {W : Set ℝ}
    (hW : W ⊆ Ioc t (t + 2 * π)) :
    ∫⁻ θ in W, ∫⁻ r in Ioo s 1, speed F θ r ^ 2 ≤
      2 * ∫⁻ z in annulus s, ‖deriv F z‖ₑ ^ 2 := by
  set g : ℂ → ℝ≥0∞ := (annulus s).indicator fun z ↦ ‖deriv F z‖ₑ ^ 2 with hg
  have hgm : Measurable g :=
    ((measurable_deriv F).eNorm.pow_const 2).indicator (measurableSet_annulus s)
  rw [← lintegral_indicator (measurableSet_annulus s), ← hg,
    ← TauCeti.lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral hgm 0 t,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine (lintegral_mono_set hW).trans (lintegral_mono fun θ ↦ ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
    (lintegral_mono_set fun r (hr : r ∈ Ioo s 1) ↦ show (0 : ℝ) < r by linarith [hr.1])
  have hr0 : 0 < r := by linarith [hr.1]
  have hmem : circleMap 0 r θ ∈ annulus s := by
    simpa [annulus, abs_of_pos hr0] using hr
  have h2 : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ENNReal.one_le_ofReal]
    linarith [hr.1]
  rw [hg, indicator_of_mem hmem, ← mul_assoc]
  exact le_mul_of_one_le_left zero_le h2

/-- Length-area estimate for a window of angles and radii `> s`. -/
private lemma lintegral_speed_le (F : ℂ → ℂ) {s t : ℝ} (hs : 1 / 2 ≤ s) {W : Set ℝ}
    (hW : W ⊆ Ioc t (t + 2 * π)) {κ B : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hE : 2 * ∫⁻ z in annulus s, ‖deriv F z‖ₑ ^ 2 ≤ ENNReal.ofReal (κ ^ 2))
    (hvol : volume W * volume (Ioo s 1) ≤ ENNReal.ofReal (B ^ 2)) :
    ∫⁻ θ in W, ∫⁻ r in Ioo s 1, speed F θ r ≤ ENNReal.ofReal (B * κ) := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero]
  refine (sq_lintegral_lintegral_le (measurable_speed F) _ _).trans ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg hB hκ), mul_pow, ENNReal.ofReal_mul (sq_nonneg B)]
  exact mul_le_mul' hvol ((lintegral_speed_sq_le F hs hW).trans hE)

/-- The energy near the circle tends to `0`. -/
private lemma exists_annulus_energy_le (F : ℂ → ℂ) {r₀ : ℝ}
    (hfin : ∫⁻ z in annulus r₀, ‖deriv F z‖ₑ ^ 2 ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ d > 0, ∀ s, 1 - d < s → r₀ ≤ s → ∫⁻ z in annulus s, ‖deriv F z‖ₑ ^ 2 ≤ ε := by
  set r : ℕ → ℝ := fun n ↦ max r₀ (1 - 1 / (n + 1)) with hr
  have hmono : Antitone fun n ↦ annulus (r n) := by
    intro m n hmn z hz
    refine ⟨lt_of_le_of_lt ?_ hz.1, hz.2⟩
    simp only [hr]
    gcongr
  have hinter : ⋂ n, annulus (r n) = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    rw [mem_iInter] at hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (hz 0).2)
    have h1 : 1 - 1 / ((n : ℝ) + 1) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) (hz n).1
    linarith
  set μ := volume.withDensity fun z ↦ ‖deriv F z‖ₑ ^ 2
  have happ (n : ℕ) : μ (annulus (r n)) = ∫⁻ z in annulus (r n), ‖deriv F z‖ₑ ^ 2 :=
    withDensity_apply _ (measurableSet_annulus _)
  have h0 : μ (annulus (r 0)) ≠ ∞ := by
    rw [happ]
    exact ne_top_of_le_ne_top hfin (lintegral_mono_set fun z hz ↦
      ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩)
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (measurableSet_annulus (r n)).nullMeasurableSet) hmono ⟨0, h0⟩
  rw [hinter, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const (pos_iff_ne_zero.2 hε)).exists
  refine ⟨1 / (n + 1), by positivity, fun s hs hs0 ↦ ?_⟩
  refine le_trans (lintegral_mono_set fun z hz ↦ ?_) ((happ n).symm.trans_le hn)
  exact ⟨lt_of_le_of_lt (max_le hs0 hs.le) hz.1, hz.2⟩

/-- A function with small mean is small at some point of an interval, outside a null set. -/
private lemma exists_mem_le_of_lintegral_le {f : ℝ → ℝ≥0∞} {p q c : ℝ} (hpq : p < q) (hc : 0 < c)
    (hf : ∫⁻ x in Ioo p q, f x ≤ ENNReal.ofReal (c * (q - p))) {P : ℝ → Prop}
    (hP : ∀ᵐ x, P x) : ∃ x ∈ Ioo p q, P x ∧ f x ≤ ENNReal.ofReal (2 * c) := by
  by_contra! hcon
  have h : ENNReal.ofReal (2 * c) * volume (Ioo p q) ≤ ∫⁻ x in Ioo p q, f x := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hP, ae_restrict_mem measurableSet_Ioo] with x hx hxm
    exact (hcon x hxm hx).le
  rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (sub_nonneg.2 hpq.le))).1 (h.trans hf)
  nlinarith [mul_pos hc (sub_pos.2 hpq)]

/-- A fold has Lipschitz constant at least `1`. -/
private lemma IsFold.dist_le (h : IsFold σ L) (x y : ℝ) :
    |σ x - σ y| ≤ max (L : ℝ) 1 * |x - y| := by
  refine (h.lipschitz.dist_le_mul x y).trans ?_
  rw [Real.dist_eq]
  gcongr
  exact le_max_left _ _

/-- `σ (x + 2πk) = σ x - 2πk`. -/
private lemma IsFold.add_int_mul (h : IsFold σ L) (x : ℝ) (k : ℤ) :
    σ (x + k * (2 * π)) = σ x - k * (2 * π) := by
  have hper : Function.Periodic (fun x ↦ σ x + x) (2 * π) := fun y ↦ by
    simp only [h.add_two_pi]; ring
  have := hper.int_mul k x
  linarith

/-- The open sector of angles `(α, β)` and radii `(r, 1)`. -/
private def box (r α β : ℝ) : Set ℂ :=
  cexp '' {v | Real.log r < v.re ∧ v.re < 0 ∧ α < v.im ∧ v.im < β}

/-- The image of an open rectangle by the exponential is open. -/
private lemma isOpen_image_exp_rect (a b α β : ℝ) :
    IsOpen (cexp '' {v | a < v.re ∧ v.re < b ∧ α < v.im ∧ v.im < β}) :=
  isOpenMap_exp _ <| (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)))

/-- The boxes are open. -/
private lemma isOpen_box (r α β : ℝ) : IsOpen (box r α β) := isOpen_image_exp_rect _ _ _ _

/-- Polar coordinates through the exponential. -/
private lemma circleMap_eq_exp {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    circleMap 0 r θ = cexp (Real.log r + θ * I) := by
  rw [circleMap_zero, Complex.exp_add, ← ofReal_exp, Real.exp_log hr]

/-- The moduli in a box are between `r` and `1`. -/
private lemma norm_of_mem_box {r α β : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ box r α β) :
    r < ‖z‖ ∧ ‖z‖ < 1 := by
  obtain ⟨v, ⟨h1, h2, -⟩, rfl⟩ := hz
  rw [Complex.norm_exp]
  exact ⟨(Real.log_lt_iff_lt_exp hr).1 h1, Real.exp_lt_one_iff.2 h2⟩

/-- The points of a circle that are in a box. -/
private lemma circleMap_mem_box_iff {r α β : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : r < ρ) (hρ1 : ρ < 1)
    (θ : ℝ) : circleMap 0 ρ θ ∈ box r α β ↔ ∃ k : ℤ, θ + k * (2 * π) ∈ Ioo α β := by
  have hρ0 := hr.trans hρ
  rw [circleMap_eq_exp hρ0]
  constructor
  · rintro ⟨v, ⟨-, -, h3, h4⟩, hv⟩
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 hv
    have him : v.im = θ + k * (2 * π) := by simp [hk]
    exact ⟨k, him ▸ h3, him ▸ h4⟩
  · rintro ⟨k, h1, h2⟩
    refine ⟨Real.log ρ + θ * I + k * (2 * π * I), ?_, ?_⟩
    · have hre : (Real.log ρ + θ * I + k * (2 * π * I) : ℂ).re = Real.log ρ := by simp
      have him : (Real.log ρ + θ * I + k * (2 * π * I) : ℂ).im = θ + k * (2 * π) := by simp
      simp only [mem_ofPred_eq, hre, him]
      exact ⟨Real.log_lt_log hr hρ, Real.log_neg hρ0 hρ1, h1, h2⟩
    · exact exp_eq_exp_iff_exists_int.2 ⟨k, rfl⟩

/-- The points of the frontier of a box that are in the disc are on its top or on its sides. -/
private lemma frontier_box {r α β : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ frontier (box r α β))
    (hz1 : ‖z‖ < 1) :
    (∃ θ ∈ Icc α β, z = circleMap 0 r θ) ∨
      ∃ ρ ∈ Ico r 1, z = circleMap 0 ρ α ∨ z = circleMap 0 ρ β := by
  set K : Set ℂ := Icc (Real.log r) 0 ×ℂ Icc α β
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : box r α β ⊆ cexp '' K := image_mono fun v hv ↦
    ⟨⟨hv.1.le, hv.2.1.le⟩, ⟨hv.2.2.1.le, hv.2.2.2.le⟩⟩
  rw [(isOpen_box r α β).frontier_eq] at hz
  obtain ⟨v, ⟨⟨h1, -⟩, h3, h4⟩, rfl⟩ :=
    closure_minimal hsub (hK.image continuous_exp).isClosed hz.1
  have hv0 : v.re < 0 := by rwa [Complex.norm_exp, Real.exp_lt_one_iff] at hz1
  have hpol : cexp v = circleMap 0 (Real.exp v.re) v.im := by
    rw [circleMap_eq_exp (Real.exp_pos _), Real.log_exp, re_add_im]
  have hle : r ≤ Real.exp v.re := (Real.log_le_iff_le_exp hr).1 h1
  have hmem : Real.exp v.re ∈ Ico r 1 := ⟨hle, Real.exp_lt_one_iff.2 hv0⟩
  rcases h1.eq_or_lt with h | h
  · refine .inl ⟨v.im, ⟨h3, h4⟩, ?_⟩
    rw [hpol, ← h, Real.exp_log hr]
  rcases h3.eq_or_lt with h' | h'
  · exact .inr ⟨_, hmem, .inl (by rw [hpol, ← h'])⟩
  rcases h4.eq_or_lt with h'' | h''
  · exact .inr ⟨_, hmem, .inr (by rw [hpol, h''])⟩
  exact absurd ⟨v, ⟨h, hv0, h', h''⟩, rfl⟩ hz.2

/-- The increment along an arc of the circle of radius `r`. -/
private lemma enorm_sub_le_arc {F : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hF : DifferentiableOn ℂ F O)
    {r p q : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hmem : ∀ θ ∈ Icc p q, circleMap 0 r θ ∈ O)
    {θ θ' : ℝ} (hθ : θ ∈ Icc p q) (hθ' : θ' ∈ Icc p q) :
    ‖F (circleMap 0 r θ) - F (circleMap 0 r θ')‖ₑ ≤ ∫⁻ t in Ioc p q, speed F t r := by
  wlog hle : θ' ≤ θ generalizing θ θ'
  · rw [← eNorm_neg, neg_sub]
    exact this hθ' hθ (le_of_not_ge hle)
  have h := TauCeti.edist_comp_le_lintegral_Ioc hO hF (γ := circleMap 0 r)
    (a := θ') (b := θ) (contDiff_circleMap 0 r).contDiffOn hle
    fun t ht ↦ hmem t ⟨hθ'.1.trans ht.1, ht.2.trans hθ.2⟩
  rw [edist_comm, eDist_eq_eNorm_sub] at h
  refine h.trans ((lintegral_mono fun t ↦ ?_).trans
    (lintegral_mono_set (Ioc_subset_Ioc hθ'.1 hθ.2)))
  refine mul_le_of_le_one_left zero_le ?_
  rw [deriv_circleMap, ← ofReal_norm, ENNReal.ofReal_le_one]
  simpa [abs_of_nonneg hr] using hr1

/-- The increment along a radius, from the circle of radius `r` to the unit circle. -/
private lemma enorm_sub_le_radius {F : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hF : DifferentiableOn ℂ F O) {s r θ : ℝ} (hsr : s < r) (hr1 : r < 1)
    (hmem : ∀ ρ ∈ Ioo s 1, circleMap 0 ρ θ ∈ O) {l : ℂ}
    (hl : Tendsto (fun ρ : ℝ ↦ F (circleMap 0 ρ θ)) (𝓝[<] 1) (𝓝 l)) :
    (∀ ρ ∈ Ico r 1, ‖F (circleMap 0 ρ θ) - F (circleMap 0 r θ)‖ₑ ≤
        ∫⁻ t in Ioo s 1, speed F θ t) ∧
      ‖l - F (circleMap 0 r θ)‖ₑ ≤ ∫⁻ t in Ioo s 1, speed F θ t := by
  have h1 : ∀ ρ ∈ Ico r 1, ‖F (circleMap 0 ρ θ) - F (circleMap 0 r θ)‖ₑ ≤
      ∫⁻ t in Ioo s 1, speed F θ t := fun ρ hρ ↦ by
    have h := radial_chord hO hF 0 θ hρ.1 fun t ht ↦
      hmem t ⟨hsr.trans_le ht.1, ht.2.trans_lt hρ.2⟩
    rw [edist_comm, eDist_eq_eNorm_sub] at h
    exact h.trans (lintegral_mono_set fun t ht ↦ ⟨hsr.trans ht.1, ht.2.trans_lt hρ.2⟩)
  refine ⟨h1, le_of_tendsto (hl.sub_const _).eNorm ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ using h1 ρ ⟨hρ.1.le, hρ.2⟩

/-- A bound of the extended norm gives a bound of the norm. -/
private lemma norm_le_of_enorm_le {x : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ₑ ≤ ENNReal.ofReal c) :
    ‖x‖ ≤ c := by
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hc] at h

/-- The data of the two boxes: the ends `a < θ₀ < b` and the radius `r`, such that the solution
is within `M` of `w a` on the sides and on the tops of the boxes. -/
private structure GoodBoxes (σ : ℝ → ℝ) (F : ℂ → ℂ) (w : ℝ → ℂ) (a b r M : ℝ) : Prop where
  top : ∀ θ ∈ Icc a b, ‖F (circleMap 0 r θ) - w a‖ ≤ M
  top' : ∀ θ ∈ Icc (σ b) (σ a), ‖F (circleMap 0 r θ) - w a‖ ≤ M
  side : ∀ θ, θ = a ∨ θ = b ∨ θ = σ a ∨ θ = σ b →
    ∀ ρ ∈ Ico r 1, ‖F (circleMap 0 ρ θ) - w a‖ ≤ M

/-- The estimate of the solution on the sides and the tops, from the lengths of their images. -/
private lemma goodBoxes_of_lengths {F : ℂ → ℂ} {w : ℝ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hF : DifferentiableOn ℂ F O) {s r p q p' q' a b c : ℝ} (hsr : s < r) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hc : 0 ≤ c) (hmem : ∀ ρ ∈ Ioo s 1, ∀ θ, circleMap 0 ρ θ ∈ O)
    (ha : a ∈ Icc p q) (hb : b ∈ Icc p q) (hσa : σ a ∈ Icc p' q') (hσb : σ b ∈ Icc p' q')
    (hw : w (σ a) = w a)
    (htop : ∫⁻ t in Ioc p q, speed F t r ≤ ENNReal.ofReal c)
    (htop' : ∫⁻ t in Ioc p' q', speed F t r ≤ ENNReal.ofReal c)
    (hside : ∀ θ, θ = a ∨ θ = b ∨ θ = σ a ∨ θ = σ b →
      (∫⁻ t in Ioo s 1, speed F θ t ≤ ENNReal.ofReal c) ∧
        Tendsto (fun ρ : ℝ ↦ F (circleMap 0 ρ θ)) (𝓝[<] 1) (𝓝 (w θ))) :
    GoodBoxes σ F w a b r (4 * c) := by
  have hmemr (θ : ℝ) : circleMap 0 r θ ∈ O := hmem r ⟨hsr, hr1⟩ θ
  have harc {p q θ θ' : ℝ} (h : ∫⁻ t in Ioc p q, speed F t r ≤ ENNReal.ofReal c)
      (hθ : θ ∈ Icc p q) (hθ' : θ' ∈ Icc p q) :
      ‖F (circleMap 0 r θ) - F (circleMap 0 r θ')‖ ≤ c :=
    norm_le_of_enorm_le hc
      ((enorm_sub_le_arc hO hF hr0 hr1.le (fun t _ ↦ hmemr t) hθ hθ').trans h)
  have hrad (θ : ℝ) (h : θ = a ∨ θ = b ∨ θ = σ a ∨ θ = σ b) :
      (∀ ρ ∈ Ico r 1, ‖F (circleMap 0 ρ θ) - F (circleMap 0 r θ)‖ ≤ c) ∧
        ‖w θ - F (circleMap 0 r θ)‖ ≤ c := by
    have h' := enorm_sub_le_radius hO hF hsr hr1 (fun ρ hρ ↦ hmem ρ hρ θ) (hside θ h).2
    exact ⟨fun ρ hρ ↦ norm_le_of_enorm_le hc ((h'.1 ρ hρ).trans (hside θ h).1),
      norm_le_of_enorm_le hc (h'.2.trans (hside θ h).1)⟩
  have tri (x y : ℂ) : ‖x - w a‖ ≤ ‖x - y‖ + ‖y - w a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h1 : ‖F (circleMap 0 r a) - w a‖ ≤ c := by
    rw [norm_sub_rev]
    exact (hrad a (.inl rfl)).2
  have h2 : ‖F (circleMap 0 r (σ a)) - w a‖ ≤ c := by
    rw [norm_sub_rev, ← hw]
    exact (hrad (σ a) (.inr (.inr (.inl rfl)))).2
  have htopa (θ : ℝ) (hθ : θ ∈ Icc p q) : ‖F (circleMap 0 r θ) - w a‖ ≤ 2 * c :=
    (tri _ (F (circleMap 0 r a))).trans ((add_le_add (harc htop hθ ha) h1).trans_eq
      (two_mul c).symm)
  have htopσ (θ : ℝ) (hθ : θ ∈ Icc p' q') : ‖F (circleMap 0 r θ) - w a‖ ≤ 2 * c :=
    (tri _ (F (circleMap 0 r (σ a)))).trans ((add_le_add (harc htop' hθ hσa) h2).trans_eq
      (two_mul c).symm)
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ ρ hρ ↦ ?_⟩
  · exact (htopa θ ⟨ha.1.trans hθ.1, hθ.2.trans hb.2⟩).trans (by linarith)
  · exact (htopσ θ ⟨hσb.1.trans hθ.1, hθ.2.trans hσa.2⟩).trans (by linarith)
  refine (tri _ (F (circleMap 0 r θ))).trans
    ((add_le_add ((hrad θ hθ).1 ρ hρ) (?_ : _ ≤ 2 * c)).trans (by linarith))
  rcases hθ with rfl | rfl | rfl | rfl
  · exact htopa _ ha
  · exact htopa _ hb
  · exact htopσ _ hσa
  · exact htopσ _ hσb

/-- Choice of an end of the boxes: the radii at `a` and at `σ a` have short images. -/
private lemma IsFold.exists_end (h : IsFold σ L) (F : ℂ → ℂ) {P : ℝ → Prop} (hP : ∀ᵐ x, P x)
    {s p q p₀ q₀ p' q' c : ℝ} (hpq : p < q) (hsub : Ioo p q ⊆ Ioc p₀ q₀)
    (hsub' : ∀ x ∈ Ioo p q, σ x ∈ Ioc p' q') (hc : 0 < c)
    (h1 : ∫⁻ t in Ioc p₀ q₀, ∫⁻ r in Ioo s 1, speed F t r ≤ ENNReal.ofReal (c * (q - p)))
    (h2 : ∫⁻ t in Ioc p' q', ∫⁻ r in Ioo s 1, speed F t r ≤ ENNReal.ofReal (c * (q - p))) :
    ∃ x ∈ Ioo p q, P x ∧
      (∫⁻ r in Ioo s 1, speed F x r) + (∫⁻ r in Ioo s 1, speed F (σ x) r) ≤
        ENNReal.ofReal (2 * ((1 + max (L : ℝ) 1) * c)) := by
  set V : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r in Ioo s 1, speed F t r
  have hVm : Measurable V := (measurable_speed F).lintegral_prod_right'
  set K : ℝ := max (L : ℝ) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hcomp : ∫⁻ x in Ioo p q, V (σ x) ≤ ENNReal.ofReal (K * (c * (q - p))) := by
    calc ∫⁻ x in Ioo p q, V (σ x)
        ≤ ∫⁻ x, (Ioc p' q').indicator V (σ x) := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Ioo p q
          · rw [indicator_of_mem hx, indicator_of_mem (hsub' x hx)]
          · rw [indicator_of_notMem hx]
            exact zero_le
      _ ≤ L * ∫⁻ x, (Ioc p' q').indicator V x :=
          h.lintegral_comp_le _ (hVm.indicator measurableSet_Ioc)
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (c * (q - p)) := by
          rw [lintegral_indicator measurableSet_Ioc]
          refine mul_le_mul' ?_ h2
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = ENNReal.ofReal (K * (c * (q - p))) := (ENNReal.ofReal_mul (by linarith)).symm
  refine exists_mem_le_of_lintegral_le (f := fun x ↦ V x + V (σ x)) hpq (by positivity) ?_ hP
  have hpos : 0 ≤ c * (q - p) := mul_nonneg hc.le (sub_nonneg.2 hpq.le)
  rw [lintegral_add_left hVm, show (1 + K) * c * (q - p) = c * (q - p) + K * (c * (q - p)) by ring,
    ENNReal.ofReal_add hpos (mul_nonneg (by linarith) hpos)]
  exact add_le_add ((lintegral_mono_set hsub).trans h1) hcomp

/-- Choice of the radius of the tops of the boxes: the two arcs have short images. -/
private lemma exists_radius (F : ℂ → ℂ) {s s' p q p' q' c : ℝ} (hss : s < s') (hs1 : s' < 1)
    (hc : 0 < c)
    (h1 : ∫⁻ t in Ioc p q, ∫⁻ r in Ioo s 1, speed F t r ≤ ENNReal.ofReal (c * (s' - s)))
    (h2 : ∫⁻ t in Ioc p' q', ∫⁻ r in Ioo s 1, speed F t r ≤ ENNReal.ofReal (c * (s' - s))) :
    ∃ r ∈ Ioo s s', (∫⁻ t in Ioc p q, speed F t r) + (∫⁻ t in Ioc p' q', speed F t r) ≤
      ENNReal.ofReal (4 * c) := by
  have hm := measurable_speed F
  have hswap (p q : ℝ) : ∫⁻ r in Ioo s s', ∫⁻ t in Ioc p q, speed F t r =
      ∫⁻ t in Ioc p q, ∫⁻ r in Ioo s s', speed F t r :=
    lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
  have hle (p q : ℝ) (h : ∫⁻ t in Ioc p q, ∫⁻ r in Ioo s 1, speed F t r ≤
      ENNReal.ofReal (c * (s' - s))) :
      ∫⁻ r in Ioo s s', ∫⁻ t in Ioc p q, speed F t r ≤ ENNReal.ofReal (c * (s' - s)) := by
    rw [hswap]
    exact le_trans (lintegral_mono fun t ↦ lintegral_mono_set (Ioo_subset_Ioo_right hs1.le)) h
  have hmeas (p q : ℝ) : Measurable fun r ↦ ∫⁻ t in Ioc p q, speed F t r :=
    hm.lintegral_prod_left'
  obtain ⟨r, hr, -, hr'⟩ := exists_mem_le_of_lintegral_le (c := 2 * c) (P := fun _ ↦ True)
    (f := fun r ↦ (∫⁻ t in Ioc p q, speed F t r) + (∫⁻ t in Ioc p' q', speed F t r)) hss
    (by positivity) (by
      have hpos : 0 ≤ c * (s' - s) := mul_nonneg hc.le (sub_nonneg.2 hss.le)
      rw [lintegral_add_left (hmeas p q),
        show 2 * c * (s' - s) = c * (s' - s) + c * (s' - s) by ring, ENNReal.ofReal_add hpos hpos]
      exact add_le_add (hle p q h1) (hle p' q' h2)) (.of_forall fun _ ↦ trivial)
  exact ⟨r, hr, hr'.trans_eq (by ring_nf)⟩

/-- Existence of the two boxes with short sides. -/
private lemma IsFold.exists_goodBoxes (h : IsFold σ L) {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (θ₀ : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hρ1 : 4 * ρ ≤ 1) (hρL : 4 * max (L : ℝ) 1 * ρ ≤ 2 * π) (hρz : ‖z₀‖ < 1 - 2 * ρ)
    (hE : 2 * ∫⁻ z in annulus (1 - 2 * ρ), ‖deriv (polarMap z₀ a) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (κ ^ 2)) :
    ∃ x ∈ Ioo (θ₀ - 2 * ρ) (θ₀ - ρ), ∃ y ∈ Ioo (θ₀ + ρ) (θ₀ + 2 * ρ),
      ∃ r ∈ Ioo (1 - 2 * ρ) (1 - ρ), w (σ x) = w x ∧
        GoodBoxes σ (polarMap z₀ a) w x y r (256 * max (L : ℝ) 1 ^ 2 * κ) := by
  set F := polarMap z₀ a with hF
  set K : ℝ := max (L : ℝ) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  set s : ℝ := 1 - 2 * ρ with hs'
  set p' := σ (θ₀ + 2 * ρ)
  set q' := σ (θ₀ - 2 * ρ)
  have hs2 : 1 / 2 ≤ s := by linarith
  have hlen : q' - p' ≤ 4 * K * ρ := by
    refine (le_abs_self _).trans ((h.dist_le _ _).trans_eq ?_)
    rw [← hK, show θ₀ - 2 * ρ - (θ₀ + 2 * ρ) = -(4 * ρ) by ring, abs_neg,
      abs_of_pos (by positivity)]
    ring
  have hkey (p q : ℝ) (hpq : q - p ≤ 4 * K * ρ) :
      ∫⁻ t in Ioc p q, ∫⁻ r in Ioo s 1, speed F t r ≤ ENNReal.ofReal (4 * K * ρ * κ) := by
    have hsub : Ioc p q ⊆ Ioc p (p + 2 * π) := Ioc_subset_Ioc_right (by linarith)
    refine lintegral_speed_le F hs2 hsub hκ.le (by positivity) hE ?_
    rw [Real.volume_Ioc, Real.volume_Ioo, ← ENNReal.ofReal_mul' (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (q - p) * (1 - s) ≤ 4 * K * ρ * (2 * ρ) := by
      rw [hs', sub_sub_cancel]
      exact mul_le_mul_of_nonneg_right hpq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hK1 (by positivity : 0 ≤ K * ρ ^ 2)]
  have hW := hkey (θ₀ - 2 * ρ) (θ₀ + 2 * ρ) (by nlinarith)
  have hW' := hkey p' q' hlen
  have hrad := hs.ae_tendsto_radial
  have hP : ∀ᵐ x : ℝ, w (σ x) = w x ∧
      Tendsto (fun r : ℝ ↦ F (circleMap 0 r x)) (𝓝[<] 1) (𝓝 (w x)) ∧
      Tendsto (fun r : ℝ ↦ F (circleMap 0 r (σ x))) (𝓝[<] 1) (𝓝 (w (σ x))) := by
    have hrad' : ∀ᵐ x, Tendsto (fun r : ℝ ↦ F (circleMap 0 r x)) (𝓝[<] 1) (𝓝 (w x)) := by
      simpa only [circleMap_zero, cis, hF] using hrad
    filter_upwards [hs.invariant, hrad', h.ae_comp hrad'] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hend (p q : ℝ) (hpq : q - p = ρ) (hp : θ₀ - 2 * ρ ≤ p) (hq : q ≤ θ₀ + 2 * ρ) :
      ∃ x ∈ Ioo p q, (w (σ x) = w x ∧
        Tendsto (fun r : ℝ ↦ F (circleMap 0 r x)) (𝓝[<] 1) (𝓝 (w x)) ∧
        Tendsto (fun r : ℝ ↦ F (circleMap 0 r (σ x))) (𝓝[<] 1) (𝓝 (w (σ x)))) ∧
        (∫⁻ r in Ioo s 1, speed F x r) + (∫⁻ r in Ioo s 1, speed F (σ x) r) ≤
          ENNReal.ofReal (2 * ((1 + K) * (4 * K * κ))) := by
    have e : 4 * K * κ * (q - p) = 4 * K * ρ * κ := by rw [hpq]; ring
    refine h.exists_end F hP (by linarith)
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc hp hq)) (fun x hx ↦ ?_)
      (by positivity) (e ▸ hW) (e ▸ hW')
    exact ⟨h.strictAnti (lt_of_lt_of_le hx.2 hq), h.antitone (hp.trans hx.1.le)⟩
  obtain ⟨x, hx, hPx, hVx⟩ := hend (θ₀ - 2 * ρ) (θ₀ - ρ) (by ring) le_rfl (by linarith)
  obtain ⟨y, hy, hPy, hVy⟩ := hend (θ₀ + ρ) (θ₀ + 2 * ρ) (by ring) (by linarith) le_rfl
  have e : 4 * K * κ * (1 - ρ - s) = 4 * K * ρ * κ := by rw [hs']; ring
  obtain ⟨r, hr, htop⟩ := exists_radius F (s := s) (s' := 1 - ρ) (by linarith) (by linarith)
    (c := 4 * K * κ) (by positivity) (e ▸ hW) (e ▸ hW')
  refine ⟨x, hx, y, hy, r, hr, hPx.1, ?_⟩
  set c : ℝ := 64 * K ^ 2 * κ with hc
  have hc0 : 0 ≤ c := by positivity
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK1 two_ne_zero
  have hc1 : 4 * (4 * K * κ) ≤ c := by
    nlinarith [mul_le_mul_of_nonneg_right hKK hκ.le, mul_nonneg (sq_nonneg K) hκ.le]
  have hc2 : 2 * ((1 + K) * (4 * K * κ)) ≤ c := by
    nlinarith [mul_le_mul_of_nonneg_right hKK hκ.le, mul_nonneg (sq_nonneg K) hκ.le]
  rw [show 256 * K ^ 2 * κ = 4 * c by rw [hc]; ring]
  have hO : IsOpen (ball (0 : ℂ) 1 \ closedBall 0 ‖z₀‖) := isOpen_ball.sdiff isClosed_closedBall
  have hFd : DifferentiableOn ℂ F (ball (0 : ℂ) 1 \ closedBall 0 ‖z₀‖) :=
    hs.differentiableOn.mono fun z hz ↦ ⟨hz.1, fun h ↦ hz.2 (by
      rw [mem_singleton_iff] at h
      simp [h])⟩
  have htop1 := le_self_add.trans (htop.trans (ENNReal.ofReal_le_ofReal hc1))
  have htop2 := le_add_self.trans (htop.trans (ENNReal.ofReal_le_ofReal hc1))
  refine goodBoxes_of_lengths (s := s) (p := θ₀ - 2 * ρ) (q := θ₀ + 2 * ρ) (p' := p') (q' := q')
    hO hFd hr.1 (by linarith [hr.1]) (by linarith [hr.2]) hc0 (fun t ht θ ↦ ?_)
    ⟨hx.1.le, by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy.2.le⟩
    ⟨h.antitone (by linarith [hx.2]), h.antitone hx.1.le⟩
    ⟨h.antitone hy.2.le, h.antitone (by linarith [hy.1])⟩ hPx.1 htop1 htop2 ?_
  · have ht0 : 0 < t := by linarith [ht.1]
    simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, norm_circleMap_zero,
      abs_of_pos ht0, not_le]
    exact ⟨ht.2, hρz.trans ht.1⟩
  rintro θ (rfl | rfl | rfl | rfl)
  · exact ⟨le_self_add.trans (hVx.trans (ENNReal.ofReal_le_ofReal hc2)), hPx.2.1⟩
  · exact ⟨le_self_add.trans (hVy.trans (ENNReal.ofReal_le_ofReal hc2)), hPy.2.1⟩
  · exact ⟨le_add_self.trans (hVx.trans (ENNReal.ofReal_le_ofReal hc2)), hPx.2.2⟩
  · exact ⟨le_add_self.trans (hVy.trans (ENNReal.ofReal_le_ofReal hc2)), hPy.2.2⟩

/-- The maximum principle in the union of the two boxes. -/
private lemma IsFold.norm_sub_le_of_goodBoxes (h : IsFold σ L) {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) {x y r M : ℝ} (hr : ‖z₀‖ < r) (hr1 : r < 1) (hM : 0 < M)
    (hg : GoodBoxes σ (polarMap z₀ a) w x y r M) :
    ∀ z ∈ box r x y ∪ box r (σ y) (σ x), ‖polarMap z₀ a z - w x‖ ≤ 4 * M := by
  have hr0 : 0 < r := (norm_nonneg z₀).trans_lt hr
  set U := box r x y ∪ box r (σ y) (σ x) with hU
  set A : Set ℝ := ⋃ k : ℤ, (fun θ : ℝ ↦ θ + k * (2 * π)) ⁻¹' (Ioo x y ∪ Ioo (σ y) (σ x))
    with hA
  have hmemA (θ : ℝ) : θ ∈ A ↔ ∃ k : ℤ, θ + k * (2 * π) ∈ Ioo x y ∪ Ioo (σ y) (σ x) := by
    rw [hA, mem_iUnion]
    rfl
  have hUnorm : ∀ z ∈ U, r < ‖z‖ ∧ ‖z‖ < 1 := fun z hz ↦
    hz.elim (norm_of_mem_box hr0) (norm_of_mem_box hr0)
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun k ↦
    (measurable_add_const _) (measurableSet_Ioo.union measurableSet_Ioo)
  have hAp (θ : ℝ) : θ + 2 * π ∈ A ↔ θ ∈ A := by
    simp only [hmemA]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by convert hk using 1; push_cast; ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by convert hk using 1; push_cast; ring⟩
  have hswap (θ : ℝ) : σ θ ∈ Ioo x y ∪ Ioo (σ y) (σ x) ↔ θ ∈ Ioo x y ∪ Ioo (σ y) (σ x) := by
    have h1 : σ θ ∈ Ioo x y ↔ θ ∈ Ioo (σ y) (σ x) := by
      conv_lhs => rw [← h.involutive x, ← h.involutive y]
      simp only [mem_Ioo, h.strictAnti.lt_iff_gt, and_comm]
    have h2 : σ θ ∈ Ioo (σ y) (σ x) ↔ θ ∈ Ioo x y := by
      simp only [mem_Ioo, h.strictAnti.lt_iff_gt, and_comm]
    rw [mem_union, mem_union, h1, h2, or_comm]
  have hAσ (θ : ℝ) : σ θ ∈ A ↔ θ ∈ A := by
    have key (k : ℤ) : σ θ + k * (2 * π) ∈ Ioo x y ∪ Ioo (σ y) (σ x) ↔
        θ + (-k : ℤ) * (2 * π) ∈ Ioo x y ∪ Ioo (σ y) (σ x) := by
      rw [← hswap (θ + _), h.add_int_mul]
      push_cast
      ring_nf
    simp only [hmemA, key]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by rwa [neg_neg]⟩⟩
  have hAU (θ : ℝ) : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ * cis θ ∈ U ↔ θ ∈ A := by
    filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
    rw [show (ρ : ℂ) * cis θ = circleMap 0 ρ θ by rw [circleMap_zero, cis], hU, mem_union,
      circleMap_mem_box_iff hr0 hρ.1 hρ.2, circleMap_mem_box_iff hr0 hρ.1 hρ.2, hmemA]
    simp only [mem_union, exists_or]
  have hfr : ∀ z ∈ frontier U ∩ ball 0 1, ‖polarMap z₀ a z - w x‖ ≤ M := by
    rintro z ⟨hz, hz1⟩
    rw [mem_ball_zero_iff] at hz1
    rcases (frontier_union_subset _ _ hz) with ⟨hz', -⟩ | ⟨-, hz'⟩
    · rcases frontier_box hr0 hz' hz1 with ⟨θ, hθ, rfl⟩ | ⟨ρ, hρ, rfl | rfl⟩
      · exact hg.top θ hθ
      · exact hg.side _ (.inl rfl) ρ hρ
      · exact hg.side _ (.inr (.inl rfl)) ρ hρ
    · rcases frontier_box hr0 hz' hz1 with ⟨θ, hθ, rfl⟩ | ⟨ρ, hρ, rfl | rfl⟩
      · exact hg.top' θ hθ
      · exact hg.side _ (.inr (.inr (.inr rfl))) ρ hρ
      · exact hg.side _ (.inr (.inr (.inl rfl))) ρ hρ
  have hmax (β : ℂ) (hβ : ‖β‖ = 1) (z : ℂ) (hz : z ∈ U) :
      (β * (polarMap z₀ a z - w x)).re ≤ 2 * M := by
    have := h.re_le_of_frontier hs β ((isOpen_box _ _ _).union (isOpen_box _ _ _))
      (fun z hz ↦ mem_ball_zero_iff.2 (hUnorm z hz).2) hr (fun z hz ↦ (hUnorm z hz).1.le)
      hAm hAp (.of_forall hAσ) (.of_forall hAU) (t := (β * w x).re + 2 * M) (fun z hz ↦ by
        have h1 := (re_le_norm (β * (polarMap z₀ a z - w x)))
        rw [norm_mul, hβ, one_mul, mul_sub, sub_re] at h1
        linarith [hfr z hz]) z hz
    rw [mul_sub, sub_re]
    linarith
  intro z hz
  have h1 := hmax 1 (by simp) z hz
  have h2 := hmax (-1) (by simp) z hz
  have h3 := hmax I (by simp) z hz
  have h4 := hmax (-I) (by simp) z hz
  simp only [one_mul, neg_mul, neg_re, I_mul_re, neg_neg] at h1 h2 h3 h4
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h5 := abs_le.2 ⟨(neg_le.1 h2), h1⟩
  have h6 := abs_le.2 ⟨(neg_le.1 h3), h4⟩
  linarith

/-- The open set of angles `(α, β)` and radii in `(r, e)`, a neighbourhood of arcs of the circle. -/
private lemma exists_ball_subset_box {r α β θ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hθ : θ ∈ Ioo α β) :
    ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z (cis θ) < δ → z ∈ box r α β := by
  set O : Set ℂ := cexp '' {v | Real.log r < v.re ∧ v.re < 1 ∧ α < v.im ∧ v.im < β}
  have hO : IsOpen O := isOpen_image_exp_rect _ _ _ _
  have hmem : cis θ ∈ O := by
    refine ⟨θ * I, ?_, rfl⟩
    simpa using ⟨Real.log_neg hr hr1, hθ.1, hθ.2⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO _ hmem
  refine ⟨δ, hδ, fun z hz hd ↦ ?_⟩
  obtain ⟨v, ⟨h1, -, h3, h4⟩, rfl⟩ := hsub hd
  rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff] at hz
  exact ⟨v, ⟨h1, hz, h3, h4⟩, rfl⟩

/-- Near `cis θ₀` and `cis (σ θ₀)` the solution has small oscillation. -/
theorem IsFold.exists_oscillation_le (h : IsFold σ L) {z₀ : ℂ} {a : ℕ → ℂ} {w : ℝ → ℂ}
    (hs : IsFoldSolution σ z₀ a w) (θ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1,
      (dist z (cis θ₀) < δ ∨ dist z (cis (σ θ₀)) < δ) →
      (dist z' (cis θ₀) < δ ∨ dist z' (cis (σ θ₀)) < δ) →
        dist (polarMap z₀ a z) (polarMap z₀ a z') < ε := by
  set K : ℝ := max (L : ℝ) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  set κ : ℝ := ε / (4096 * K ^ 2) with hκdef
  have hκ : 0 < κ := by positivity
  have hz₀ := hs.norm_lt
  set r₀ : ℝ := (1 + ‖z₀‖) / 2 with hr₀def
  obtain ⟨d, hd, hE⟩ := exists_annulus_energy_le (polarMap z₀ a) (r₀ := r₀)
    (hs.setLIntegral_sq_deriv_ne_top (r := r₀) (measurableSet_annulus r₀)
      (fun z hz ↦ mem_ball_zero_iff.2 hz.2) (by linarith) fun z hz ↦ hz.1.le)
    (ε := ENNReal.ofReal (κ ^ 2 / 2))
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set ρ : ℝ := min (d / 4) (min ((1 - ‖z₀‖) / 8) (min (1 / 4) (π / (2 * K))))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by linarith)
    (lt_min (by positivity) (by positivity)))
  have hρd : ρ ≤ d / 4 := min_le_left _ _
  have hρz : ρ ≤ (1 - ‖z₀‖) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρK : ρ ≤ π / (2 * K) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE' : 2 * ∫⁻ z in annulus (1 - 2 * ρ), ‖deriv (polarMap z₀ a) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (κ ^ 2) := by
    refine (mul_le_mul_right (hE (1 - 2 * ρ) (by linarith) (by linarith)) 2).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have hρL : 4 * K * ρ ≤ 2 * π := by
    rw [le_div_iff₀ (by positivity)] at hρK
    linarith
  obtain ⟨x, hx, y, hy, r, hr, -, hg⟩ := h.exists_goodBoxes hs θ₀ hρ hκ (by linarith) hρL
    (by linarith) hE'
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := by linarith [hr.2]
  have hosc := h.norm_sub_le_of_goodBoxes hs (by linarith [hr.1]) hr1
    (M := 256 * K ^ 2 * κ) (by positivity) hg
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_ball_subset_box (α := x) (β := y) (θ := θ₀) hr0 hr1
    ⟨by linarith [hx.2], by linarith [hy.1]⟩
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_ball_subset_box (α := σ y) (β := σ x) (θ := σ θ₀) hr0 hr1
    ⟨h.strictAnti (by linarith [hy.1]), h.strictAnti (by linarith [hx.2])⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz z' hz' hd hd' ↦ ?_⟩
  have hU (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
      (hd : dist z (cis θ₀) < min δ₁ δ₂ ∨ dist z (cis (σ θ₀)) < min δ₁ δ₂) :
      z ∈ box r x y ∪ box r (σ y) (σ x) :=
    hd.imp (fun hd ↦ h1 z hz (hd.trans_le (min_le_left _ _)))
      (fun hd ↦ h2 z hz (hd.trans_le (min_le_right _ _)))
  have hsmall : 2 * (4 * (256 * K ^ 2 * κ)) < ε := by
    have e : 2 * (4 * (256 * K ^ 2 * κ)) = ε / 2 := by
      rw [hκdef]
      field_simp
      ring
    linarith
  refine lt_of_le_of_lt ?_ hsmall
  refine (dist_triangle_right _ _ (w x)).trans ?_
  rw [dist_eq_norm, dist_eq_norm, two_mul]
  exact add_le_add (hosc z (hU z hz hd)) (hosc z' (hU z' hz' hd'))

/-- For a bi-Lipschitz involution of the circle that reverses the orientation and each `z₀` in the
disc there is `g`, continuous on the closed disc, holomorphic in the open disc and with finite
Dirichlet integral, such that `1 / (z - z₀) + g z` is invariant under the involution on the
circle. -/
theorem IsFold.exists_continuous_solution (h : IsFold σ L) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      ∫⁻ z in ball (0 : ℂ) 1, ‖deriv g z‖ₑ ^ 2 ≠ ∞ ∧
      ∀ θ, (cis (σ θ) - z₀)⁻¹ + g (cis (σ θ)) = (cis θ - z₀)⁻¹ + g (cis θ) := by
  obtain ⟨w, a, hw, ha, hinv⟩ := h.exists_hasPolarCoeff hz₀
  have hs : IsFoldSolution σ z₀ a w := ⟨hz₀, hw, ha, hinv⟩
  set F := polarMap z₀ a with hF
  set G : ℂ → ℂ := fun z ↦ ∑' m : ℕ, a m * z ^ m with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hs.differentiableOn_tsum
  have hclos (θ : ℝ) : cis θ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  have hne (θ : ℝ) : (𝓝[ball (0 : ℂ) 1] (cis θ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hclos θ)
  have hlim (θ : ℝ) : ∃ l, Tendsto F (𝓝[ball (0 : ℂ) 1] (cis θ)) (𝓝 l) := by
    have := hne θ
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨δ, hδ, hosc⟩ := h.exists_oscillation_le hs θ hε
    refine ⟨F '' (ball (cis θ) δ ∩ ball 0 1), image_mem_map
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩ _ ⟨z', ⟨hz', hz1'⟩, rfl⟩
    exact hosc z hz1 z' hz1' (.inl hz) (.inl hz')
  choose l hl using hlim
  have hpole (θ : ℝ) : ContinuousAt (fun z : ℂ ↦ (z - z₀)⁻¹) (cis θ) := by
    refine (continuousAt_id.sub continuousAt_const).inv₀ fun h0 : cis θ - z₀ = 0 ↦ ?_
    exact hz₀.ne (sub_eq_zero.1 h0 ▸ norm_cis θ)
  have hGlim (θ : ℝ) : Tendsto G (𝓝[ball (0 : ℂ) 1] (cis θ)) (𝓝 (l θ - (cis θ - z₀)⁻¹)) := by
    refine ((hl θ).sub ((hpole θ).tendsto.mono_left nhdsWithin_le_nhds)).congr fun z ↦ ?_
    simp [hF, polarMap, hG]
  set g := extendFrom (ball (0 : ℂ) 1) G
  have hgG : EqOn g G (ball 0 1) := fun z hz ↦
    extendFrom_extends hGd.continuousOn z hz
  have hgθ (θ : ℝ) : g (cis θ) = l θ - (cis θ - z₀)⁻¹ := extendFrom_eq (hclos θ) (hGlim θ)
  refine ⟨g, ?_, hGd.congr hgG, ?_, fun θ ↦ ?_⟩
  · refine continuousOn_extendFrom (closure_ball (0 : ℂ) one_ne_zero).ge fun z hz ↦ ?_
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h1 | h1
    · have e : cis z.arg = z := by
        have := norm_mul_exp_arg_mul_I z
        rwa [h1, ofReal_one, one_mul] at this
      exact e ▸ ⟨_, hGlim z.arg⟩
    · exact ⟨G z, hGd.continuousOn z (mem_ball_zero_iff.2 h1)⟩
  · have e : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv g z‖ₑ ^ 2 =
        ∫⁻ z in ball (0 : ℂ) 1, ‖deriv G z‖ₑ ^ 2 :=
      setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by
        rw [(hgG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    rw [e]
    exact hs.lintegral_ne_top
  · rw [hgθ, hgθ, add_sub_cancel, add_sub_cancel]
    have := hne θ
    have := hne (σ θ)
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hosc⟩ := h.exists_oscillation_le hs θ hε
    have hnear (θ' : ℝ) : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (cis θ'),
        z ∈ ball (0 : ℂ) 1 ∧ dist z (cis θ') < δ :=
      Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ))
    refine le_of_tendsto (((hl (σ θ)).comp tendsto_fst).dist ((hl θ).comp tendsto_snd)) ?_
    filter_upwards [(hnear (σ θ)).prod_mk (hnear θ)] with p hp
    exact (hosc p.1 hp.1.1 p.2 hp.2.1 (.inr hp.1.2) (.inl hp.2.2)).le

end PolyaTchebotarev
