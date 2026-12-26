/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Gluing.BoundaryValues
public import PolyaTchebotarev.Gluing.Defs
public import PolyaTchebotarev.Gluing.Strip
public import PolyaTchebotarev.Welding.Partition
public import TauCeti.Analysis.Complex.Conformal.ArcConstancy
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Lemmas 3.1 and 3.2 are false for general quasisymmetric identifications

The identification `cis (α + x) ~ cis (α - c x²)` of two arcs is quasisymmetric
(`isQuasisymmetricOn_const_mul_sq`), but no conformal map glues the arcs near the common end point
(`exists_eqOn_const_of_glue_sq`): in the coordinate `w`, `z = cis (α + e^w / c)`, the two arcs are
the sides of a half strip with the identification `x + iπ ~ x / 2`, see `Gluing.Strip`.

See `blueprint/M29_Gluing.md`.
-/

open Complex Metric Set Filter
open scoped Real Topology

public noncomputable section

namespace PolyaTchebotarev

/-- The map `x ↦ c x²` is quasisymmetric on every interval `[0, ℓ]`. -/
lemma isQuasisymmetricOn_const_mul_sq {c : ℝ} (hc : 0 ≤ c) (ℓ : ℝ) :
    IsQuasisymmetricOn (fun x ↦ c * x ^ 2) (Icc 0 ℓ) := by
  refine ⟨fun t ↦ t * (t + 2), by fun_prop, fun a ha b _ hab ↦ ?_, by simp,
    fun x hx y hy z hz t ht h ↦ ?_⟩
  · have ha' : 0 ≤ a := ha
    change a * (a + 2) < b * (b + 2)
    nlinarith
  have e (u v : ℝ) : c * u ^ 2 - c * v ^ 2 = c * ((u - v) * (u + v)) := by ring
  have hxz : 0 ≤ x + z := add_nonneg hx.1 hz.1
  have hxy : 0 ≤ x + y := add_nonneg hx.1 hy.1
  have h1 : |x - z| ≤ x + z := abs_le.2 ⟨by linarith [hx.1], by linarith [hz.1]⟩
  have h2 : x + y ≤ (t + 2) * (x + z) := by
    have h3 := (abs_le.1 h).1
    have h4 := mul_le_mul_of_nonneg_left h1 ht
    nlinarith [hz.1, hx.1]
  simp only [e]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hxz, abs_of_nonneg hxy]
  calc c * (|x - y| * (x + y)) ≤ c * (t * |x - z| * ((t + 2) * (x + z))) := by gcongr
    _ = t * (t + 2) * (c * (|x - z| * (x + z))) := by ring

/-- The parameter of the half strip. -/
private def stripMap (α c : ℝ) (w : ℂ) : ℂ := cexp ((α + cexp w / c) * I)

/-- The lower side of the strip is the first arc. -/
private lemma stripMap_ofReal (α c x : ℝ) :
    stripMap α c x = cis (α + Real.exp x / c) := by
  simp [stripMap, cis]

/-- The modulus of the parametrization. -/
private lemma norm_stripMap (α : ℝ) (c : ℝ) (w : ℂ) :
    ‖stripMap α c w‖ = Real.exp (-(Real.exp w.re * Real.sin w.im / c)) := by
  rw [stripMap, Complex.norm_exp]
  congr 1
  rw [mul_I_re, add_im, ofReal_im, zero_add, div_ofReal_im, Complex.exp_im]

/-- The closed strip goes into the closed disc. -/
private lemma stripMap_mem_closedBall {α c : ℝ} (hc : 0 ≤ c) {w : ℂ} (hw : w.im ∈ Icc 0 π) :
    stripMap α c w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_stripMap, Real.exp_le_one_iff, neg_nonpos]
  have := Real.sin_nonneg_of_mem_Icc hw
  positivity

/-- The open strip goes into the open disc. -/
private lemma stripMap_mem_ball {α c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w.im ∈ Ioo 0 π) :
    stripMap α c w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_stripMap, Real.exp_lt_one_iff, neg_lt_zero]
  have := Real.sin_pos_of_mem_Ioo hw
  positivity

/-- The parametrization is injective where the arc is short. -/
private lemma injOn_stripMap {α c x₀ : ℝ} (hc : 0 < c) (hx₀ : Real.exp x₀ / c < 1) :
    InjOn (stripMap α c) (Iio x₀ ×ℂ Ioo 0 π) := by
  have hnorm : ∀ w : ℂ, w.re < x₀ → ‖cexp w / c‖ < 1 := fun w hw ↦ by
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact lt_trans (by gcongr) hx₀
  intro w hw w' hw' h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : cexp w / c - cexp w' / c = n * (2 * π) := by
    refine mul_right_cancel₀ I_ne_zero ?_
    linear_combination hn
  have h2 : ‖cexp w / c - cexp w' / c‖ < 2 := by
    refine (norm_sub_le _ _).trans_lt ?_
    linarith [hnorm w (mem_Iio.1 hw.1), hnorm w' (mem_Iio.1 hw'.1)]
  have hn0 : n = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [h1, norm_mul, norm_intCast, ← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h2
    nlinarith [Real.pi_gt_three]
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero, div_left_inj₀ (ofReal_ne_zero.2 hc.ne')] at h1
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hw.2.1, Real.pi_pos]) hw.2.2.le
    (by linarith [hw'.2.1, Real.pi_pos]) hw'.2.2.le h1

/-- The upper side of the strip is the other arc, with the identification `x + iπ ~ x / 2`. -/
private lemma stripMap_add_pi_mul_I {c : ℝ} (hc : c ≠ 0) (α x : ℝ) :
    stripMap α c (x + π * I) = cis (α - c * (Real.exp (x / 2) / c) ^ 2) := by
  have h1 : stripMap α c (x + π * I) = cis (α - Real.exp x / c) := by
    simp only [stripMap, cis, Complex.exp_add, Complex.exp_pi_mul_I]
    push_cast
    ring_nf
  have h2 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [h1, h2]
  congr 2
  field_simp

/-- Points of the circle near `cis α`, on one side, are the values of `cis (α + y)` for `y` in an
open interval. -/
private lemma exists_isOpen_arc (α : ℝ) {y₀ y₁ : ℝ} (h0 : 0 < y₀) (h01 : y₀ < y₁) (h1 : y₁ < π) :
    ∃ W : Set ℂ, IsOpen W ∧ (∀ y ∈ Ioo y₀ y₁, cis (α + y) ∈ W) ∧
      ∀ z ∈ W ∩ sphere 0 1, ∃ y ∈ Ioo y₀ y₁, z = cis (α + y) := by
  have harg : ContinuousOn Complex.arg slitPlane := fun z hz ↦
    (continuousAt_arg hz).continuousWithinAt
  have hrot : Continuous fun z : ℂ ↦ z * cis (-α) := by fun_prop
  refine ⟨(fun z : ℂ ↦ z * cis (-α)) ⁻¹' (slitPlane ∩ Complex.arg ⁻¹' Ioo y₀ y₁),
    (harg.isOpen_inter_preimage isOpen_slitPlane isOpen_Ioo).preimage hrot, fun y hy ↦ ?_,
    fun z hz ↦ ?_⟩
  · have hy' : y ∈ Ioo (-π) π := ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans h1⟩
    have e : cis (α + y) * cis (-α) = cis y := by rw [← cis_add]; congr 1; ring
    have ha : (cis y).arg = y := by
      rw [cis, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨hy'.1, by linarith [hy'.2]⟩
    refine mem_preimage.2 (e ▸ ⟨?_, by rw [mem_preimage, ha]; exact hy⟩)
    rw [mem_slitPlane_iff_arg, ha]
    exact ⟨hy'.2.ne, cis_ne_zero y⟩
  · refine ⟨(z * cis (-α)).arg, hz.1.2, ?_⟩
    have hn : ‖z * cis (-α)‖ = 1 := by
      rw [norm_mul, norm_cis, mul_one, mem_sphere_zero_iff_norm.1 hz.2]
    rw [cis_add, cis_arg hn, mul_comm z, ← mul_assoc, ← cis_add, add_neg_cancel]
    simp [cis]

/-- A function that is constant on the image of a segment of the lower side of the strip is constant
on an open arc of the circle. -/
private lemma exists_arc_of_eq_stripMap {g : ℂ → ℂ} {V : Set ℂ} {a : ℂ} {α c x₀ : ℝ} (hc : 0 < c)
    (hV : IsOpen V) (hx₀ : x₀ < 0) (hsmall : Real.exp (x₀ / 2) / c < π)
    (hmem : ∀ x ≤ x₀ / 2, stripMap α c x ∈ V)
    (hg : ∀ x ∈ Icc x₀ (x₀ / 2), g (stripMap α c (x : ℝ)) = a) :
    ∃ W, IsOpen W ∧ W ⊆ V ∧ (W ∩ sphere 0 1).Nonempty ∧ EqOn g (fun _ ↦ a) (W ∩ sphere 0 1) := by
  have hle : Real.exp x₀ / c < Real.exp (x₀ / 2) / c := by
    gcongr
    linarith
  obtain ⟨W, hWo, hW1, hW2⟩ := exists_isOpen_arc α (by positivity) hle hsmall
  have hval : ∀ y ∈ Ioo (Real.exp x₀ / c) (Real.exp (x₀ / 2) / c),
      ∃ x ∈ Icc x₀ (x₀ / 2), cis (α + y) = stripMap α c (x : ℝ) := fun y hy ↦ by
    have hy0 : 0 < c * y := mul_pos hc ((by positivity : 0 < Real.exp x₀ / c).trans hy.1)
    refine ⟨Real.log (c * y), ⟨?_, ?_⟩, ?_⟩
    · rw [Real.le_log_iff_exp_le hy0, mul_comm]
      exact ((div_lt_iff₀ hc).1 hy.1).le
    · rw [Real.log_le_iff_le_exp hy0, mul_comm]
      exact ((lt_div_iff₀ hc).1 hy.2).le
    · rw [stripMap_ofReal, Real.exp_log hy0, mul_div_cancel_left₀ y hc.ne']
  refine ⟨W ∩ V, hWo.inter hV, inter_subset_right, ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, hy⟩ := nonempty_Ioo.2 hle
    obtain ⟨x, hx, h⟩ := hval y hy
    exact ⟨_, ⟨hW1 _ hy, h ▸ hmem x hx.2⟩, mem_sphere_zero_iff_norm.2 (norm_cis _)⟩
  · obtain ⟨y, hy, rfl⟩ := hW2 z ⟨hz.1.1, hz.2⟩
    obtain ⟨x, hx, h⟩ := hval y hy
    rw [h]
    exact hg x hx

/-- If a holomorphic injective function on the part of the disc near `cis α`, continuous up to the
circle, takes the same value at `cis (α + x)` and `cis (α - c x²)`, then it is constant on an arc
of the circle. -/
theorem exists_eqOn_const_of_glue_sq {g : ℂ → ℂ} {V : Set ℂ} {α c x₁ : ℝ} (hc : 0 < c)
    (hx₁ : 0 < x₁) (hV : IsOpen V) (hαV : cis α ∈ V) (hcont : ContinuousOn g (V ∩ closedBall 0 1))
    (hd : DifferentiableOn ℂ g (V ∩ ball 0 1)) (hinj : InjOn g (V ∩ ball 0 1))
    (hglue : ∀ x ∈ Icc 0 x₁, g (cis (α + x)) = g (cis (α - c * x ^ 2))) :
    ∃ W, IsOpen W ∧ W ⊆ V ∧ (W ∩ sphere 0 1).Nonempty ∧
      EqOn g (fun _ ↦ g (cis α)) (W ∩ sphere 0 1) := by
  -- a small half disc
  obtain ⟨r, hr0, hrV⟩ : ∃ r > 0, ∀ ζ : ℂ, ‖ζ‖ < r → cexp ((α + ζ) * I) ∈ V := by
    have h1 : ContinuousAt (fun ζ : ℂ ↦ cexp ((α + ζ) * I)) 0 := by fun_prop
    have h2 : cexp ((α + 0) * I) ∈ V := by simpa [cis] using hαV
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (h1.preimage_mem_nhds (hV.mem_nhds h2))
    exact ⟨r, hr, fun ζ hζ ↦ h (by simpa using hζ)⟩
  set ρ := min r (min x₁ 1)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρx : ρ ≤ x₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set b := min 0 (Real.log (c * ρ))
  have hb0 : b ≤ 0 := min_le_left _ _
  have hexp : ∀ x : ℝ, x < b → Real.exp x / c < ρ := fun x hx ↦ by
    rw [div_lt_iff₀ hc, mul_comm]
    exact (Real.lt_log_iff_exp_lt (mul_pos hc (lt_min hr0 (lt_min hx₁ one_pos)))).1
      (hx.trans_le (min_le_right _ _))
  have hmemV : ∀ w : ℂ, w.re < b → stripMap α c w ∈ V := fun w hw ↦ by
    refine hrV _ (lt_of_eq_of_lt ?_ ((hexp _ hw).trans_le hρr))
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hcE : Continuous (stripMap α c) := by unfold stripMap; fun_prop
  set x₀ := 2 * b - 1 with _hx₀
  have hx₀b : x₀ < b := by linarith
  have hx₀0 : x₀ < 0 := by linarith
  set k : ℂ → ℂ := g ∘ stripMap α c
  have hkc : ContinuousOn k {w | w.re < b ∧ 0 ≤ w.im ∧ w.im ≤ π} :=
    hcont.comp hcE.continuousOn fun w hw ↦ ⟨hmemV w hw.1, stripMap_mem_closedBall hc.le hw.2⟩
  have hkm : MapsTo (stripMap α c) (Iio x₀ ×ℂ Ioo 0 π) (V ∩ ball 0 1) := fun w hw ↦
    ⟨hmemV w ((mem_Iio.1 hw.1).trans hx₀b), stripMap_mem_ball hc hw.2⟩
  have hkd : DifferentiableOn ℂ k (Iio x₀ ×ℂ Ioo 0 π) := by
    refine hd.comp (Differentiable.differentiableOn ?_) hkm
    unfold stripMap; fun_prop
  have hki : InjOn k (Iio x₀ ×ℂ Ioo 0 π) :=
    hinj.comp (injOn_stripMap hc ((hexp _ hx₀b).trans_le hρ1)) hkm
  have hkid : ∀ x : ℝ, x < x₀ → k (x + π * I) = k (x / 2 : ℝ) := by
    intro x hx
    have h3 : Real.exp (x / 2) / c ∈ Icc 0 x₁ :=
      ⟨by positivity, (hexp _ (by linarith)).le.trans hρx⟩
    simp only [k, Function.comp_apply]
    rw [stripMap_add_pi_mul_I hc.ne', stripMap_ofReal]
    exact (hglue _ h3).symm
  have hklim : Tendsto (fun x : ℝ ↦ k x) atBot (𝓝 (g (cis α))) := by
    have h1 : Tendsto (fun x : ℝ ↦ stripMap α c x) atBot (𝓝[V ∩ closedBall 0 1] (cis α)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simp only [stripMap_ofReal]
        have h2 : Tendsto (fun x : ℝ ↦ α + Real.exp x / c) atBot (𝓝 (α + 0 / c)) :=
          (Real.tendsto_exp_atBot.div_const c).const_add α
        rw [zero_div, add_zero] at h2
        exact (continuous_cis.tendsto α).comp h2
      · filter_upwards [eventually_lt_atBot b] with x hx
        exact ⟨hmemV _ (by simpa using hx),
          stripMap_mem_closedBall hc.le (by simpa using Real.pi_pos.le)⟩
    exact (hcont (cis α) ⟨hαV, by simp [norm_cis]⟩).tendsto.comp h1
  have key := eq_of_strip_identification (b := b) hx₀0 (by linarith) hkc hkd hki hkid hklim
  refine exists_arc_of_eq_stripMap hc hV hx₀0 ?_ (fun x hx ↦ hmemV _ ?_) key
  · exact ((hexp _ (by linarith)).trans_le hρ1).trans (by linarith [Real.pi_gt_three])
  · rw [ofReal_re]
    linarith

/-- **Lemma 3.1 is false as printed.** There is a quasisymmetric identification of two adjacent arcs
of the circle, `cis (α + x) ~ cis (α - s x)`, that fixes their common end point, such that no
function that is continuous on the closed disc and holomorphic and injective in the open disc takes
the same value at the points that are identified.

The example is `s x = x² / π` on `[0, 1]`. It is the restriction of the quasisymmetric homeomorphism
`cis (α + x) ↦ cis (α - x |x| / π)` of the circle (checked by hand, not formalized), so it satisfies
the hypothesis of the lemma as printed. Asking for continuity up to the circle is no restriction for
the map of the paper: `γ` is an arc, so the boundary of the image is locally connected and the map
extends continuously (Carathéodory). The statement is therefore stronger than the negation of the
printed lemma: it has no condition on `f 0`, on `γ` or on the range of `f`. -/
theorem not_exists_gluing_of_isQuasisymmetricOn :
    ∃ (ℓ m : ℝ) (s : ℝ → ℝ), IsArcIdentification ℓ m s ∧ ℓ + m < 2 * π ∧
      IsQuasisymmetricOn s (Icc 0 ℓ) ∧
      ∀ α : ℝ, ¬ ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧
        DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧
        ∀ x ∈ Icc 0 ℓ, f (cis (α + x)) = f (cis (α - s x)) := by
  have hπ := Real.pi_gt_three
  have hs : IsArcIdentification 1 (π⁻¹ * 1 ^ 2) (fun x ↦ π⁻¹ * x ^ 2) := by
    refine ⟨one_pos, ?_, by fun_prop, fun a ha b _ hab ↦ ?_, by simp, rfl⟩
    · have : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · have := ha.1
      change π⁻¹ * a ^ 2 < π⁻¹ * b ^ 2
      gcongr
  refine ⟨1, _, _, hs, ?_, isQuasisymmetricOn_const_mul_sq (by positivity) 1, ?_⟩
  · have : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  rintro α ⟨f, hfc, hfd, hfi, hglue⟩
  obtain ⟨W, hWo, -, hWn, hW⟩ := exists_eqOn_const_of_glue_sq (V := univ) (inv_pos.2 Real.pi_pos)
    one_pos isOpen_univ (mem_univ (cis α)) (by simpa using hfc) (by simpa using hfd)
    (by simpa using hfi) hglue
  exact TauCeti.not_eqOn_const_inter_sphere_of_injOn one_pos hWo (hfc.mono inter_subset_right) hfd
    hfi hWn _ hW

/-- An open set where a function on the closed disc avoids a value that it does not take at `p`. -/
private lemma exists_isOpen_ne {fb : ℂ → OnePoint ℂ} (hfb : ContinuousOn fb (closedBall 0 1))
    {p : ℂ} (hp : ‖p‖ = 1) {v : OnePoint ℂ} (hv : fb p ≠ v) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ ∀ z ∈ V ∩ closedBall 0 1, fb z ≠ v := by
  have h1 : fb ⁻¹' {v}ᶜ ∈ 𝓝[closedBall 0 1] p :=
    (hfb p (by simp [hp])).preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds hv)
  obtain ⟨V, hV, hpV, hsub⟩ := mem_nhdsWithin.1 h1
  exact ⟨V, hV, hpV, fun z hz ↦ hsub hz⟩

/-- No conformal map `f` of the disc into the plane with `f 0 = 0`, continuous up to the circle in
the Riemann sphere, is compatible with the identification `cis (α + x) ~ cis (α - c x²)`. -/
theorem not_exists_welding_sq {α c x₁ : ℝ} (hc : 0 < c) (hx₁ : 0 < x₁) {f : ℂ → ℂ}
    {fb : ℂ → OnePoint ℂ} (hd : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (hf0 : f 0 = 0) (hcont : ContinuousOn fb (closedBall 0 1))
    (hfb : ∀ z ∈ ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ))
    (hglue : ∀ x ∈ Icc 0 x₁, fb (cis (α + x)) = fb (cis (α - c * x ^ 2))) : False := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsubB : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  by_cases hp : fb (cis α) = OnePoint.infty
  · -- the common point is sent to infinity: use `1 / f`
    obtain ⟨V, hVo, hpV, hV⟩ := exists_isOpen_ne hcont (norm_cis α)
      (v := ((0 : ℂ) : OnePoint ℂ)) (by rw [hp]; exact OnePoint.infty_ne_coe _)
    have hV0 : (0 : ℂ) ∉ V := fun h ↦ hV 0 ⟨h, hsubB h0b⟩ (by rw [hfb 0 h0b, hf0])
    have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := fun z hz hz0 h ↦
      hz0 (hinj hz h0b (h.trans hf0.symm))
    have hgc : ContinuousOn (invPart ∘ fb) (V ∩ closedBall 0 1) := fun z hz ↦
      (continuousAt_invPart (hV z hz)).comp_continuousWithinAt
        ((hcont z hz.2).mono inter_subset_right)
    have hgf : ∀ z ∈ ball (0 : ℂ) 1, (invPart ∘ fb) z = (f z)⁻¹ := fun z hz ↦ by
      rw [Function.comp_apply, hfb z hz]; rfl
    have hVne : ∀ z ∈ V ∩ ball (0 : ℂ) 1, f z ≠ 0 := fun z hz ↦
      hne z hz.2 (ne_of_mem_of_not_mem hz.1 hV0)
    obtain ⟨W, hWo, hWV, hWn, hW⟩ := exists_eqOn_const_of_glue_sq (α := α) hc hx₁ hVo hpV hgc
      (((hd.mono inter_subset_right).inv hVne).congr fun z hz ↦ hgf z hz.2)
      (fun z hz w hw h ↦ hinj hz.2 hw.2 (inv_injective (by rw [← hgf z hz.2, ← hgf w hw.2, h])))
      fun x hx ↦ congrArg invPart (hglue x hx)
    set Q : ℂ → ℂ := fun z ↦ if z = 0 then (deriv f 0)⁻¹ else z * invPart (fb z) with hQ
    have hf' : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hd isOpen_ball hinj h0b
    have hQd : EqOn Q (fun z ↦ (dslope f 0 z)⁻¹) (ball 0 1) := fun z hz ↦ by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [hQ]
      · have h1 : invPart (fb z) = (f z)⁻¹ := hgf z hz
        simp only [hQ, hz0, ite_false, h1]
        rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero, inv_div, div_eq_mul_inv]
    have hds : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds h0b)).2 hd
    have hdsne : ∀ z ∈ ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
      rcases eq_or_ne z 0 with rfl | hz0
      · rwa [dslope_same]
      · rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
        exact div_ne_zero (hne z hz hz0) hz0
    have hQc : ContinuousOn Q (W ∩ closedBall 0 1) := by
      refine (continuousOn_id.mul (hgc.mono (inter_subset_inter_left _ hWV))).congr fun z hz ↦ ?_
      have hz0 : z ≠ 0 := ne_of_mem_of_not_mem (hWV hz.1) hV0
      simp [hQ, hz0]
    have hQW : EqOn Q (fun _ ↦ 0) (W ∩ sphere 0 1) := fun z hz ↦ by
      have hz0 : z ≠ 0 := ne_of_mem_of_not_mem (hWV hz.1) hV0
      have h1 : invPart (fb z) = 0 := (hW hz).trans (by simp [hp, invPart])
      simp [hQ, hz0, h1]
    have hQ0 := TauCeti.eqOn_const_ball_of_eqOn_const_inter_sphere one_pos hWo hQc
      ((hds.inv hdsne).congr hQd) hQW hWn h0b
    simp only [hQ, ite_true] at hQ0
    exact inv_ne_zero hf' hQ0
  · -- the common point is sent to a finite point
    obtain ⟨V, hVo, hpV, hV⟩ := exists_isOpen_ne hcont (norm_cis α) hp
    have hgc : ContinuousOn (finPart ∘ fb) (V ∩ closedBall 0 1) := fun z hz ↦
      (continuousAt_finPart (hV z hz)).comp_continuousWithinAt
        ((hcont z hz.2).mono inter_subset_right)
    have hgf : EqOn (finPart ∘ fb) f (ball 0 1) := fun z hz ↦ by
      rw [Function.comp_apply, hfb z hz]; rfl
    have hgd := hd.congr hgf
    have hgi := hinj.congr hgf.symm
    obtain ⟨W, hWo, hWV, hWn, hW⟩ := exists_eqOn_const_of_glue_sq (α := α) hc hx₁ hVo hpV hgc
      (hgd.mono inter_subset_right) (hgi.mono inter_subset_right)
      fun x hx ↦ congrArg finPart (hglue x hx)
    exact TauCeti.not_eqOn_const_inter_sphere_of_injOn one_pos hWo
      (hgc.mono (inter_subset_inter_left _ hWV)) hgd hgi hWn _ hW

/-- **Lemma 3.2 is false as printed.** There is a quasisymmetric identification of two arcs that
cover the circle, `cis (α + x) ~ cis (α - s x)`, that fixes their two common end points, such that
no conformal map `f` of the disc into the plane with `f 0 = 0`, continuous up to the circle with
values in the Riemann sphere, takes the same value at the points that are identified.

The example is `s x = x² / π` on `[0, π]`. It is the restriction of the quasisymmetric homeomorphism
`cis (α + x) ↦ cis (α - x |x| / π)` of the circle (checked by hand, not formalized), so it satisfies
the hypothesis of the lemma as printed. Asking for continuity up to the circle is no restriction for
the map of the paper: `γ` is an arc, so the boundary of the image is locally connected and the map
extends continuously (Carathéodory). The statement is therefore stronger than the negation of the
printed lemma: the only condition on `f` besides these is `f 0 = 0`, with none on `γ` or on the
range of `f`. -/
theorem not_exists_welding_of_isQuasisymmetricOn :
    ∃ (ℓ m : ℝ) (s : ℝ → ℝ), IsArcIdentification ℓ m s ∧ ℓ + m = 2 * π ∧
      IsQuasisymmetricOn s (Icc 0 ℓ) ∧
      ∀ α : ℝ, ¬ ∃ (f : ℂ → ℂ) (fb : ℂ → OnePoint ℂ), DifferentiableOn ℂ f (ball 0 1) ∧
        InjOn f (ball 0 1) ∧ f 0 = 0 ∧ ContinuousOn fb (closedBall 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ)) ∧
        ∀ x ∈ Icc 0 ℓ, fb (cis (α + x)) = fb (cis (α - s x)) := by
  have hπ := Real.pi_pos
  refine ⟨π, π, fun x ↦ π⁻¹ * x ^ 2, ⟨hπ, by linarith, by fun_prop, fun a ha b _ hab ↦ ?_,
    by simp, by field_simp⟩, by ring, isQuasisymmetricOn_const_mul_sq (by positivity) π, ?_⟩
  · have := ha.1
    change π⁻¹ * a ^ 2 < π⁻¹ * b ^ 2
    gcongr
  rintro α ⟨f, fb, hd, hinj, hf0, hcont, hfb, hglue⟩
  exact not_exists_welding_sq (inv_pos.2 hπ) hπ hd hinj hf0 hcont hfb hglue

end PolyaTchebotarev
