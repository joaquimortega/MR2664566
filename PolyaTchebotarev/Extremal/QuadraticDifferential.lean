/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Univalence
public import PolyaTchebotarev.Capacity.Exterior
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The quadratic differential of a welding

For an exterior welding `F`, the function `q` with `q (F z) (z F' z)² = 1` extends
holomorphically to the whole plane without the images of the leaves
(`IsExteriorWelding.exists_quadraticDifferential`). This is the quadratic differential of the
welding in the paper of Ortega-Cerdà and Pridhnani.

See `blueprint/M16_QuadraticDifferential.md`.

## Construction

* `q` is defined as `extendFrom (omitted F)ᶜ` of `w ↦ 1 / (z F' z)²`, `w = F z`; the local
  holomorphic continuations (`HasNiceNear`) show that it is holomorphic.
* Across an arc of the circle the continuation of `F` given by the gluing is used.
* At a node the local coordinate `S (F z) = log (z / ζ)²` uses all the preimages `ζ` of the value
  on the circle. The radius in which it is well defined is given by `exists_log_radius`. The
  order of the zero of `S` is at least two unless the node is a leaf.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- A local inverse of a holomorphic function at a point where the derivative is not zero. -/
lemma exists_local_inverse {H : ℂ → ℂ} {z₀ : ℂ} (hH : AnalyticAt ℂ H z₀)
    (h' : deriv H z₀ ≠ 0) :
    ∃ ψ : ℂ → ℂ, ψ (H z₀) = z₀ ∧ ContinuousAt ψ (H z₀) ∧
      ∀ᶠ w in 𝓝 (H z₀), H (ψ w) = w ∧ DifferentiableAt ℂ ψ w := by
  have han := hH.analyticAt_localInverse h'
  have hright := hH.hasStrictDerivAt.eventually_right_inverse h'
  refine ⟨_, HasStrictFDerivAt.localInverse_apply_image .., han.continuousAt, ?_⟩
  filter_upwards [hright, han.eventually_analyticAt] with w hw hwan
    using ⟨hw, hwan.differentiableAt⟩

private lemma sphere_subset_punctured : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ {0} :=
  fun _ hz ↦ ⟨sphere_subset_closedBall hz, ne_zero_of_mem_unit_sphere ⟨_, hz⟩⟩

private lemma mem_punctured_or_sphere {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1 \ {0}) :
    z ∈ ball (0 : ℂ) 1 \ {0} ∨ z ∈ sphere (0 : ℂ) 1 := by
  rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h | h
  · exact Or.inl ⟨mem_ball_zero_iff.2 h, hz.2⟩
  · exact Or.inr (mem_sphere_zero_iff_norm.2 h)

/-- **Compactness.** The preimages in the closed disc of the values near a point `w₀` of the
omitted set are near the preimages of `w₀` on the circle. -/
lemma IsExteriorMap.eventually_preimage_near {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {w₀ : ℂ} (hw₀ : w₀ ∈ omitted F)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 w₀, ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, F z = w →
      ∃ ζ ∈ sphere (0 : ℂ) 1, F ζ = w₀ ∧ ‖z - ζ‖ < r := by
  obtain ⟨U, hU, hOU, hUr⟩ := h.exists_forall_lt_norm (r := 1 / 2) (by norm_num)
  set Z := {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w₀}
  set K := (closedBall (0 : ℂ) 1 \ ball 0 (1 / 2)) \ ⋃ ζ ∈ Z, ball ζ r
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).diff isOpen_ball).diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hKsub : K ⊆ closedBall 0 1 \ {0} := by
    refine fun z hz ↦ ⟨hz.1.1, ?_⟩
    rintro rfl
    exact hz.1.2 (mem_ball_self (by norm_num))
  have hw₀K : w₀ ∉ F '' K := by
    rintro ⟨z, hz, hzw⟩
    rcases mem_punctured_or_sphere (hKsub hz) with hz' | hz'
    · exact hw₀ ⟨z, hz', hzw⟩
    · exact hz.2 (mem_biUnion (show z ∈ Z from ⟨hz', hzw⟩) (mem_ball_self hr))
  have hcl : IsClosed (F '' K) := (hKc.image_of_continuousOn (hcont.mono hKsub)).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds hw₀K, hU.mem_nhds (hOU hw₀)] with w hwK hwU z hz hzw
  have hz2 : z ∉ ball (0 : ℂ) (1 / 2) := by
    intro hz2
    rw [mem_ball_zero_iff] at hz2
    have := hUr z ⟨mem_ball_zero_iff.2 (by linarith), hz.2⟩ (hzw ▸ hwU)
    linarith
  have : z ∈ ⋃ ζ ∈ Z, ball ζ r := by
    by_contra hne
    exact hwK ⟨z, ⟨⟨hz.1, hz2⟩, hne⟩, hzw⟩
  obtain ⟨ζ, hζ, hzζ⟩ := mem_iUnion₂.1 this
  exact ⟨ζ, hζ.1, hζ.2, by rwa [mem_ball, dist_eq_norm] at hzζ⟩

namespace NestedPartition

variable {n : ℕ} (P : NestedPartition n)

/-- The interval that ends at the node `j`. -/
private lemma exists_cis_succ_eq_node (j : Fin (2 * n)) :
    ∃ k : Fin (2 * n), cis (P.cut k.succ) = P.node j := by
  have hn := P.pos
  by_cases hj : j.val = 0
  · refine ⟨⟨2 * n - 1, by lia⟩, ?_⟩
    have h1 : (⟨2 * n - 1, by lia⟩ : Fin (2 * n)).succ = Fin.last (2 * n) := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      lia
    have h2 : j.castSucc = 0 := by
      ext
      simpa using hj
    rw [h1, P.cut_last, cis_add_two_pi, node, h2]
  · refine ⟨⟨j.val - 1, by lia⟩, ?_⟩
    have h1 : (⟨j.val - 1, by lia⟩ : Fin (2 * n)).succ = j.castSucc := by
      ext
      simp only [Fin.val_succ, Fin.val_castSucc]
      lia
    rw [h1, node]

/-- A positive number smaller than the lengths of all the intervals. -/
private lemma exists_lt_length :
    ∃ ρ > 0, ∀ k : Fin (2 * n), ρ ≤ P.cut k.succ - P.cut k.castSucc := by
  have hn := P.pos
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by lia⟩⟩
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k : Fin (2 * n) ↦ P.cut k.succ - P.cut k.castSucc
  exact ⟨_, sub_pos.2 (P.strictMono_cut Fin.castSucc_lt_succ), hk₀⟩

end NestedPartition

/-- The two arcs at a node: the point at angle `t` from a node is identified with the point at angle
`-t` from another node with the same value. -/
private lemma IsGluedMap.exists_ends {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}
    (h : IsGluedMap P F c) :
    ∃ ρ > 0, ∀ j : Fin (2 * n), ∀ t : ℝ, t ≠ 0 → |t| < ρ →
      ∃ k, ∃ θ ∈ P.arc k, ∃ ζ' : ℂ, cis θ = P.node j * cis t ∧
        cis (P.refl k θ) = ζ' * cis (-t) ∧ F ζ' = F (P.node j) ∧ ζ' ∈ sphere (0 : ℂ) 1 ∧
        P.node j * ζ' = cis (P.cut k.castSucc + P.cut (P.pair k).succ) := by
  obtain ⟨ρ, hρ, hlen⟩ := P.exists_lt_length
  refine ⟨ρ, hρ, fun j t ht0 ht ↦ ?_⟩
  rw [abs_lt] at ht
  rcases lt_or_gt_of_ne ht0 with htn | htp
  · obtain ⟨k, hk⟩ := P.exists_cis_succ_eq_node j
    have hl := hlen k
    have hle : P.cut k.castSucc ≤ P.cut k.succ := (P.strictMono_cut Fin.castSucc_lt_succ).le
    have hend : P.refl k (P.cut k.succ) = P.cut (P.pair k).castSucc := by
      have := P.length_eq k
      simp only [NestedPartition.refl]
      linarith
    refine ⟨k, P.cut k.succ + t, ⟨by linarith, by linarith⟩, cis (P.cut (P.pair k).castSucc),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [cis_add, hk]
    · rw [← cis_add, ← hend]
      congr 1
      simp only [NestedPartition.refl]
      ring
    · rw [← hend, h.glue_closed k (right_mem_Icc.2 hle), hk]
    · rw [mem_sphere_zero_iff_norm, norm_cis]
    · rw [← hk, ← cis_add, ← hend]
      congr 1
      simp only [NestedPartition.refl]
      ring
  · have hl := hlen j
    have hle : P.cut j.castSucc ≤ P.cut j.succ := (P.strictMono_cut Fin.castSucc_lt_succ).le
    have hend : P.refl j (P.cut j.castSucc) = P.cut (P.pair j).succ := by
      simp only [NestedPartition.refl]
      ring
    refine ⟨j, P.cut j.castSucc + t, ⟨by linarith, by linarith⟩, cis (P.cut (P.pair j).succ),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [cis_add, NestedPartition.node]
    · rw [← cis_add]
      congr 1
      simp only [NestedPartition.refl]
      ring
    · rw [← hend, h.glue_closed j (left_mem_Icc.2 hle), NestedPartition.node]
    · rw [mem_sphere_zero_iff_norm, norm_cis]
    · rw [NestedPartition.node, ← cis_add]

private lemma log_cis {t : ℝ} (ht : |t| < π) : log (cis t) = t * I := by
  rw [abs_lt] at ht
  rw [cis, log_exp] <;> simp <;> linarith

/-- On the circle, the points near `1` have a small argument. -/
private lemma exists_cis_eq_of_norm_sub_lt {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, ∀ u : ℂ, ‖u‖ = 1 → ‖u - 1‖ < r → ∃ t : ℝ, |t| < ρ ∧ u = cis t := by
  have h1 : Tendsto arg (𝓝 1) (𝓝 0) := by
    have := (continuousAt_arg (x := 1) (by simp [mem_slitPlane_iff])).tendsto
    rwa [arg_one] at this
  obtain ⟨r, hr, hb⟩ := Metric.tendsto_nhds_nhds.1 h1 ρ hρ
  refine ⟨r, hr, fun u hu hur ↦ ⟨arg u, ?_, ?_⟩⟩
  · have := hb (x := u) (by rwa [dist_eq_norm])
    simpa [Real.dist_eq] using this
  · have := norm_mul_exp_arg_mul_I u
    rw [hu] at this
    rw [cis]
    simpa using this.symm

/-- `z / ζ` is in the slit plane if `z` is near the point `ζ` of the circle. -/
private lemma div_mem_slitPlane {z ζ : ℂ} (hζ : ‖ζ‖ = 1) (h : ‖z - ζ‖ < 1) :
    z / ζ ∈ slitPlane := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.symm ▸ one_ne_zero)
  have h1 : ‖z / ζ - 1‖ < 1 := by rwa [div_sub_one hζ0, norm_div, hζ, div_one]
  simpa using mem_slitPlane_of_norm_lt_one h1

private lemma log_div_sq_comm {z ζ : ℂ} (hζ : ‖ζ‖ = 1) (h : ‖z - ζ‖ < 1) :
    log (ζ / z) ^ 2 = log (z / ζ) ^ 2 := by
  have := slitPlane_arg_ne_pi (div_mem_slitPlane hζ h)
  rw [← inv_div z ζ, log_inv _ this, neg_sq]

/-- The function `1 / (z F' z)²`, in terms of `w = F z`. -/
private def diskQ (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((Function.invFunOn F (ball 0 1 \ {0}) w *
    deriv F (Function.invFunOn F (ball 0 1 \ {0}) w)) ^ 2)⁻¹

namespace IsExteriorWelding

variable {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ} {c : ℂ}

private lemma invFunOn_apply (h : IsExteriorWelding P F c) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    Function.invFunOn F (ball 0 1 \ {0}) (F z) = z :=
  h.injOn.leftInvOn_invFunOn hz

private lemma diskQ_apply (h : IsExteriorWelding P F c) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    diskQ F (F z) = ((z * deriv F z) ^ 2)⁻¹ := by
  rw [diskQ, h.invFunOn_apply hz]

private lemma notMem_omitted {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) : F z ∉ omitted F :=
  fun h ↦ h ⟨z, hz, rfl⟩

private lemma mem_omitted (h : IsExteriorWelding P F c) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    F z ∈ omitted F := by
  rw [← h.isGluedMap.image_sphere]
  exact mem_image_of_mem F hz

private lemma analyticAt (h : IsExteriorWelding P F c) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    AnalyticAt ℂ F z :=
  h.toIsExteriorMap.differentiableOn.analyticAt
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)

/-- The function `diskQ F` has a holomorphic continuation near `w₀`. -/
private def HasNiceNear (F : ℂ → ℂ) (w₀ : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ g w ∧ (w ∉ omitted F → g w = diskQ F w)

private lemma hasNiceNear_of_map (h : IsExteriorWelding P F c) {H : ℂ → ℂ} {z₀ : ℂ}
    (hH : AnalyticAt ℂ H z₀) (hd : deriv H z₀ ≠ 0) (hz₀ : z₀ ≠ 0)
    (heq : ∀ᶠ z in 𝓝 z₀, ∀ u ∈ ball (0 : ℂ) 1 \ {0}, F u = H z →
      (u * deriv F u) ^ 2 = (z * deriv H z) ^ 2) : HasNiceNear F (H z₀) := by
  obtain ⟨ψ, hψ0, hψc, hψ⟩ := exists_local_inverse hH hd
  have hψt : Tendsto ψ (𝓝 (H z₀)) (𝓝 z₀) := by
    have := hψc.tendsto
    rwa [hψ0] at this
  refine ⟨fun w ↦ ((ψ w * deriv H (ψ w)) ^ 2)⁻¹, ?_⟩
  have hev : ∀ᶠ z in 𝓝 z₀, (AnalyticAt ℂ H z ∧ deriv H z ≠ 0 ∧ z ≠ 0) ∧
      ∀ u ∈ ball (0 : ℂ) 1 \ {0}, F u = H z → (u * deriv F u) ^ 2 = (z * deriv H z) ^ 2 :=
    (hH.eventually_analyticAt.and
      ((hH.deriv.continuousAt.eventually_ne hd).and (eventually_ne_nhds hz₀))).and heq
  filter_upwards [hψ, hψt.eventually hev] with w hw hw'
  obtain ⟨⟨han, hd', h0⟩, hq⟩ := hw'
  refine ⟨?_, fun hwO ↦ ?_⟩
  · exact ((hw.2.mul (han.deriv.differentiableAt.comp w hw.2)).pow 2).inv
      (pow_ne_zero 2 (mul_ne_zero h0 hd'))
  · obtain ⟨u, hu, huw⟩ := not_not.1 hwO
    rw [← huw, h.diskQ_apply hu, huw, hq u hu (huw.trans hw.1.symm)]

private lemma hasNiceNear_image (h : IsExteriorWelding P F c) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ {0}) : HasNiceNear F (F z₀) := by
  refine h.hasNiceNear_of_map (h.analyticAt hz₀) (h.toIsExteriorMap.deriv_ne_zero hz₀) hz₀.2 ?_
  filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz₀] with z hz u hu huz
  rw [h.injOn hu hz huz]

/-- The continuation of `F` across the interval `k`. -/
private lemma exists_cont (h : IsExteriorWelding P F c) (k : Fin (2 * n)) {θ : ℝ}
    (hθ : θ ∈ P.arc k) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (cis θ) ∧ deriv G (cis θ) ≠ 0 ∧ G (cis θ) = F (cis θ) ∧
      ∀ᶠ z in 𝓝 (cis θ), (‖z‖ ≤ 1 → z ∈ closedBall (0 : ℂ) 1 \ {0} ∧ G z = F z) ∧
        (1 < ‖z‖ → cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z ∈ ball (0 : ℂ) 1 \ {0} ∧
          G z = F (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z) ∧
          (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z *
            deriv F (cis (P.cut k.castSucc + P.cut (P.pair k).succ) / z)) ^ 2 =
              (z * deriv G z) ^ 2) := by
  obtain ⟨G, hG, hGin, hGout⟩ := h.isGluedMap.exists_continuation k
  set s := P.cut k.castSucc + P.cut (P.pair k).succ
  set Ω := crossingDomain (P.cut k.castSucc) (P.cut k.succ)
  have hΩ : IsOpen Ω := isOpen_crossingDomain _ _
  have hmem : cis θ ∈ Ω := cis_mem_crossingDomain hθ
  have han : AnalyticAt ℂ G (cis θ) := hG.analyticAt (hΩ.mem_nhds hmem)
  have hcirc : ∀ φ ∈ P.arc k, G (cis φ) = F (cis φ) := fun φ hφ ↦
    hGin _ ⟨by rw [mem_closedBall_zero_iff, norm_cis], cis_mem_crossingDomain hφ⟩
  have hd : deriv G (cis θ) ≠ 0 := by
    intro h0
    refine (h.isGluedMap.exists_analytic k).2 θ hθ ?_
    have hcis : HasDerivAt cis (cis θ * I) θ := by
      have h1 := ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp.comp_ofReal
      simp only [id_eq, one_mul] at h1
      exact h1
    have h2 : HasDerivAt G 0 (cis θ) := h0 ▸ han.differentiableAt.hasDerivAt
    have h3 := h2.comp θ hcis
    rw [zero_mul] at h3
    refine (h3.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with φ hφ using (hcirc φ hφ).symm
  refine ⟨G, han, hd, hcirc θ hθ, ?_⟩
  have h0 : ∀ᶠ z in 𝓝 (cis θ), z ≠ 0 := eventually_ne_nhds (cis_ne_zero θ)
  filter_upwards [hΩ.mem_nhds hmem, h0] with z hz hz0
  refine ⟨fun hle ↦ ⟨⟨mem_closedBall_zero_iff.2 hle, hz0⟩,
    hGin z ⟨mem_closedBall_zero_iff.2 hle, hz⟩⟩, fun hlt ↦ ?_⟩
  have hu : cis s / z ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, div_ne_zero (cis_ne_zero s) hz0⟩
    rw [mem_ball_zero_iff, norm_div, norm_cis, div_lt_one (by linarith)]
    exact hlt
  refine ⟨hu, hGout z hz hlt.le, ?_⟩
  have hev : G =ᶠ[𝓝 z] fun y ↦ F (cis s * y⁻¹) := by
    filter_upwards [hΩ.mem_nhds hz,
      (isOpen_lt continuous_const continuous_norm).mem_nhds (show z ∈ {y : ℂ | 1 < ‖y‖} from hlt)]
      with y hy hy1
    rw [hGout y hy (le_of_lt hy1), div_eq_mul_inv]
  have hu' : cis s * z⁻¹ ∈ ball (0 : ℂ) 1 \ {0} := by rwa [← div_eq_mul_inv]
  have hder : HasDerivAt (fun y ↦ F (cis s * y⁻¹))
      (deriv F (cis s * z⁻¹) * (cis s * -(z ^ 2)⁻¹)) z :=
    HasDerivAt.comp z (h.analyticAt hu').differentiableAt.hasDerivAt
      ((hasDerivAt_inv hz0).const_mul (cis s))
  rw [hev.deriv_eq, hder.deriv, div_eq_mul_inv]
  generalize deriv F (cis s * z⁻¹) = D
  field_simp

private lemma hasNiceNear_arc (h : IsExteriorWelding P F c) (k : Fin (2 * n)) {θ : ℝ}
    (hθ : θ ∈ P.arc k) : HasNiceNear F (F (cis θ)) := by
  obtain ⟨G, han, hd, hG0, hev⟩ := h.exists_cont k hθ
  rw [← hG0]
  refine h.hasNiceNear_of_map han hd (cis_ne_zero θ) ?_
  filter_upwards [hev, hev.eventually_nhds] with z hz hzn u hu huz
  have huO : F u ∉ omitted F := notMem_omitted hu
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · have hzD : z ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨mem_ball_zero_iff.2 hlt, (hz.1 hlt.le).1.2⟩
    have huz' : u = z := h.injOn hu hzD (huz.trans (hz.1 hlt.le).2)
    have : G =ᶠ[𝓝 z] F := by
      filter_upwards [hzn, (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show z ∈ {y : ℂ | ‖y‖ < 1} from hlt)] with y hy hy1
      exact (hy.1 (le_of_lt hy1)).2
    rw [huz', this.deriv_eq]
  · exact absurd (h.mem_omitted (mem_sphere_zero_iff_norm.2 heq))
      (by rwa [← (hz.1 heq.le).2, ← huz])
  · obtain ⟨hv, hGv, hq⟩ := hz.2 hgt
    rw [h.injOn hu hv (huz.trans hGv), hq]

/-- The points `cis (±t)` are at the same distance from `1`. -/
private lemma norm_cis_neg_sub_one (t : ℝ) : ‖cis (-t) - 1‖ = ‖cis t - 1‖ := by
  have h : cis (-t) = starRingEnd ℂ (cis t) := by
    unfold cis
    rw [← exp_conj]
    simp
  rw [h, ← Complex.norm_conj (cis t - 1), map_sub, map_one]

/-- A point of the circle with the value of a node is a node. -/
private lemma exists_eq_node (hg : IsGluedMap P F c) {j : Fin (2 * n)} {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hζv : F ζ = F (P.node j)) : ∃ i, ζ = P.node i := by
  rcases P.exists_eq_node_or_mem_arc (mem_sphere_zero_iff_norm.1 hζ) with h1 | ⟨k, θ, hθ, rfl⟩
  · exact h1
  · exact absurd hζv.symm (hg.node_ne j hθ)

/-- Near two points `ζ`, `ζ'` of the circle with the value of a node, two points of the circle
with the same value are at the same angular distance from `ζ` and `ζ'`. -/
private lemma sq_eq_sq_of_apply_eq (hg : IsGluedMap P F c) (j : Fin (2 * n)) {ρ r : ℝ}
    (hends : ∀ i : Fin (2 * n), ∀ t : ℝ, t ≠ 0 → |t| < ρ →
      ∃ k, ∃ θ ∈ P.arc k, ∃ ζ' : ℂ, cis θ = P.node i * cis t ∧
        cis (P.refl k θ) = ζ' * cis (-t) ∧ F ζ' = F (P.node i) ∧ ζ' ∈ sphere (0 : ℂ) 1 ∧
        P.node i * ζ' = cis (P.cut k.castSucc + P.cut (P.pair k).succ))
    (huniq : ∀ z : ℂ, ∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = F (P.node j) →
      ∀ ζ' ∈ sphere (0 : ℂ) 1, F ζ' = F (P.node j) → ‖z - ζ‖ < r → ‖z - ζ'‖ < r → ζ = ζ')
    {ζ ζ' : ℂ} (hζs : ζ ∈ sphere (0 : ℂ) 1) (hζv : F ζ = F (P.node j))
    (hζ's : ζ' ∈ sphere (0 : ℂ) 1) (hζ'v : F ζ' = F (P.node j)) {t t' : ℝ}
    (ht : |t| < ρ) (ht1 : |t| < 1) (ht' : |t'| < ρ) (ht'1 : |t'| < 1)
    (htr : ‖cis t - 1‖ < r) (ht'r : ‖cis t' - 1‖ < r) (he : F (ζ * cis t) = F (ζ' * cis t')) :
    t ^ 2 = t' ^ 2 := by
  have hdist : ∀ ξ ∈ sphere (0 : ℂ) 1, ∀ s : ℝ, ‖ξ * cis s - ξ‖ = ‖cis s - 1‖ := by
    intro ξ hξ s
    rw [← mul_sub_one, norm_mul, mem_sphere_zero_iff_norm.1 hξ, one_mul]
  have hcis : ∀ s s' : ℝ, |s| < 1 → |s'| < 1 → cis s = cis s' → s = s' := by
    intro s s' hs hs' h
    have := congrArg log h
    rw [log_cis (hs.trans (by linarith [Real.two_le_pi])),
      log_cis (hs'.trans (by linarith [Real.two_le_pi]))] at this
    simpa using this
  have same : ζ * cis t = ζ' * cis t' → t ^ 2 = t' ^ 2 := by
    intro hz
    have h1 : ζ = ζ' := huniq (ζ * cis t) ζ hζs hζv ζ' hζ's hζ'v (by rwa [hdist ζ hζs])
      (by rwa [hz, hdist ζ' hζ's])
    rw [← h1] at hz
    rw [hcis t t' ht1 ht'1 (mul_left_cancel₀ (ne_zero_of_mem_unit_sphere ⟨ζ, hζs⟩) hz)]
  have hzero : ∀ ξ : ℂ, ξ * cis 0 = ξ := fun ξ ↦ by simp [cis]
  by_cases ht0 : t = 0
  · by_cases ht0' : t' = 0
    · rw [ht0, ht0']
    obtain ⟨i, rfl⟩ := exists_eq_node hg hζs hζv
    obtain ⟨i', rfl⟩ := exists_eq_node hg hζ's hζ'v
    obtain ⟨k, θ, hθ, -, hθt, -⟩ := hends i' t' ht0' ht'
    rw [ht0, hzero, ← hθt] at he
    exact absurd he (hg.node_ne i hθ)
  obtain ⟨i, rfl⟩ := exists_eq_node hg hζs hζv
  obtain ⟨k, θ, hθ, ζ₁, hθt, hθr, hF1, hζ1, -⟩ := hends i t ht0 ht
  have hz' : ζ' * cis t' ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_cis, mul_one,
      mem_sphere_zero_iff_norm.1 hζ's]
  rcases P.exists_eq_node_or_mem_arc (mem_sphere_zero_iff_norm.1 hz') with ⟨m, hm⟩ | ⟨m, φ, hφ, hm⟩
  · rw [← hθt, hm] at he
    exact absurd he.symm (hg.node_ne m hθ)
  rcases hg.eq_or_eq_refl hθ hφ (by rw [hθt, he, hm]) with ⟨-, hθφ⟩ | ⟨-, hφr⟩
  · exact same (by rw [← hθt, hm, hθφ])
  have hz'1 : ζ' * cis t' = ζ₁ * cis (-t) := by rw [hm, hφr, hθr]
  have hζeq : ζ₁ = ζ' := by
    refine huniq (ζ' * cis t') ζ₁ hζ1 (hF1.trans hζv) ζ' hζ's hζ'v ?_ (by rwa [hdist ζ' hζ's])
    rwa [hz'1, hdist ζ₁ hζ1, norm_cis_neg_sub_one]
  rw [hζeq] at hz'1
  rw [hcis t' (-t) ht'1 (by rwa [abs_neg])
    (mul_left_cancel₀ (ne_zero_of_mem_unit_sphere ⟨ζ', hζ's⟩) hz'1), neg_sq]

/-- A radius `r` such that the values `log (z / ζ)²`, for `z` within `r` of a point `ζ` of the
circle with the value of a node, depend only on `F z`. -/
private lemma exists_log_radius (h : IsExteriorWelding P F c) (j : Fin (2 * n)) :
    ∃ r > 0, r ≤ 1 ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = F (P.node j) →
        ∀ ζ' ∈ sphere (0 : ℂ) 1, F ζ' = F (P.node j) →
        ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, ∀ z' ∈ closedBall (0 : ℂ) 1 \ {0},
          ‖z - ζ‖ < r → ‖z' - ζ'‖ < r → F z = F z' → log (z / ζ) ^ 2 = log (z' / ζ') ^ 2) ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = F (P.node j) → ∀ z ∈ sphere (0 : ℂ) 1, ‖z - ζ‖ < r →
        z ≠ ζ → ∃ k, ∃ θ ∈ P.arc k, ∃ ζ₁ ∈ sphere (0 : ℂ) 1, cis θ = z ∧ F ζ₁ = F (P.node j) ∧
          ζ * ζ₁ = cis (P.cut k.castSucc + P.cut (P.pair k).succ) := by
  have hg := h.isGluedMap
  set w₀ := F (P.node j)
  set Z := {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w₀}
  have hZfin : Z.Finite := by
    refine (finite_range P.node).subset fun ζ hζ ↦ ?_
    obtain ⟨i, rfl⟩ := exists_eq_node hg hζ.1 hζ.2
    exact mem_range_self i
  obtain ⟨ρ, hρ, hends⟩ := hg.exists_ends
  obtain ⟨r₁, hr₁, hcis⟩ := exists_cis_eq_of_norm_sub_lt (ρ := min ρ 1) (lt_min hρ one_pos)
  -- the points of `Z` are separated
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ ζ ∈ Z, ∀ ζ' ∈ Z, ‖ζ - ζ'‖ < δ → ζ = ζ' := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ζ ∈ Z, ∀ ζ' ∈ Z, ‖ζ - ζ'‖ < δ → ζ = ζ' := by
      refine (hZfin.eventually_all).2 fun ζ _ ↦ (hZfin.eventually_all).2 fun ζ' _ ↦ ?_
      by_cases he : ζ = ζ'
      · exact Eventually.of_forall fun _ _ ↦ he
      · have : 0 < ‖ζ - ζ'‖ := norm_pos_iff.2 (sub_ne_zero.2 he)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with δ hδ hlt
        exact absurd (hlt.trans hδ) (lt_irrefl _)
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  set r := min (min r₁ (δ / 2)) 1
  have hr0 : 0 < r := lt_min (lt_min hr₁ (half_pos hδ)) one_pos
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have huniq : ∀ z : ℂ, ∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = w₀ → ∀ ζ' ∈ sphere (0 : ℂ) 1,
      F ζ' = w₀ → ‖z - ζ‖ < r → ‖z - ζ'‖ < r → ζ = ζ' := by
    intro z ζ hζ hζv ζ' hζ' hζ'v h1 h2
    refine hsep ζ ⟨hζ, hζv⟩ ζ' ⟨hζ', hζ'v⟩ ?_
    have := norm_sub_le_norm_sub_add_norm_sub ζ z ζ'
    rw [norm_sub_rev ζ z] at this
    linarith
  -- points of the circle near `ζ`
  have hcircle : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ z ∈ sphere (0 : ℂ) 1, ‖z - ζ‖ < r →
      ∃ t : ℝ, |t| < ρ ∧ |t| < 1 ∧ ‖cis t - 1‖ < r ∧ z = ζ * cis t := by
    intro ζ hζ z hz hzζ
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have hζ0 : ζ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨ζ, hζ⟩
    have hn : ‖z / ζ - 1‖ = ‖z - ζ‖ := by rw [div_sub_one hζ0, norm_div, hζ1, div_one]
    obtain ⟨t, ht, he⟩ := hcis (z / ζ)
      (by rw [norm_div, mem_sphere_zero_iff_norm.1 hz, hζ1, div_one])
      (hn ▸ hzζ.trans_le hrr₁)
    exact ⟨t, ht.trans_le (min_le_left _ _), ht.trans_le (min_le_right _ _), he ▸ hn ▸ hzζ,
      by rw [← he]; field_simp⟩
  refine ⟨r, hr0, min_le_right _ _, ?_, ?_⟩
  · intro ζ hζs hζv ζ' hζ's hζ'v z hz z' hz' hzζ hz'ζ he
    rcases mem_punctured_or_sphere hz with h1 | h1 <;>
      rcases mem_punctured_or_sphere hz' with h2 | h2
    · obtain rfl := h.injOn h1 h2 he
      rw [huniq z ζ hζs hζv ζ' hζ's hζ'v hzζ hz'ζ]
    · exact absurd (h.mem_omitted h2) (he ▸ notMem_omitted h1)
    · exact absurd (h.mem_omitted h1) (he.symm ▸ notMem_omitted h2)
    obtain ⟨t, ht, ht1, htr, rfl⟩ := hcircle ζ hζs z h1 hzζ
    obtain ⟨t', ht', ht'1, ht'r, rfl⟩ := hcircle ζ' hζ's z' h2 hz'ζ
    have hsq := sq_eq_sq_of_apply_eq hg j hends huniq hζs hζv hζ's hζ'v ht ht1 ht' ht'1 htr
      ht'r he
    have hπ : (1 : ℝ) < π := by linarith [Real.two_le_pi]
    rw [mul_div_cancel_left₀ _ (ne_zero_of_mem_unit_sphere ⟨ζ, hζs⟩),
      mul_div_cancel_left₀ _ (ne_zero_of_mem_unit_sphere ⟨ζ', hζ's⟩), log_cis (ht1.trans hπ),
      log_cis (ht'1.trans hπ), mul_pow, mul_pow]
    norm_cast
    rw [hsq]
  · intro ζ hζs hζv z hz hzζ hne
    obtain ⟨t, ht, -, -, rfl⟩ := hcircle ζ hζs z hz hzζ
    have ht0 : t ≠ 0 := by
      intro ht0
      exact hne (by simp [ht0, cis])
    obtain ⟨i, rfl⟩ := exists_eq_node hg hζs hζv
    obtain ⟨k, θ, hθ, ζ₁, hθt, -, hF1, hζ1', hprod⟩ := hends i t ht0 ht
    exact ⟨k, θ, hθ, ζ₁, hζ1', hθt, hF1.trans hζv, hprod⟩

/-- `S` is a local coordinate at the value `w₀` within radius `r`: `S (F z) = log (z / ζ)²`
for `z` within `r` of a point `ζ` of the circle with value `w₀`. -/
private def IsNodeCoordinate (F : ℂ → ℂ) (w₀ : ℂ) (r : ℝ) (S : ℂ → ℂ) : Prop :=
  ∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = w₀ → ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, ‖z - ζ‖ < r →
    S (F z) = log (z / ζ) ^ 2

/-- A function of `F z` can be defined by `log (z / ζ)²` if these values depend only on `F z`. -/
private lemma exists_isNodeCoordinate {w₀ : ℂ} {r : ℝ}
    (hwd : ∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = w₀ → ∀ ζ' ∈ sphere (0 : ℂ) 1, F ζ' = w₀ →
      ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, ∀ z' ∈ closedBall (0 : ℂ) 1 \ {0},
        ‖z - ζ‖ < r → ‖z' - ζ'‖ < r → F z = F z' → log (z / ζ) ^ 2 = log (z' / ζ') ^ 2) :
    ∃ S, IsNodeCoordinate F w₀ r S := by
  classical
  let R : ℂ → ℂ → Prop := fun w s ↦ ∃ ζ ∈ sphere (0 : ℂ) 1, F ζ = w₀ ∧
    ∃ z ∈ closedBall (0 : ℂ) 1 \ {0}, ‖z - ζ‖ < r ∧ F z = w ∧ s = log (z / ζ) ^ 2
  refine ⟨fun w ↦ if hw : ∃ s, R w s then hw.choose else 0, fun ζ hζ hζv z hz hzζ ↦ ?_⟩
  have hex : ∃ s, R (F z) s := ⟨_, ζ, hζ, hζv, z, hz, hzζ, rfl, rfl⟩
  simp only [dite_eq_left hex]
  obtain ⟨ζ', hζ', hζ'v, z', hz', hz'ζ, he, hs⟩ := hex.choose_spec
  rw [hs]
  exact hwd ζ' hζ' hζ'v ζ hζ hζv z' hz' z hz hz'ζ hzζ he

/-- Every complex number is a value of `F` on the punctured closed disc. -/
private lemma exists_preimage_closedBall (h : IsExteriorWelding P F c) (w : ℂ) :
    ∃ z ∈ closedBall (0 : ℂ) 1 \ {0}, F z = w := by
  by_cases hw : w ∈ omitted F
  · rw [← h.isGluedMap.image_sphere] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, sphere_subset_punctured hz, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := not_not.1 hw
    exact ⟨z, ⟨ball_subset_closedBall hz.1, hz.2⟩, rfl⟩

private lemma continuousAt_nodeCoordinate (h : IsExteriorWelding P F c) {w₀ : ℂ}
    (hw₀O : w₀ ∈ omitted F) {r : ℝ} (hr0 : 0 < r) {S : ℂ → ℂ} (hS : IsNodeCoordinate F w₀ r S)
    (hSw₀ : S w₀ = 0) : ContinuousAt S w₀ := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : Tendsto (fun u : ℂ ↦ log u ^ 2) (𝓝 1) (𝓝 0) := by
    have h2 : ContinuousAt (fun u : ℂ ↦ log u ^ 2) 1 :=
      (continuousAt_clog (by simp [mem_slitPlane_iff])).pow 2
    have := h2.tendsto
    simpa only [log_one, zero_pow two_ne_zero] using this
  obtain ⟨η, hη, hb⟩ := Metric.tendsto_nhds_nhds.1 h1 ε hε
  filter_upwards [h.toIsExteriorMap.eventually_preimage_near h.continuousOn hw₀O (lt_min hη hr0)]
    with w hw
  obtain ⟨z, hz, rfl⟩ := h.exists_preimage_closedBall w
  obtain ⟨ζ, hζ, hζv, hzζ⟩ := hw z hz rfl
  rw [hSw₀, hS ζ hζ hζv z hz (hzζ.trans_le (min_le_right _ _))]
  refine hb ?_
  rw [dist_eq_norm, div_sub_one (ne_zero_of_mem_unit_sphere ⟨ζ, hζ⟩), norm_div,
    mem_sphere_zero_iff_norm.1 hζ, div_one]
  exact hzζ.trans_le (min_le_left _ _)

/-- A function with `S (H z) = log (z / ζ)²`, `H` locally invertible, is differentiable. -/
private lemma differentiableAt_of_apply_eq_log {S H : ℂ → ℂ} {z₀ ζ : ℂ} (hH : AnalyticAt ℂ H z₀)
    (hd : deriv H z₀ ≠ 0) (hζ : ‖ζ‖ = 1) (hz₀ : ‖z₀ - ζ‖ < 1)
    (hev : ∀ᶠ z in 𝓝 z₀, S (H z) = log (z / ζ) ^ 2) : DifferentiableAt ℂ S (H z₀) := by
  obtain ⟨ψ, hψ0, hψc, hψ⟩ := exists_local_inverse hH hd
  have hψt : Tendsto ψ (𝓝 (H z₀)) (𝓝 z₀) := by
    have := hψc.tendsto
    rwa [hψ0] at this
  have heq : S =ᶠ[𝓝 (H z₀)] fun w ↦ log (ψ w / ζ) ^ 2 := by
    filter_upwards [hψ, hψt.eventually hev] with w hw hw'
    rwa [hw.1] at hw'
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine ((hψ.self_of_nhds.2.div_const ζ).clog ?_).pow 2
  rw [hψ0]
  exact div_mem_slitPlane hζ hz₀

private lemma eventually_differentiableAt_nodeCoordinate (h : IsExteriorWelding P F c) {w₀ : ℂ}
    (hw₀O : w₀ ∈ omitted F) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {S : ℂ → ℂ}
    (hS : IsNodeCoordinate F w₀ r S)
    (hreg : ∀ ζ ∈ sphere (0 : ℂ) 1, F ζ = w₀ → ∀ z ∈ sphere (0 : ℂ) 1, ‖z - ζ‖ < r →
      z ≠ ζ → ∃ k, ∃ θ ∈ P.arc k, ∃ ζ₁ ∈ sphere (0 : ℂ) 1, cis θ = z ∧ F ζ₁ = w₀ ∧
        ζ * ζ₁ = cis (P.cut k.castSucc + P.cut (P.pair k).succ)) :
    ∀ᶠ w in 𝓝[≠] w₀, DifferentiableAt ℂ S w := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.toIsExteriorMap.eventually_preimage_near h.continuousOn hw₀O hr0]
    with w hw hne
  obtain ⟨z, hz, rfl⟩ := h.exists_preimage_closedBall w
  obtain ⟨ζ, hζ, hζv, hzζ⟩ := hw z hz rfl
  have hζ1 := mem_sphere_zero_iff_norm.1 hζ
  have hnear : ∀ᶠ y in 𝓝 z, ‖y - ζ‖ < r :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
      (show z ∈ {y : ℂ | ‖y - ζ‖ < r} from hzζ)
  rcases mem_punctured_or_sphere hz with h1 | h1
  · refine differentiableAt_of_apply_eq_log (h.analyticAt h1)
      (h.toIsExteriorMap.deriv_ne_zero h1) hζ1 (hzζ.trans_le hr1) ?_
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds h1, hnear] with y hy hy1
    exact hS ζ hζ hζv y ⟨ball_subset_closedBall hy.1, hy.2⟩ hy1
  have hzne : z ≠ ζ := fun he ↦ hne (show F z = w₀ by rw [he, hζv])
  obtain ⟨k, θ, hθ, ζ₁, hζ1', hθt, hF1, hprod⟩ := hreg ζ hζ hζv z h1 hzζ hzne
  obtain ⟨G, han, hd, hG0, hev⟩ := h.exists_cont k hθ
  have : F z = G z := by rw [← hθt, hG0]
  rw [this]
  refine differentiableAt_of_apply_eq_log (hθt ▸ han) (hθt ▸ hd) hζ1 (hzζ.trans_le hr1) ?_
  rw [hθt] at hev
  filter_upwards [hev, hnear] with y hy hy1
  rcases le_or_gt ‖y‖ 1 with hle | hgt
  · obtain ⟨hy2, hy3⟩ := hy.1 hle
    rw [hy3, hS ζ hζ hζv y hy2 hy1]
  obtain ⟨hu, hGu, -⟩ := hy.2 hgt
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hgt
    linarith
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨ζ, hζ⟩
  have hζ₁0 : ζ₁ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨ζ₁, hζ1'⟩
  have huζ : ‖cis (P.cut k.castSucc + P.cut (P.pair k).succ) / y - ζ₁‖ < r := by
    have e : cis (P.cut k.castSucc + P.cut (P.pair k).succ) / y - ζ₁ = ζ₁ * ((ζ - y) / y) := by
      rw [← hprod]
      field_simp
    rw [e, norm_mul, mem_sphere_zero_iff_norm.1 hζ1', one_mul, norm_div, norm_sub_rev]
    exact (div_le_self (norm_nonneg _) hgt.le).trans_lt hy1
  rw [hGu, hS ζ₁ hζ1' hF1 _ ⟨ball_subset_closedBall hu.1, hu.2⟩ huζ]
  have e : cis (P.cut k.castSucc + P.cut (P.pair k).succ) / y / ζ₁ = ζ / y := by
    rw [← hprod]
    field_simp
  rw [e, log_div_sq_comm hζ1 (hy1.trans_le hr1)]

/-- The differential equation `S'² = 4 S q` of the local coordinate, off the omitted set. -/
private lemma eventually_deriv_sq_nodeCoordinate (h : IsExteriorWelding P F c) {w₀ : ℂ}
    (hw₀O : w₀ ∈ omitted F) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {S : ℂ → ℂ}
    (hS : IsNodeCoordinate F w₀ r S) :
    ∀ᶠ w in 𝓝 w₀, w ∉ omitted F → deriv S w ^ 2 = 4 * S w * diskQ F w := by
  filter_upwards [h.toIsExteriorMap.eventually_preimage_near h.continuousOn hw₀O hr0]
    with w hw hwO
  obtain ⟨z, hz, rfl⟩ := not_not.1 hwO
  obtain ⟨ζ, hζ, hζv, hzζ⟩ := hw z ⟨ball_subset_closedBall hz.1, hz.2⟩ rfl
  have hζ1 := mem_sphere_zero_iff_norm.1 hζ
  have hsl := div_mem_slitPlane hζ1 (hzζ.trans_le hr1)
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨ζ, hζ⟩
  have hev : (fun y ↦ S (F y)) =ᶠ[𝓝 z] fun y ↦ log (y / ζ) ^ 2 := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz,
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
        (show z ∈ {y : ℂ | ‖y - ζ‖ < r} from hzζ)] with y hy hy1
    exact hS ζ hζ hζv y ⟨ball_subset_closedBall hy.1, hy.2⟩ hy1
  have hFz := (h.analyticAt hz).differentiableAt.hasDerivAt
  have hSF : DifferentiableAt ℂ S (F z) := differentiableAt_of_apply_eq_log (h.analyticAt hz)
    (h.toIsExteriorMap.deriv_ne_zero hz) hζ1 (hzζ.trans_le hr1) hev
  have h1 : HasDerivAt (fun y ↦ S (F y)) (deriv S (F z) * deriv F z) z :=
    HasDerivAt.comp z hSF.hasDerivAt hFz
  have h2 : HasDerivAt (fun y ↦ log (y / ζ) ^ 2) (2 * log (z / ζ) * (ζ⁻¹ / (z / ζ))) z := by
    have h3 : HasDerivAt (fun y : ℂ ↦ y / ζ) ζ⁻¹ z := by
      simpa using (hasDerivAt_id z).div_const ζ
    simpa using (h3.clog hsl).fun_pow 2
  have h4 := h1.unique (h2.congr_of_eventuallyEq hev)
  have h5 : ζ⁻¹ / (z / ζ) = z⁻¹ := by field_simp
  rw [h5] at h4
  have hz0 : z ≠ 0 := hz.2
  have hd0 := h.toIsExteriorMap.deriv_ne_zero hz
  have h6 : deriv S (F z) = 2 * log (z / ζ) / (z * deriv F z) := by
    rw [eq_div_iff (mul_ne_zero hz0 hd0)]
    calc deriv S (F z) * (z * deriv F z) = z * (deriv S (F z) * deriv F z) := by ring
      _ = 2 * log (z / ζ) := by rw [h4]; field_simp
  rw [h6, hS ζ hζ hζv z ⟨ball_subset_closedBall hz.1, hz.2⟩ hzζ, h.diskQ_apply hz]
  ring

/-- **The local coordinate at a node.** A holomorphic `S` with `S (F z) = log (z / ζ)²` near each
point `ζ` of the circle with the value of the node; `S'² = 4 S q`. -/
private lemma exists_coordinate (h : IsExteriorWelding P F c) (j : Fin (2 * n)) :
    ∃ r > 0, ∃ S : ℂ → ℂ, AnalyticAt ℂ S (F (P.node j)) ∧ S (F (P.node j)) = 0 ∧
      IsNodeCoordinate F (F (P.node j)) r S ∧
      ∀ᶠ w in 𝓝 (F (P.node j)), w ∉ omitted F → deriv S w ^ 2 = 4 * S w * diskQ F w := by
  obtain ⟨r, hr0, hr1, hwd, hreg⟩ := h.exists_log_radius j
  have hnode : P.node j ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (norm_cis _)
  have hw₀O : F (P.node j) ∈ omitted F := h.mem_omitted hnode
  obtain ⟨S, hS⟩ := exists_isNodeCoordinate hwd
  have hSw₀ : S (F (P.node j)) = 0 := by
    have := hS _ hnode rfl _ (sphere_subset_punctured hnode) (by simpa using hr0)
    rwa [div_self (ne_zero_of_mem_unit_sphere ⟨_, hnode⟩), log_one,
      zero_pow two_ne_zero] at this
  exact ⟨r, hr0, S, analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (h.eventually_differentiableAt_nodeCoordinate hw₀O hr0 hr1 hS hreg)
      (h.continuousAt_nodeCoordinate hw₀O hr0 hS hSw₀),
    hSw₀, hS, h.eventually_deriv_sq_nodeCoordinate hw₀O hr0 hr1 hS⟩

/-- The points `ζ e^{-x}`, `x > 0` small, give the value `x²` of the local coordinate. -/
private lemma eventually_radial (h : IsExteriorWelding P F c) {w₀ ζ : ℂ}
    (hζs : ζ ∈ sphere (0 : ℂ) 1) (hζv : F ζ = w₀) {r : ℝ} (hr0 : 0 < r) {S : ℂ → ℂ}
    (hS : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, ‖z - ζ‖ < r → S (F z) = log (z / ζ) ^ 2) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ζ * (Real.exp (-x) : ℂ) ∈ ball (0 : ℂ) 1 \ {0} ∧
      S (F (ζ * (Real.exp (-x) : ℂ))) = (x : ℂ) ^ 2 ∧
      Tendsto (fun y : ℝ ↦ F (ζ * (Real.exp (-y) : ℂ))) (𝓝[>] 0) (𝓝 w₀) := by
  set v : ℝ → ℂ := fun x ↦ ζ * Real.exp (-x) with hv
  have hζ0 : ζ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨ζ, hζs⟩
  have hζ1 := mem_sphere_zero_iff_norm.1 hζs
  have hvt : Tendsto v (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous v := by fun_prop
    have h2 := this.tendsto 0
    simp only [hv, neg_zero, Real.exp_zero, ofReal_one, mul_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hvD : ∀ᶠ x in 𝓝[>] (0 : ℝ), v x ∈ ball (0 : ℂ) 1 \ {0} := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine ⟨?_, mul_ne_zero hζ0 (ofReal_ne_zero.2 (Real.exp_pos _).ne')⟩
    rw [mem_ball_zero_iff, norm_mul, hζ1, one_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos hx
  have hFt : Tendsto (fun y ↦ F (v y)) (𝓝[>] 0) (𝓝 w₀) := by
    rw [← hζv]
    refine (h.continuousOn ζ (sphere_subset_punctured hζs)).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨hvt, ?_⟩
    filter_upwards [hvD] with x hx using ⟨ball_subset_closedBall hx.1, hx.2⟩
  have hnr : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖v x - ζ‖ < r := by
    filter_upwards [hvt (ball_mem_nhds ζ hr0)] with x hx
    rwa [mem_preimage, mem_ball, dist_eq_norm] at hx
  filter_upwards [hvD, hnr] with x hx hxr
  refine ⟨hx, ?_, hFt⟩
  change S (F (v x)) = _
  rw [hS _ ⟨ball_subset_closedBall hx.1, hx.2⟩ hxr]
  have : v x / ζ = (Real.exp (-x) : ℂ) := by
    simp only [hv]
    rw [mul_div_cancel_left₀ _ hζ0]
  rw [this, ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast
  ring

/-- If the local coordinate at a node has a simple zero, the node is a leaf. -/
private lemma mem_leafPoints_of_deriv_ne_zero (h : IsExteriorWelding P F c) (j : Fin (2 * n))
    {r : ℝ} (hr0 : 0 < r) {S : ℂ → ℂ} (hSan : AnalyticAt ℂ S (F (P.node j)))
    (hdS : deriv S (F (P.node j)) ≠ 0)
    (hS : IsNodeCoordinate F (F (P.node j)) r S) : P.node j ∈ P.leafPoints := by
  have hg := h.isGluedMap
  set w₀ := F (P.node j) with hw₀
  set Z := {ζ ∈ sphere (0 : ℂ) 1 | F ζ = w₀}
  have hjZ : P.node j ∈ Z := ⟨mem_sphere_zero_iff_norm.2 (norm_cis _), hw₀.symm⟩
  have hv_ev := fun ζ (hζ : ζ ∈ Z) ↦
    h.eventually_radial hζ.1 hζ.2 hr0 (hS ζ hζ.1 hζ.2)
  have hone : ∀ ζ ∈ Z, ζ = P.node j := by
    intro ζ hζ
    obtain ⟨x, hx⟩ := (hv_ev ζ hζ).exists
    have h1 := hx.2.2
    obtain ⟨y, -, hy'⟩ := (hv_ev _ hjZ).exists
    have h2 := hy'.2
    obtain ⟨U, hU, hUo, hwU⟩ : ∃ U : Set ℂ, InjOn S U ∧ IsOpen U ∧ w₀ ∈ U := by
      have hs : HasStrictDerivAt S (deriv S w₀) w₀ := hSan.hasStrictDerivAt
      set e := (hs.hasStrictFDerivAt_equiv hdS).toOpenPartialHomeomorph S
      exact ⟨e.source, e.injOn, e.open_source,
        (hs.hasStrictFDerivAt_equiv hdS).mem_toOpenPartialHomeomorph_source⟩
    have hev := (((hv_ev ζ hζ).and (hv_ev _ hjZ)).and
      ((h1.eventually (hUo.mem_nhds hwU)).and (h2.eventually (hUo.mem_nhds hwU))))
    obtain ⟨z, ⟨hz1, hz2⟩, hz3, hz4⟩ := hev.exists
    have he : F (ζ * (Real.exp (-z) : ℂ)) = F (P.node j * (Real.exp (-z) : ℂ)) :=
      hU hz3 hz4 (by rw [hz1.2.1, hz2.2.1])
    have := h.injOn hz1.1 hz2.1 he
    exact mul_right_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') this
  obtain ⟨k, hk⟩ := P.exists_cis_succ_eq_node j
  have hle : P.cut k.castSucc ≤ P.cut k.succ := (P.strictMono_cut Fin.castSucc_lt_succ).le
  have hend : P.refl k (P.cut k.succ) = P.cut (P.pair k).castSucc := by
    have := P.length_eq k
    simp only [NestedPartition.refl]
    linarith
  have hmem : cis (P.cut (P.pair k).castSucc) ∈ Z := by
    refine ⟨mem_sphere_zero_iff_norm.2 (norm_cis _), ?_⟩
    rw [← hend, hg.glue_closed k (right_mem_Icc.2 hle), hk]
  exact ⟨k, hk.symm, (hone _ hmem).symm⟩

/-- If the local coordinate `S` has a zero of order at least two, `S'² / (4 S)` is holomorphic. -/
private lemma hasNiceNear_of_order {w₀ : ℂ} {S V : ℂ → ℂ} {m : ℕ} (hm2 : 2 ≤ m)
    (hw₀O : w₀ ∈ omitted F) (hVan : AnalyticAt ℂ V w₀) (hV0 : V w₀ ≠ 0)
    (hSV : ∀ᶠ w in 𝓝 w₀, S w = (w - w₀) ^ m • V w)
    (hode : ∀ᶠ w in 𝓝 w₀, w ∉ omitted F → deriv S w ^ 2 = 4 * S w * diskQ F w) :
    HasNiceNear F w₀ := by
  set g : ℂ → ℂ := fun w ↦
    (w - w₀) ^ (m - 2) * ((m : ℂ) * V w + (w - w₀) * deriv V w) ^ 2 / (4 * V w) with hgdef
  refine ⟨g, ?_⟩
  have hmk : ∃ k, m = k + 2 := ⟨m - 2, by lia⟩
  obtain ⟨k, hk⟩ := hmk
  filter_upwards [hode, hSV.eventually_nhds, hVan.eventually_analyticAt,
    hVan.continuousAt.eventually_ne hV0] with w hw hwS hwV hwV0
  refine ⟨?_, fun hwO ↦ ?_⟩
  · have h1 : DifferentiableAt ℂ V w := hwV.differentiableAt
    have h2 : DifferentiableAt ℂ (deriv V) w := hwV.deriv.differentiableAt
    exact ((((differentiableAt_id.sub_const w₀).pow (m - 2)).mul
      (((differentiableAt_const _).mul h1 |>.add
        ((differentiableAt_id.sub_const w₀).mul h2)).pow 2)).div
      ((differentiableAt_const _).mul h1) (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hwV0))
  have hww : w - w₀ ≠ 0 := sub_ne_zero.2 fun he ↦ hwO (he ▸ hw₀O)
  have hSw : S w = (w - w₀) ^ m * V w := by rw [hwS.self_of_nhds, smul_eq_mul]
  have hdSw : deriv S w =
      (w - w₀) ^ (k + 1) * ((m : ℂ) * V w + (w - w₀) * deriv V w) := by
    have he : S =ᶠ[𝓝 w] fun y ↦ (y - w₀) ^ m * V y := by
      filter_upwards [hwS] with y hy
      rw [hy, smul_eq_mul]
    have hd : HasDerivAt (fun y ↦ (y - w₀) ^ m * V y)
        ((m : ℂ) * (w - w₀) ^ (m - 1) * 1 * V w + (w - w₀) ^ m * deriv V w) w :=
      (((hasDerivAt_id w).sub_const w₀).fun_pow m).mul hwV.differentiableAt.hasDerivAt
    rw [he.deriv_eq, hd.deriv, hk]
    have : k + 2 - 1 = k + 1 := by lia
    rw [this]
    ring
  have h4 := hw hwO
  rw [hdSw, hSw] at h4
  have hq : diskQ F w = ((w - w₀) ^ (k + 1) * ((m : ℂ) * V w + (w - w₀) * deriv V w)) ^ 2 /
      (4 * ((w - w₀) ^ m * V w)) := by
    rw [h4, mul_div_cancel_left₀]
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (mul_ne_zero (pow_ne_zero _ hww) hwV0)
  have hk' : m - 2 = k := by lia
  simp only [hgdef, hq, hk']
  rw [hk]
  field_simp
  ring

private lemma hasNiceNear_node (h : IsExteriorWelding P F c) (j : Fin (2 * n))
    (hleaf : F (P.node j) ∉ F '' P.leafPoints) : HasNiceNear F (F (P.node j)) := by
  obtain ⟨r, hr0, S, hSan, hSw₀, hS, hode⟩ := h.exists_coordinate j
  have hnode : P.node j ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (norm_cis _)
  set w₀ := F (P.node j) with hw₀
  have hSne : analyticOrderAt S w₀ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hv := h.eventually_radial hnode hw₀.symm hr0 (hS _ hnode hw₀.symm)
    obtain ⟨x, -, -, hFt⟩ := hv.exists
    obtain ⟨y, ⟨⟨-, hy, -⟩, h0⟩, hy0⟩ :=
      ((hv.and (hFt.eventually htop)).and self_mem_nhdsWithin).exists
    have h1 : (y : ℂ) ^ 2 = 0 := hy.symm.trans h0
    exact (ne_of_gt hy0) (by simpa using h1)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hSne
  obtain ⟨V, hVan, hV0, hSV⟩ := (hSan.analyticOrderAt_eq_natCast).1 hm.symm
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := hSV.self_of_nhds
    rw [sub_self, pow_zero, one_smul, hSw₀] at this
    exact hV0 this.symm
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by lia
    have hdS : deriv S w₀ ≠ 0 := by
      have he : S =ᶠ[𝓝 w₀] fun w ↦ (w - w₀) * V w := by
        filter_upwards [hSV] with w hw
        rw [hw, hm1, pow_one, smul_eq_mul]
      have hd : HasDerivAt (fun w ↦ (w - w₀) * V w) (1 * V w₀ + (w₀ - w₀) * deriv V w₀) w₀ :=
        ((hasDerivAt_id w₀).sub_const w₀).mul hVan.differentiableAt.hasDerivAt
      rw [he.deriv_eq, hd.deriv, sub_self, zero_mul, add_zero, one_mul]
      exact hV0
    exact absurd ⟨_, h.mem_leafPoints_of_deriv_ne_zero j hr0 hSan hdS hS, hw₀.symm⟩ hleaf
  · exact hasNiceNear_of_order hm2 (h.mem_omitted hnode) hVan hV0 hSV hode

end IsExteriorWelding

/-- **The quadratic differential of an exterior welding.** -/
theorem IsExteriorWelding.exists_quadraticDifferential {n : ℕ} {P : NestedPartition n} {F : ℂ → ℂ}
    {c : ℂ} (h : IsExteriorWelding P F c) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (F '' P.leafPoints)ᶜ ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, q (F z) * (z * deriv F z) ^ 2 = 1 := by
  set D := (omitted F)ᶜ
  have hdense : Dense D := interior_eq_empty_iff_dense_compl.1 h.isGluedMap.interior_omitted
  have hext : ∀ w₀, IsExteriorWelding.HasNiceNear F w₀ →
      ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ (extendFrom D (diskQ F)) w ∧
        (w ∈ D → extendFrom D (diskQ F) w = diskQ F w) := by
    rintro w₀ ⟨g, hg⟩
    have heq : ∀ᶠ w in 𝓝 w₀, extendFrom D (diskQ F) w = g w ∧ (w ∈ D → g w = diskQ F w) := by
      filter_upwards [hg.eventually_nhds] with w hw
      refine ⟨extendFrom_eq (hdense w) ?_, hw.self_of_nhds.2⟩
      refine Tendsto.congr' ?_
        (hw.self_of_nhds.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [nhdsWithin_le_nhds hw, self_mem_nhdsWithin] with y hy hyD
      exact hy.2 hyD
    filter_upwards [hg, heq.eventually_nhds] with w hw hw'
    refine ⟨hw.1.congr_of_eventuallyEq (hw'.mono fun y hy ↦ hy.1), fun hwD ↦ ?_⟩
    rw [hw'.self_of_nhds.1, hw'.self_of_nhds.2 hwD]
  have hnice : ∀ w ∈ (F '' P.leafPoints)ᶜ, IsExteriorWelding.HasNiceNear F w := by
    intro w hw
    by_cases hwO : w ∈ omitted F
    · rw [← h.isGluedMap.image_sphere] at hwO
      obtain ⟨ζ, hζ, rfl⟩ := hwO
      rcases P.exists_eq_node_or_mem_arc (mem_sphere_zero_iff_norm.1 hζ) with
        ⟨j, rfl⟩ | ⟨k, θ, hθ, rfl⟩
      · exact h.hasNiceNear_node j hw
      · exact h.hasNiceNear_arc k hθ
    · obtain ⟨z, hz, rfl⟩ := not_not.1 hwO
      exact h.hasNiceNear_image hz
  refine ⟨extendFrom D (diskQ F), fun w hw ↦
    (hext w (hnice w hw)).self_of_nhds.1.differentiableWithinAt, fun z hz ↦ ?_⟩
  have hzD : F z ∈ D := IsExteriorWelding.notMem_omitted hz
  rw [(hext _ (h.hasNiceNear_image hz)).self_of_nhds.2 hzD, h.diskQ_apply hz]
  exact inv_mul_cancel₀ (pow_ne_zero 2
    (mul_ne_zero hz.2 (h.toIsExteriorMap.deriv_ne_zero hz)))

end PolyaTchebotarev
