/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Capacity.Problems
public import PolyaTchebotarev.Extremal.BoundaryExtension
public import PolyaTchebotarev.Extremal.LocalModel
public import PolyaTchebotarev.Extremal.Trajectories
public import PolyaTchebotarev.Final.Extremal

/-!
# Lemmas for Goluzin's theorem

Theorem 1.2 (Goluzin) of the paper of Ortega-Cerdà and Pridhnani (`IsGoluzinMap.goluzin`): the
conformal map `z ↦ G (1 / z)` of the exterior of the disc onto the complement of the extremal
continuum, its differential equation and the critical trajectories. A conformal map of the exterior
of the disc that tends to infinity is, in the variable `1 / z`, an exterior map
(`exists_isExteriorMap_comp_inv`).

The differential equation is proved for one conformal map and transferred to every other one: two
maps of the exterior of the disc onto the complement of `K` differ by a rotation.
-/

open Complex Metric Set Filter
open scoped Real Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The inversion maps the exterior of the closed disc into the punctured disc. -/
private lemma inv_mem_puncturedDisc {z : ℂ} (hz : 1 < ‖z‖) : z⁻¹ ∈ ball (0 : ℂ) 1 \ {0} :=
  ⟨by simpa using inv_lt_one_of_one_lt₀ hz, inv_ne_zero (norm_pos_iff.1 (one_pos.trans hz))⟩

/-- The inversion maps the punctured disc into the exterior of the closed disc. -/
private lemma one_lt_norm_inv {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1 \ {0}) : 1 < ‖u⁻¹‖ := by
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 hu.2)).2 (mem_ball_zero_iff.1 hu.1)

/-- An injective holomorphic function on the punctured disc that tends to infinity at the origin
has a simple pole there. -/
private lemma exists_hasSimplePole_of_tendsto {G : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ G (ball 0 1 \ {0})) (hGinj : InjOn G (ball 0 1 \ {0}))
    (hGt : Tendsto G (𝓝[≠] 0) (Bornology.cobounded ℂ)) : ∃ d, HasSimplePole G d := by
  -- `φ = 1 / G`, extended by `0` at the origin
  set φ : ℂ → ℂ := Function.update (fun u ↦ (G u)⁻¹) 0 0 with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφne : ∀ u ≠ (0 : ℂ), φ u = (G u)⁻¹ := fun u hu ↦ by rw [hφ, Function.update_of_ne hu]
  have hGne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), G u ≠ 0 := by
    have := hGt.eventually (Bornology.isBounded_singleton (x := (0 : ℂ))).compl
    exact this
  obtain ⟨r, hr, hr1, hrne⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ u ∈ ball (0 : ℂ) r, u ≠ 0 → G u ≠ 0 := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hGne
    exact ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun u hu hu0 ↦
      h ⟨ball_subset_ball (min_le_left _ _) hu, hu0⟩⟩
  have hsub : ball (0 : ℂ) r \ {0} ⊆ ball 0 1 \ {0} :=
    sdiff_subset_sdiff_left (ball_subset_ball hr1)
  have hφc : ContinuousAt φ 0 := by
    rw [continuousAt_iff_punctured_nhds, hφ0]
    refine (tendsto_inv₀_cobounded.comp hGt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hφne u hu).symm
  have hφd : DifferentiableOn ℂ φ (ball 0 r) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds _ hr)).1 ⟨?_, hφc⟩
    refine ((hGd.mono hsub).inv fun u hu ↦ hrne u hu.1 hu.2).congr fun u hu ↦ ?_
    exact hφne u hu.2
  have hφinj : InjOn φ (ball 0 r) := by
    intro x hx y hy hxy
    rcases eq_or_ne x 0 with hx0 | hx0 <;> rcases eq_or_ne y 0 with hy0 | hy0
    · rw [hx0, hy0]
    · rw [hx0, hφ0, hφne y hy0] at hxy
      exact absurd (inv_eq_zero.1 hxy.symm) (hrne y hy hy0)
    · rw [hy0, hφ0, hφne x hx0] at hxy
      exact absurd (inv_eq_zero.1 hxy) (hrne x hx hx0)
    · rw [hφne x hx0, hφne y hy0] at hxy
      exact hGinj (hsub ⟨hx, hx0⟩) (hsub ⟨hy, hy0⟩) (inv_injective hxy)
  have hφ' : deriv φ 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφd isOpen_ball hφinj (mem_ball_self hr)
  set d := (deriv φ 0)⁻¹
  have hd0 : d ≠ 0 := inv_ne_zero hφ'
  have hlim : Tendsto (fun u ↦ u * G u) (𝓝[≠] 0) (𝓝 d) := by
    have h1 := (hφd.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt.tendsto_slope
    refine (h1.inv₀ hφ').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field, hφ0, sub_zero, sub_zero, hφne u hu, inv_div, div_inv_eq_mul]
  -- the regular part
  set k : ℂ → ℂ := fun u ↦ G u - d / u with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1 \ {0}) :=
    hGd.sub ((differentiableOn_const d).div differentiableOn_id fun u hu ↦ hu.2)
  have ho : (fun u ↦ k u - k 0) =o[𝓝[≠] 0] fun u ↦ (u - 0)⁻¹ := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu h
      rw [sub_zero, inv_eq_zero] at h
      exact absurd h hu
    have h1 : Tendsto (fun u ↦ u * G u - d - u * k 0) (𝓝[≠] 0) (𝓝 (d - d - 0 * k 0)) :=
      (hlim.sub_const d).sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (k 0))
    rw [sub_self, zero_mul, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    simp only [hk, sub_zero, div_inv_eq_mul]
    field_simp
  have hH := Complex.differentiableOn_update_limUnder_of_isLittleO
    (ball_mem_nhds (0 : ℂ) one_pos) hkd ho
  refine ⟨d, hd0, _, hH, fun u hu ↦ ?_⟩
  rw [Function.update_of_ne hu.2]
  simp only [hk]
  ring

/-- A conformal map of the exterior of the disc that tends to infinity has, in the variable `1 / z`,
a simple pole at the origin. -/
theorem exists_isExteriorMap_comp_inv {K : Set ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z | 1 < ‖z‖}) (hb : BijOn g {z | 1 < ‖z‖} Kᶜ)
    (ht : Tendsto g (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) :
    ∃ d, IsExteriorMap (fun u ↦ g u⁻¹) d ∧ omitted (fun u ↦ g u⁻¹) = K := by
  set G : ℂ → ℂ := fun u ↦ g u⁻¹ with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1 \ {0}) :=
    hg.comp (fun u hu ↦ (differentiableAt_inv hu.2).differentiableWithinAt)
      fun u hu ↦ one_lt_norm_inv hu
  have hGinj : InjOn G (ball 0 1 \ {0}) := fun x hx y hy hxy ↦
    inv_injective (hb.injOn (one_lt_norm_inv hx) (one_lt_norm_inv hy) hxy)
  have himg : G '' (ball 0 1 \ {0}) = Kᶜ := by
    rw [← hb.image_eq]
    apply Subset.antisymm
    · rintro w ⟨u, hu, rfl⟩
      exact ⟨u⁻¹, one_lt_norm_inv hu, rfl⟩
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨z⁻¹, inv_mem_puncturedDisc hz, by simp [hG]⟩
  have hom : omitted G = K := by rw [omitted, himg, compl_compl]
  have hGt : Tendsto G (𝓝[≠] 0) (Bornology.cobounded ℂ) := ht.comp tendsto_inv₀_nhdsNE_zero
  obtain ⟨d, hd⟩ := exists_hasSimplePole_of_tendsto hGd hGinj hGt
  exact ⟨d, ⟨hd, hGinj⟩, hom⟩

/-- The differential equation for every conformal map of the exterior of the disc onto the
complement of `omitted G`. -/
theorem IsGoluzinMap.ode_of_bijOn {E : Finset ℂ} {p : Polynomial ℂ} {G : ℂ → ℂ} {c : ℂ}
    {K : Set ℂ} (hG : IsGoluzinMap E p G c) (hO : omitted G = K) {g : ℂ → ℂ}
    (h1 : DifferentiableOn ℂ g {z | 1 < ‖z‖}) (h2 : BijOn g {z | 1 < ‖z‖} Kᶜ)
    (h3 : Tendsto g (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {z : ℂ} (hz : 1 < ‖z‖) :
    (z * deriv g z) ^ 2 * p.eval (g z) = ∏ a ∈ E, (g z - a) := by
  obtain ⟨d, hd, hdO⟩ := exists_isExteriorMap_comp_inv h1 h2 h3
  obtain ⟨u, hu, hgu⟩ := hG.toIsExteriorMap.exists_rotation hd (hdO.trans hO.symm)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hev : g =ᶠ[𝓝 z] fun y ↦ G (u * y⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show z ∈ {y : ℂ | (1 : ℝ) < ‖y‖} from hz)] with y hy
    simpa using hgu _ (inv_mem_puncturedDisc hy)
  have hm : u * z⁻¹ ∈ ball (0 : ℂ) 1 \ {0} := by
    have h := inv_mem_puncturedDisc hz
    exact ⟨by simpa [hu] using h.1, mul_ne_zero (by rintro rfl; simp at hu) h.2⟩
  have hdG := (hG.toIsExteriorMap.differentiableOn.differentiableAt
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hm)).hasDerivAt
  have hder : HasDerivAt (fun y ↦ G (u * y⁻¹)) (deriv G (u * z⁻¹) * (u * -(z ^ 2)⁻¹)) z :=
    HasDerivAt.comp z hdG ((hasDerivAt_inv hz0).const_mul u)
  rw [hev.deriv_eq.trans hder.deriv, hev.eq_of_nhds, hG.ode _ hm]
  have h : z * (deriv G (u * z⁻¹) * (u * -(z ^ 2)⁻¹)) = -(u * z⁻¹ * deriv G (u * z⁻¹)) := by
    field_simp
  rw [h]
  ring

/-- The map `z ↦ G (1 / z)` is a conformal map of the exterior of the disc onto the complement of
`K`, continuous up to the circle, which it maps onto `K`. -/
private lemma IsGoluzinMap.exists_exterior_conformal {E : Finset ℂ} {p : Polynomial ℂ}
    {G : ℂ → ℂ} {c : ℂ} {K : Set ℂ} (hG : IsGoluzinMap E p G c)
    (hcont : ContinuousOn G (closedBall 0 1 \ {0})) (hO : omitted G = K) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z | 1 < ‖z‖} ∧ BijOn g {z | 1 < ‖z‖} Kᶜ ∧
      Tendsto g (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) ∧ ContinuousOn g {z | 1 ≤ ‖z‖} ∧
      g '' sphere 0 1 = K ∧ ∀ z, g z = G z⁻¹ := by
  have hsp := hG.image_sphere hcont
  refine ⟨fun z ↦ G z⁻¹, ?_, ?_, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · exact hG.toIsExteriorMap.differentiableOn.comp
      (fun z hz ↦ (differentiableAt_inv (norm_pos_iff.1 (one_pos.trans hz))).differentiableWithinAt)
      fun z hz ↦ inv_mem_puncturedDisc hz
  · refine ⟨fun z hz h ↦ ?_, fun x hx y hy hxy ↦ inv_injective
      (hG.injOn (inv_mem_puncturedDisc hx) (inv_mem_puncturedDisc hy) hxy), fun w hw ↦ ?_⟩
    · rw [← hO] at h
      exact h ⟨_, inv_mem_puncturedDisc hz, rfl⟩
    · rw [← hO] at hw
      obtain ⟨u, hu, rfl⟩ := not_not.1 hw
      exact ⟨u⁻¹, one_lt_norm_inv hu, by simp⟩
  · exact hG.toIsExteriorMap.tendsto_zero.comp tendsto_inv₀_cobounded'
  · have h1 : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, z ≠ 0 := by
      rintro z hz rfl
      rw [mem_ofPred_eq, norm_zero] at hz
      exact not_le_of_gt one_pos hz
    refine hcont.comp (fun z hz ↦ (continuousAt_inv₀ (h1 z hz)).continuousWithinAt)
      fun z hz ↦ ⟨?_, inv_ne_zero (h1 z hz)⟩
    simpa using inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ ‖z‖ from hz)
  · rw [← hO, ← hsp]
    apply Subset.antisymm
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨z⁻¹, by simpa using hz, rfl⟩
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨z⁻¹, by simpa using hz, by simp⟩

/-- A root `b` of Goluzin's polynomial outside `E` lies in `K` and has `multiplicity + 2`
preimages on the circle. -/
private lemma IsGoluzinMap.root_mem_and_ncard {E : Finset ℂ} {p : Polynomial ℂ} {G : ℂ → ℂ}
    {c : ℂ} (hG : IsGoluzinMap E p G c) (hcont : ContinuousOn G (closedBall 0 1 \ {0})) {b : ℂ}
    (hb : b ∈ p.roots) (hbE : b ∉ E) :
    b ∈ omitted G ∧ {ζ ∈ sphere (0 : ℂ) 1 | G ζ⁻¹ = b}.ncard = p.roots.count b + 2 := by
  have hr : p.IsRoot b := Polynomial.isRoot_of_mem_roots hb
  have hbO : b ∈ omitted G := by
    rintro ⟨z, hz, rfl⟩
    have h := hG.ode z hz
    rw [hr.eq_zero, zero_mul, Finset.prod_eq_zero_iff] at h
    obtain ⟨a, ha, h⟩ := h
    exact hbE (sub_eq_zero.1 h ▸ ha)
  refine ⟨hbO, ?_⟩
  have h := hG.ncard_preimage hcont hbO
  simp only [localOrder, ite_eq_right hbE, Nat.sub_zero] at h
  rw [Polynomial.count_roots, ← h, ← ncard_image_of_injective _ (inv_injective (G := ℂ))]
  congr 1
  ext z
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa using h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨z⁻¹, ⟨by simpa using h1, by simpa using h2⟩, by simp⟩

/-- **Theorem 1.2** for the exterior map `G` of the extremal continuum, with continuous boundary
values: the map `z ↦ G (1 / z)`, the differential equation and the trajectories. -/
theorem IsGoluzinMap.goluzin {E : Finset ℂ} {p : Polynomial ℂ} {G : ℂ → ℂ} {c : ℂ} {K : Set ℂ}
    (hG : IsGoluzinMap E p G c) (hcont : ContinuousOn G (closedBall 0 1 \ {0}))
    (hO : omitted G = K) :
    ∃ B : Multiset ℂ, B.card = E.card - 2 ∧
      (∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z | 1 < ‖z‖} ∧ BijOn g {z | 1 < ‖z‖} Kᶜ ∧
        Tendsto g (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) ∧ ContinuousOn g {z | 1 ≤ ‖z‖} ∧
        g '' sphere 0 1 = K ∧
        ∀ b ∈ B, b ∉ E → b ∈ K ∧ {ζ ∈ sphere (0 : ℂ) 1 | g ζ = b}.ncard = B.count b + 2) ∧
      (∀ g : ℂ → ℂ, DifferentiableOn ℂ g {z | 1 < ‖z‖} → BijOn g {z | 1 < ‖z‖} Kᶜ →
        Tendsto g (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) →
        ∀ z, 1 < ‖z‖ →
          (z * deriv g z) ^ 2 * (B.map fun b ↦ g z - b).prod = ∏ a ∈ E, (g z - a)) ∧
      K = ⋃ γ ∈ {γ | IsCriticalTrajectory E B γ}, closure (γ '' Ioo 0 1) := by
  have hprod : (p.roots.map fun b ↦ Polynomial.X - Polynomial.C b).prod = p :=
    ((IsAlgClosed.splits p).eq_prod_roots_of_monic hG.monic).symm
  have hG' : IsGoluzinMap E (p.roots.map fun b ↦ Polynomial.X - Polynomial.C b).prod G c := by
    rwa [hprod]
  have hev : ∀ w, p.eval w = (p.roots.map fun b ↦ w - b).prod := by
    intro w
    conv_lhs => rw [← hprod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  obtain ⟨g, hgd, hgb, hgt, hgc, hgs, hgG⟩ := hG.exists_exterior_conformal hcont hO
  refine ⟨p.roots, ?_, ⟨g, hgd, hgb, hgt, hgc, hgs, fun b hb hbE ↦ ?_⟩, ?_, ?_⟩
  · rw [← hG.natDegree, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  · obtain ⟨hbO, hn⟩ := hG.root_mem_and_ncard hcont hb hbE
    exact ⟨hO ▸ hbO, by simpa only [hgG] using hn⟩
  · intro g h1 h2 h3 z hz
    rw [← hev]
    exact hG.ode_of_bijOn hO h1 h2 h3 hz
  · rw [← hO]
    exact hG'.omitted_eq_iUnion hcont

end PolyaTchebotarev
