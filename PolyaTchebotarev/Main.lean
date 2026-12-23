/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Applications.ExitTime
public import PolyaTchebotarev.Applications.Lifetime
public import PolyaTchebotarev.Applications.SixPoints
public import PolyaTchebotarev.Applications.TestFunction
public import PolyaTchebotarev.Extremal.Continuity
public import PolyaTchebotarev.Extremal.Equation
public import PolyaTchebotarev.Extremal.Trajectories
public import PolyaTchebotarev.Final.Capacity
public import PolyaTchebotarev.Final.Applications
public import PolyaTchebotarev.Final.Systems
public import PolyaTchebotarev.Final.Equations
public import PolyaTchebotarev.Final.Goluzin
public import PolyaTchebotarev.Final.Extremal
public import PolyaTchebotarev.Final.Welding

/-!
# The Pólya–Tchebotaröv problem: main theorems
-/

open Complex Metric Set Filter MeasureTheory Polynomial
open scoped Real Topology ENNReal NNReal

@[expose] public noncomputable section

namespace PolyaTchebotarev

variable {n : ℕ}

/-! ## Theorem 2.3: conformal welding of a properly nested partition -/

/-- **Theorem 2.3, existence.** For every properly nested partition `P` of the circle, with
involution `τ`, and every cut point, there is a conformal map `f` of the disc onto `ℂ \ Γ`,
continuous up to the boundary in the Riemann sphere, with `f = f ∘ τ` on the circle, which sends the
cut point to infinity. Here `Γ` is the image of the circle, and the image of each pair of intervals
is one simple analytic arc. -/
theorem exists_welding (P : NestedPartition n) (k₀ : Fin (2 * n)) :
    ∃ f fb, IsWelding P f fb ∧ f 0 = 0 ∧ fb (P.node k₀) = OnePoint.infty ∧
      (f '' ball 0 1)ᶜ = {w : ℂ | ∃ ζ ∈ sphere (0 : ℂ) 1, fb ζ = (w : OnePoint ℂ)} ∧
      HasAnalyticArcs P fb := by
  obtain ⟨F, hF⟩ := exists_isGluedMap P
  have hFw := IsGluedMap.isExteriorWelding hF
  have hn : P.node k₀ ∈ sphere (0 : ℂ) 1 := by simp [NestedPartition.node, norm_cis]
  have hb : F (P.node k₀) ∈ omitted F := by
    rw [← IsGluedMap.image_sphere hF]; exact ⟨_, hn, rfl⟩
  obtain ⟨f, fb, hw, hf0, -, -, hfb⟩ := hFw.exists_isWelding hb
  have hinf : fb (P.node k₀) = OnePoint.infty := (hfb _ hn).1 rfl
  exact ⟨f, fb, hw, hf0, hinf, hw.compl_image.1.trans hw.compl_image.2,
    hw.hasAnalyticArcs ⟨k₀, hinf⟩⟩

/-- **Theorem 2.3, uniqueness.** Two such maps that send the same cut point to infinity differ by an
automorphism `w ↦ a w + b` of the plane. -/
theorem welding_unique (P : NestedPartition n) (k₀ : Fin (2 * n)) {f g : ℂ → ℂ}
    {fb gb : ℂ → OnePoint ℂ} (hf : IsWelding P f fb) (hg : IsWelding P g gb)
    (hfk : fb (P.node k₀) = OnePoint.infty) (hgk : gb (P.node k₀) = OnePoint.infty) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = a * f z + b := by
  exact hf.exists_affine hg hfk hgk

/-- The normalization at infinity is necessary in Theorem 2.3: for the partition of the circle in
two half circles there are two maps that are not related by an automorphism of the plane. -/
theorem exists_welding_not_affine :
    ∃ (P : NestedPartition 1) (f g : ℂ → ℂ) (fb gb : ℂ → OnePoint ℂ),
      IsWelding P f fb ∧ IsWelding P g gb ∧
      ¬ ∃ a b : ℂ, ∀ z ∈ ball (0 : ℂ) 1, g z = a * f z + b := by
  refine ⟨halfPartition, _, _, _, _, isWelding_halfPartition (s := 1) (one_mul 1),
    isWelding_halfPartition (s := -1) (by ring), ?_⟩
  rintro ⟨a, b, h⟩
  have h0 := h 0 (mem_ball_self one_pos)
  have h1 := h (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  have h2 := h (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  have hb : b = 0 := by simpa using h0.symm
  rw [hb] at h1 h2
  norm_num at h1 h2
  have : (9 : ℂ) = 1 / 9 := by linear_combination (9 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h1
  norm_num at this

/-! ## Section 1: the two problems and the theorems of Laurentiev and Goluzin -/

/-- The logarithmic capacity of a continuum with more than one point is its conformal radius: let
`Ω` be the unbounded component of the complement; there is a unique conformal map `f` of `Ω` onto
`{|w| > R}`, for a unique `R > 0`, with `f z = z + c₀ + o(1)` at infinity, and `R = cap K`. -/
theorem logCapacity_eq_conformalRadius {K : Set ℂ} (hK : IsContinuum K) (hn : K.Nontrivial)
    {Ω : Set ℂ} (hΩ : Ω = {z | ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)}) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ BijOn f Ω {w | logCapacity K < ‖w‖} ∧
      ∃ c₀, Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀)) ∧ 0 < logCapacity K ∧
    ∀ (f g : ℂ → ℂ) (R S : ℝ) (c₀ c₁ : ℂ), DifferentiableOn ℂ f Ω → BijOn f Ω {w | R < ‖w‖} →
      DifferentiableOn ℂ g Ω → BijOn g Ω {w | S < ‖w‖} → 0 < R → 0 < S →
      Tendsto (fun z ↦ f z - z) (Bornology.cobounded ℂ) (𝓝 c₀) →
      Tendsto (fun z ↦ g z - z) (Bornology.cobounded ℂ) (𝓝 c₁) → R = S ∧ EqOn f g Ω := by
  exact logCapacity_eq_conformalRadius_component hK hn hΩ

/-- **Equivalence of Problems 1 and 2.** `f` is a solution of Problem 2 for a nonempty set `E` if
and only if the complement of the image of `1 / f` is a solution of Problem 1 for
`{0} ∪ {1/a : a ∈ E}`; and the capacity of this complement is `1 / |f' 0|`. -/
theorem isExtremalMap_iff_isExtremalContinuum {E : Set ℂ} (hne : E.Nonempty)
    {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    (IsExtremalMap E f ↔
      IsExtremalContinuum (insert 0 (Inv.inv '' E)) (omitted fun z ↦ (f z)⁻¹)) ∧
    logCapacity (omitted fun z ↦ (f z)⁻¹) = ‖deriv f 0‖⁻¹ := by
  refine ⟨isExtremalMap_iff_aux hne hf, ?_⟩
  rw [hf.isExteriorMap_inv.1.logCapacity_omitted, norm_inv]

/-- **Problem 1 has exactly one solution.** -/
theorem existsUnique_isExtremalContinuum {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty) :
    ∃! K, IsExtremalContinuum E K := by
  obtain ⟨K, hK⟩ := exists_isExtremalContinuum hE hne
  exact ⟨K, hK, fun L hL ↦ IsExtremalContinuum.unique hE hne hL hK⟩

/-- **Theorem 1.1 (Laurentiev), existence.** -/
theorem exists_isExtremalMap {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty) (h0 : (0 : ℂ) ∉ E) :
    ∃ f, IsExtremalMap E f := by
  exact exists_isExtremalMap_aux hE hne h0

/-- **Theorem 1.1 (Laurentiev), uniqueness.** The extremal map is unique up to a rotation of the
disc; in particular the extremal domain is unique. -/
theorem isExtremalMap_unique {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    {f g : ℂ → ℂ} (hf : IsExtremalMap E f) (hg : IsExtremalMap E g) :
    (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = f (u * z)) ∧
      g '' ball 0 1 = f '' ball 0 1 := by
  obtain ⟨u, hu, h⟩ := hf.exists_rotation hE hne hg
  exact ⟨⟨u, hu, h⟩, image_ball_of_rotation hu h⟩

/-- **Theorem 1.1 (Laurentiev), structure of the extremal domain.** Let `f` be an extremal map and
`Ω` its image. Then `f` is the welding map of a properly nested partition `P`; that is, `f` extends
continuously to the circle, and the arcs of the boundary are harmonically symmetric (3). Each point
of the plane is in `Ω` or in `Γ = ∂Ω`, which is the image of the circle (1). The boundary consists
of the finitely many analytic arcs of the pairs of intervals. The points of `E` and infinity are
among the images of the cut points; each of the other images is the common end of at least three
arcs, and the free ends of the arcs are in `E ∪ {∞}` (2). -/
theorem IsExtremalMap.structure {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    {f : ℂ → ℂ} (hf : IsExtremalMap E f) :
    ∃ (n : ℕ) (P : NestedPartition n) (fb : ℂ → OnePoint ℂ), IsWelding P f fb ∧
      (f '' ball 0 1)ᶜ = frontier (f '' ball 0 1) ∧
      frontier (f '' ball 0 1) = {w : ℂ | ∃ ζ ∈ sphere (0 : ℂ) 1, fb ζ = (w : OnePoint ℂ)} ∧
      HasAnalyticArcs P fb ∧
      (∃ j, fb (P.node j) = OnePoint.infty) ∧
      (∀ a ∈ E, ∃ j, fb (P.node j) = (a : OnePoint ℂ)) ∧
      (∀ j, fb (P.node j) = OnePoint.infty ∨ (∃ a ∈ E, fb (P.node j) = (a : OnePoint ℂ)) ∨
        3 ≤ {i | fb (P.node i) = fb (P.node j)}.ncard) ∧
      ∀ ζ ∈ P.leafPoints, fb ζ = OnePoint.infty ∨ ∃ a ∈ E, fb ζ = (a : OnePoint ℂ) := by
  obtain ⟨n, P, fb, hw, hinf, hrest⟩ := hf.exists_isWelding hE hne
  exact ⟨n, P, fb, hw, hw.compl_image.1, hw.compl_image.2, hw.hasAnalyticArcs hinf, hinf, hrest⟩

/-- **Theorem 1.1 (Laurentiev), characterization.** A competitor `f` is extremal if and only if it
is the welding map of a properly nested partition whose leaves are sent to points of `E` or to
infinity. -/
theorem isExtremalMap_iff_isWelding {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
    IsExtremalMap E f ↔ ∃ (n : ℕ) (P : NestedPartition n) (fb : ℂ → OnePoint ℂ),
      IsWelding P f fb ∧
        ∀ ζ ∈ P.leafPoints, fb ζ = OnePoint.infty ∨ ∃ a ∈ E, fb ζ = (a : OnePoint ℂ) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, hw, hl⟩ ↦ hw.isExtremalMap_of_leafPoints hne hf hl⟩
  obtain ⟨n, P, fb, hw, -, -, -, hl⟩ := h.exists_isWelding hE hne
  exact ⟨n, P, fb, hw, hl⟩

/-- **Remark 2.4.** The welding map of every properly nested partition is a solution of Problem 2,
for the set of the finite images of the leaves. (By Theorem 1.1 all the solutions are of this form.)
-/
theorem IsWelding.isExtremalMap {P : NestedPartition n} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb) (h0 : f 0 = 0) :
    IsExtremalMap {a : ℂ | ∃ ζ ∈ P.leafPoints, fb ζ = (a : OnePoint ℂ)} f := by
  exact h.isExtremalMap_leafValues h0

/-- **Remark 2.4, uniqueness of the partition.** The involution of the circle is determined by the
map: two partitions with the same welding map have the same involution, at the points that are not
cut points of either of them. -/
theorem IsWelding.refl_unique {m : ℕ} {P : NestedPartition n} {Q : NestedPartition m} {f : ℂ → ℂ}
    {fb gb : ℂ → OnePoint ℂ} (hP : IsWelding P f fb) (hQ : IsWelding Q f gb) (j : Fin (2 * n))
    (k : Fin (2 * m)) {θ φ : ℝ} (hθ : θ ∈ P.arc j) (hφ : φ ∈ Q.arc k) (h : cis θ = cis φ) :
    cis (P.refl j θ) = cis (Q.refl k φ) := by
  exact hP.cis_refl_eq hQ hθ hφ h

/-- **Theorem 1.2 (Goluzin).** Let `K` be the extremal continuum of Problem 1 for the `m ≥ 2` points
of `E`. There are `m - 2` numbers `b` such that:
* every conformal map `g` of the exterior of the unit disc onto the complement of `K`, with `g ∞ =
  ∞`, satisfies the differential equation `(z g')² ∏ (g - b) = ∏ (g - a)`;
* `K` is the union of the closures of the critical trajectories of `-∏ (z - b) / ∏ (z - a) dz²`;
* one of these maps `g` extends continuously to the closed exterior, with `g (circle) = K`; and if a
  point `b` which is not in `E` is repeated `k` times, then `b ∈ K` and `g` sends exactly `k + 2`
  points of the circle to `b`: this is the number of arcs of `K` that end at `b` (Remark 1.3). -/
theorem goluzin (E : Finset ℂ) (hE : 2 ≤ E.card) {K : Set ℂ} (hK : IsExtremalContinuum E K) :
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
  obtain ⟨F, c, -, hF, hFK, -⟩ := hK.exists_isExteriorMap
    (Finset.one_lt_card_iff_nontrivial.1 hE)
  obtain ⟨p, hp, hKO⟩ := hK.exists_isGoluzinMap hE hF hFK
  obtain ⟨G, hGF, hcont⟩ := hp.exists_continuousOn
  exact (hp.congr hGF).goluzin hcont ((omitted_congr hGF).trans hKO.symm)

/-! ## Section 4: the differential equation and the systems of equations -/

/-- **Equations (4.1) and (4.3).** The extremal map of Problem 2 for `n ≥ 1` points satisfies
`(z f' / f)² ∏ (f - b) = C ∏ (f - a)`, with `C = ∏ (-b) / ∏ (-a)`, and along a radius, for
`z t = f (t e^{iγ})`, `z'² t² ∏ (z - b) = C z² ∏ (z - a)`. The number of the parameters `b` is `n`
minus the number of points of the circle that are sent to infinity (at least one, and finitely
many): it is `n - 1`, as in the paper, if infinity is a free end of the boundary. -/
theorem IsExtremalMap.differentialEquation (E : Finset ℂ) (hne : E.Nonempty) {f : ℂ → ℂ}
    (hf : IsExtremalMap E f) :
    ∃ B : Multiset ℂ, (0 : ℂ) ∉ B ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
        (z * deriv f z / f z) ^ 2 * (B.map fun b ↦ f z - b).prod =
          (B.map fun b ↦ -b).prod / (∏ a ∈ E, -a) * ∏ a ∈ E, (f z - a)) ∧
      (∀ γ : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv (fun s : ℝ ↦ f (s * cis γ)) t ^ 2 * t ^ 2 *
            (B.map fun b ↦ f (t * cis γ) - b).prod =
          (B.map fun b ↦ -b).prod / (∏ a ∈ E, -a) * f (t * cis γ) ^ 2 *
            ∏ a ∈ E, (f (t * cis γ) - a)) ∧
      ∃ fb : ℂ → OnePoint ℂ, ContinuousOn fb (closedBall 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ)) ∧
        B.card < E.card ∧
          B.card + {ζ ∈ sphere (0 : ℂ) 1 | fb ζ = OnePoint.infty}.ncard = E.card := by
  obtain ⟨n, P, fb, hw, -⟩ := hf.structure E.finite_toSet hne
  obtain ⟨B, hB0, heq, hcount⟩ := exists_differentialEquation hne hf.toIsAdmissibleMap hw
    ((isExtremalMap_iff_isExtremalContinuum hne hf.toIsAdmissibleMap).1.1 hf)
  exact ⟨B, hB0, heq,
    fun γ t ht ↦ radial_equation hf.differentiableOn hf.injOn hf.map_zero heq γ ht,
    fb, hw.continuousOn, hw.eq_coe, hcount⟩

/-- **Section 4.1.** Once the derivative at the origin is fixed, the differential equation (4.1) has
only one analytic solution with `f 0 = 0` (the equation is written without denominators). -/
theorem eqOn_of_differentialEquation {A B : Multiset ℂ} (hA : (0 : ℂ) ∉ A) (hB : (0 : ℂ) ∉ B)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hd : deriv f 0 = deriv g 0) (hd0 : deriv f 0 ≠ 0)
    (hfe : ∀ z ∈ ball (0 : ℂ) 1, (z * deriv f z) ^ 2 * (B.map fun b ↦ f z - b).prod *
      (A.map fun a ↦ -a).prod = (B.map fun b ↦ -b).prod * f z ^ 2 * (A.map fun a ↦ f z - a).prod)
    (hge : ∀ z ∈ ball (0 : ℂ) 1, (z * deriv g z) ^ 2 * (B.map fun b ↦ g z - b).prod *
      (A.map fun a ↦ -a).prod = (B.map fun b ↦ -b).prod * g z ^ 2 * (A.map fun a ↦ g z - a).prod) :
    EqOn f g (ball 0 1) := by
  exact eqOn_of_differentialEquation_aux hA hB hf hg hf0 hg0 hd hd0 hfe hge

/-- **The system of Section 4.1** (three points). For the partition of Figure 4, with cut points
`0 < β₁ < α₁ < β₂ < α₂ < β₃ < 2π`. -/
theorem threePoint_system {P : NestedPartition 3} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb) (hpair : P.pair = ![5, 2, 1, 4, 3, 0]) (h0 : P.cut 0 = 0) :
    P.cut 5 = 2 * π - P.cut 1 ∧ P.cut 2 = (P.cut 1 + P.cut 3) / 2 ∧
      P.cut 4 = (P.cut 3 + P.cut 5) / 2 ∧
      fb (cis (P.cut 1)) = fb (cis (P.cut 3)) ∧ fb (cis (P.cut 3)) = fb (cis (P.cut 5)) ∧
      fb (cis (P.cut 1 / 2)) = fb (cis (-(P.cut 1 / 2))) ∧
      fb (cis ((P.cut 2 + P.cut 1) / 2)) = fb (cis ((P.cut 2 + P.cut 3) / 2)) ∧
      fb (cis ((P.cut 4 + P.cut 3) / 2)) = fb (cis ((P.cut 4 + P.cut 5) / 2)) := by
  have hm : Monotone P.cut := P.strictMono_cut.monotone
  have hp : ∀ k j, ![5, 2, 1, 4, 3, 0] k = j → P.pair k = j := fun k j e ↦ by rw [hpair]; exact e
  have l0 : P.cut 6 - P.cut 5 = P.cut 1 - P.cut 0 :=
    P.length_index 0 5 (hp _ _ rfl) 0 1 5 6 rfl rfl rfl rfl
  have l1 : P.cut 3 - P.cut 2 = P.cut 2 - P.cut 1 :=
    P.length_index 1 2 (hp _ _ rfl) 1 2 2 3 rfl rfl rfl rfl
  have l3 : P.cut 5 - P.cut 4 = P.cut 4 - P.cut 3 :=
    P.length_index 3 4 (hp _ _ rfl) 3 4 4 5 rfl rfl rfl rfl
  have h6 : P.cut 6 = P.cut 0 + 2 * π := P.cut_last
  have m01 : P.cut 0 ≤ P.cut 1 := hm (by decide)
  have m12 : P.cut 1 ≤ P.cut 2 := hm (by decide)
  have m34 : P.cut 3 ≤ P.cut 4 := hm (by decide)
  have g := h.glue_index
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact g 1 2 (hp _ _ rfl) 1 2 3 rfl rfl rfl ⟨le_rfl, m12⟩ rfl
  · exact g 3 4 (hp _ _ rfl) 3 4 5 rfl rfl rfl ⟨le_rfl, m34⟩ rfl
  · rw [← cis_add_two_pi (-(P.cut 1 / 2))]
    exact g 0 5 (hp _ _ rfl) 0 1 6 rfl rfl rfl
      ⟨by linarith, by linarith⟩ (by linarith)
  · exact g 1 2 (hp _ _ rfl) 1 2 3 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact g 3 4 (hp _ _ rfl) 3 4 5 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)

/-- The extremal map of a set which is symmetric with respect to the real axis is symmetric, if
`f' 0 > 0`; in particular it is real on the real axis. -/
theorem IsExtremalMap.symmetric {E : Set ℂ} (hE : E.Finite) (hne : E.Nonempty)
    (hsymm : ∀ a ∈ E, starRingEnd ℂ a ∈ E) {f : ℂ → ℂ} (hf : IsExtremalMap E f)
    (hpos : ∃ r : ℝ, 0 < r ∧ deriv f 0 = r) :
    ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  obtain ⟨r, -, hd⟩ := hpos
  obtain ⟨hg, hgd⟩ := hf.toIsAdmissibleMap.conj_conj hsymm
  rw [hd, Complex.conj_ofReal] at hgd
  have hext : IsExtremalMap E (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) :=
    ⟨hg, fun k hk ↦ by rw [hgd, ← hd]; exact hf.norm_deriv_le k hk⟩
  obtain ⟨⟨u, -, hu⟩, -⟩ := isExtremalMap_unique hE hne hf hext
  have hu1 : u = 1 := by
    have h1 : (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) =ᶠ[𝓝 0] fun z ↦ f (u * z) :=
      eventually_of_mem (ball_mem_nhds 0 one_pos) hu
    have h2 := h1.deriv_eq
    rw [hgd, deriv_comp_mul_left, mul_zero, hd, smul_eq_mul] at h2
    have hr0 : (r : ℂ) ≠ 0 := by
      rw [← hd]
      exact hf.toIsAdmissibleMap.isExteriorMap_inv.1.hasSimplePole.1 ∘ by simp +contextual
    exact mul_right_cancel₀ hr0 (by rw [← h2, one_mul])
  intro z hz
  have h := congrArg (starRingEnd ℂ) (hu z hz)
  rw [hu1, one_mul] at h
  simpa using h

/-- **The system of Section 4.2, first configuration** (six points with symmetry). The cut points
are `0, β₁¹, α₁, β₂¹, β₁², α₂, β₂², α₃, β₃², α₄, β₄², β₃¹, α₅, β₄¹, 2π`. Hypotheses: `f(1) = ∞`, and
the partition and the map are symmetric with respect to the real axis. -/
theorem sixPoint_system_one {P : NestedPartition 7} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb)
    (hpair : P.pair = ![13, 2, 1, 10, 5, 4, 7, 6, 9, 8, 3, 12, 11, 0])
    (h0 : P.cut 0 = 0) (hinf : fb 1 = OnePoint.infty) (hcut : ∀ i, P.cut i.rev = 2 * π - P.cut i)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    P.cut 7 = π ∧
      (∃ b₁ b₂ : ℝ, (∀ i ∈ ({1, 3, 11, 13} : Set (Fin 15)), fb (cis (P.cut i)) = (b₁ : ℂ)) ∧
        ∀ i ∈ ({4, 6, 8, 10} : Set (Fin 15)), fb (cis (P.cut i)) = (b₂ : ℂ)) ∧
      (∃ x : ℝ, fb (cis (P.cut 1 / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 2 + P.cut 1) / 2)) = fb (cis ((P.cut 2 + P.cut 3) / 2)) ∧
      (∃ x : ℝ, fb (cis ((P.cut 3 + P.cut 4) / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 5 + P.cut 4) / 2)) = fb (cis ((P.cut 5 + P.cut 6) / 2)) ∧
      (∃ x : ℝ, fb (cis ((P.cut 7 + P.cut 6) / 2)) = (x : ℂ)) := by
  have hm : StrictMono P.cut := P.strictMono_cut
  have hp : ∀ k j, ![13, 2, 1, 10, 5, 4, 7, 6, 9, 8, 3, 12, 11, 0] k = j → P.pair k = j :=
    fun k j e ↦ by rw [hpair]; exact e
  have l1 : P.cut 3 - P.cut 2 = P.cut 2 - P.cut 1 :=
    P.length_index 1 2 (hp _ _ rfl) 1 2 2 3 rfl rfl rfl rfl
  have l4 : P.cut 6 - P.cut 5 = P.cut 5 - P.cut 4 :=
    P.length_index 4 5 (hp _ _ rfl) 4 5 5 6 rfl rfl rfl rfl
  have h14 : P.cut 14 = P.cut 0 + 2 * π := P.cut_last
  have r1 : P.cut 13 = 2 * π - P.cut 1 := hcut 1
  have r3 : P.cut 11 = 2 * π - P.cut 3 := hcut 3
  have r4 : P.cut 10 = 2 * π - P.cut 4 := hcut 4
  have r6 : P.cut 8 = 2 * π - P.cut 6 := hcut 6
  have r7 : P.cut 7 = 2 * π - P.cut 7 := hcut 7
  have m01 : P.cut 0 < P.cut 1 := hm (by decide)
  have m12 : P.cut 1 < P.cut 2 := hm (by decide)
  have m34 : P.cut 3 < P.cut 4 := hm (by decide)
  have m45 : P.cut 4 < P.cut 5 := hm (by decide)
  have m67 : P.cut 6 < P.cut 7 := hm (by decide)
  have m89 : P.cut 8 < P.cut 9 := hm (by decide)
  have h7 : P.cut 7 = π := by linarith
  have fin : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) ≠ OnePoint.infty := fun θ hθ ↦
    h.ne_infty h0 hinf 0 rfl (by rw [hp 0 13 rfl]; rfl) hθ
  have g := h.glue_index
  have real : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) = fb (cis (2 * π - θ)) →
      ∃ x : ℝ, fb (cis θ) = (x : ℂ) := fun θ hθ ↦ h.exists_eq_real hsymm (fin θ hθ)
  have e13 : fb (cis (P.cut 1)) = fb (cis (P.cut 13)) :=
    g 0 13 (hp _ _ rfl) 0 1 14 rfl rfl rfl ⟨m01.le, le_rfl⟩ (by linarith)
  have e3 : fb (cis (P.cut 1)) = fb (cis (P.cut 3)) :=
    g 1 2 (hp _ _ rfl) 1 2 3 rfl rfl rfl ⟨le_rfl, m12.le⟩ rfl
  have e11 : fb (cis (P.cut 3)) = fb (cis (P.cut 11)) :=
    g 3 10 (hp _ _ rfl) 3 4 11 rfl rfl rfl ⟨le_rfl, m34.le⟩ rfl
  have e6 : fb (cis (P.cut 4)) = fb (cis (P.cut 6)) :=
    g 4 5 (hp _ _ rfl) 4 5 6 rfl rfl rfl ⟨le_rfl, m45.le⟩ rfl
  have e8 : fb (cis (P.cut 6)) = fb (cis (P.cut 8)) :=
    g 6 7 (hp _ _ rfl) 6 7 8 rfl rfl rfl ⟨le_rfl, m67.le⟩ rfl
  have e10 : fb (cis (P.cut 8)) = fb (cis (P.cut 10)) :=
    g 8 9 (hp _ _ rfl) 8 9 10 rfl rfl rfl ⟨le_rfl, m89.le⟩ rfl
  obtain ⟨b₁, hb₁⟩ := real (P.cut 1) ⟨by linarith, by linarith⟩ (by rw [← r1]; exact e13)
  obtain ⟨b₂, hb₂⟩ := real (P.cut 4) ⟨by linarith, by linarith⟩
    (by rw [← r4]; exact (e6.trans e8).trans e10)
  refine ⟨h7, ⟨b₁, b₂, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl | rfl | rfl | rfl)
    exacts [hb₁, e3.symm.trans hb₁, (e3.trans e11).symm.trans hb₁, e13.symm.trans hb₁]
  · rintro i (rfl | rfl | rfl | rfl)
    exacts [hb₂, e6.symm.trans hb₂, (e6.trans e8).symm.trans hb₂,
      ((e6.trans e8).trans e10).symm.trans hb₂]
  · exact real _ ⟨by linarith, by linarith⟩
      (g 0 13 (hp _ _ rfl) 0 1 14 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 1 2 (hp _ _ rfl) 1 2 3 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact real _ ⟨by linarith, by linarith⟩
      (g 3 10 (hp _ _ rfl) 3 4 11 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 4 5 (hp _ _ rfl) 4 5 6 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact real _ ⟨by linarith, by linarith⟩
      (g 6 7 (hp _ _ rfl) 6 7 8 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))

/-- **The system of Section 4.2, second configuration.** The cut points are `0, β₁¹, β₁², α₁, β₂²,
α₂, β₃², β₂¹, α₃, β₃¹, β₁³, α₄, β₂³, α₅, β₃³, β₄¹, 2π`. In the fourth equation the paper has `β₃²`
where it should have `β₂¹`. Hypotheses: `f(1) = ∞`, and the partition and the map are symmetric
with respect to the real axis. -/
theorem sixPoint_system_two {P : NestedPartition 8} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb)
    (hpair : P.pair = ![15, 6, 3, 2, 5, 4, 1, 8, 7, 14, 11, 10, 13, 12, 9, 0])
    (h0 : P.cut 0 = 0) (hinf : fb 1 = OnePoint.infty) (hcut : ∀ i, P.cut i.rev = 2 * π - P.cut i)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    P.cut 8 = π ∧ P.cut 7 = P.cut 6 + (P.cut 2 - P.cut 1) ∧
      (∃ (b₁ : ℝ) (b₂ : ℂ),
        (∀ i ∈ ({1, 7, 9, 15} : Set (Fin 17)), fb (cis (P.cut i)) = (b₁ : ℂ)) ∧
        (∀ i ∈ ({2, 4, 6} : Set (Fin 17)), fb (cis (P.cut i)) = b₂) ∧
        ∀ i ∈ ({10, 12, 14} : Set (Fin 17)), fb (cis (P.cut i)) = (starRingEnd ℂ b₂ : ℂ)) ∧
      (∃ x : ℝ, fb (cis (P.cut 1 / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 3 + P.cut 2) / 2)) = fb (cis ((P.cut 3 + P.cut 4) / 2)) ∧
      fb (cis ((P.cut 5 + P.cut 4) / 2)) = fb (cis ((P.cut 5 + P.cut 6) / 2)) ∧
      (∃ x : ℝ, fb (cis ((P.cut 8 + P.cut 7) / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 1 + P.cut 2) / 2)) = fb (cis ((P.cut 6 + P.cut 7) / 2)) := by
  have hm : StrictMono P.cut := P.strictMono_cut
  have hp : ∀ k j, ![15, 6, 3, 2, 5, 4, 1, 8, 7, 14, 11, 10, 13, 12, 9, 0] k = j →
      P.pair k = j := fun k j e ↦ by rw [hpair]; exact e
  have l1 : P.cut 7 - P.cut 6 = P.cut 2 - P.cut 1 :=
    P.length_index 1 6 (hp _ _ rfl) 1 2 6 7 rfl rfl rfl rfl
  have l2 : P.cut 4 - P.cut 3 = P.cut 3 - P.cut 2 :=
    P.length_index 2 3 (hp _ _ rfl) 2 3 3 4 rfl rfl rfl rfl
  have l4 : P.cut 6 - P.cut 5 = P.cut 5 - P.cut 4 :=
    P.length_index 4 5 (hp _ _ rfl) 4 5 5 6 rfl rfl rfl rfl
  have h16 : P.cut 16 = P.cut 0 + 2 * π := P.cut_last
  have r1 : P.cut 15 = 2 * π - P.cut 1 := hcut 1
  have r2 : P.cut 14 = 2 * π - P.cut 2 := hcut 2
  have r4 : P.cut 12 = 2 * π - P.cut 4 := hcut 4
  have r6 : P.cut 10 = 2 * π - P.cut 6 := hcut 6
  have r7 : P.cut 9 = 2 * π - P.cut 7 := hcut 7
  have r8 : P.cut 8 = 2 * π - P.cut 8 := hcut 8
  have m01 : P.cut 0 < P.cut 1 := hm (by decide)
  have m12 : P.cut 1 < P.cut 2 := hm (by decide)
  have m23 : P.cut 2 < P.cut 3 := hm (by decide)
  have m45 : P.cut 4 < P.cut 5 := hm (by decide)
  have m78 : P.cut 7 < P.cut 8 := hm (by decide)
  have h8 : P.cut 8 = π := by linarith
  have fin : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) ≠ OnePoint.infty := fun θ hθ ↦
    h.ne_infty h0 hinf 0 rfl (by rw [hp 0 15 rfl]; rfl) hθ
  have g := h.glue_index
  have real : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) = fb (cis (2 * π - θ)) →
      ∃ x : ℝ, fb (cis θ) = (x : ℂ) := fun θ hθ ↦ h.exists_eq_real hsymm (fin θ hθ)
  have e15 : fb (cis (P.cut 1)) = fb (cis (P.cut 15)) :=
    g 0 15 (hp _ _ rfl) 0 1 16 rfl rfl rfl ⟨m01.le, le_rfl⟩ (by linarith)
  have e7 : fb (cis (P.cut 1)) = fb (cis (P.cut 7)) :=
    g 1 6 (hp _ _ rfl) 1 2 7 rfl rfl rfl ⟨le_rfl, m12.le⟩ rfl
  have e9 : fb (cis (P.cut 7)) = fb (cis (P.cut 9)) :=
    g 7 8 (hp _ _ rfl) 7 8 9 rfl rfl rfl ⟨le_rfl, m78.le⟩ rfl
  have e6 : fb (cis (P.cut 2)) = fb (cis (P.cut 6)) :=
    g 1 6 (hp _ _ rfl) 1 2 7 rfl rfl rfl ⟨m12.le, le_rfl⟩ (by linarith)
  have e4 : fb (cis (P.cut 2)) = fb (cis (P.cut 4)) :=
    g 2 3 (hp _ _ rfl) 2 3 4 rfl rfl rfl ⟨le_rfl, m23.le⟩ rfl
  obtain ⟨b₁, hb₁⟩ := real (P.cut 1) ⟨by linarith, by linarith⟩ (by rw [← r1]; exact e15)
  obtain ⟨b₂, hb₂⟩ := OnePoint.ne_infty_iff_exists.1
    (fin (P.cut 2) ⟨by linarith, by linarith⟩)
  have conj : ∀ {θ φ : ℝ}, φ = 2 * π - θ → fb (cis θ) = (b₂ : OnePoint ℂ) →
      fb (cis φ) = ((starRingEnd ℂ b₂ : ℂ) : OnePoint ℂ) := fun hφ hθ ↦ by
    rw [h.apply_cis_of_add hsymm hφ, hθ, OnePoint.map_some]
  refine ⟨h8, by linarith, ⟨b₁, b₂, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl | rfl | rfl | rfl)
    exacts [hb₁, e7.symm.trans hb₁, (e7.trans e9).symm.trans hb₁, e15.symm.trans hb₁]
  · rintro i (rfl | rfl | rfl)
    exacts [hb₂.symm, e4.symm.trans hb₂.symm, e6.symm.trans hb₂.symm]
  · rintro i (rfl | rfl | rfl)
    exacts [conj r6 (e6.symm.trans hb₂.symm), conj r4 (e4.symm.trans hb₂.symm),
      conj r2 hb₂.symm]
  · exact real _ ⟨by linarith, by linarith⟩
      (g 0 15 (hp _ _ rfl) 0 1 16 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 2 3 (hp _ _ rfl) 2 3 4 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact g 4 5 (hp _ _ rfl) 4 5 6 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact real _ ⟨by linarith, by linarith⟩
      (g 7 8 (hp _ _ rfl) 7 8 9 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 1 6 (hp _ _ rfl) 1 2 7 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)

/-- **Remark 4.1.** The solution of Problem 2 depends continuously on the points: if `a j k → a j`,
the extremal maps with positive derivative at the origin converge, uniformly on compact subsets of
the disc. -/
theorem tendsto_isExtremalMap {m : ℕ} (hm : 0 < m) {a : Fin m → ℂ} {ak : ℕ → Fin m → ℂ}
    (hlim : Tendsto ak atTop (𝓝 a))
    {f : ℂ → ℂ} {fk : ℕ → ℂ → ℂ} (hf : IsExtremalMap (range a) f)
    (hfk : ∀ k, IsExtremalMap (range (ak k)) (fk k)) (hpos : ∃ r : ℝ, 0 < r ∧ deriv f 0 = r)
    (hposk : ∀ k, ∃ r : ℝ, 0 < r ∧ deriv (fk k) 0 = r) :
    TendstoLocallyUniformlyOn fk f atTop (ball 0 1) := by
  exact tendstoLocallyUniformlyOn_of_isExtremalMap hm hlim hf hfk hpos hposk fun g hg ↦
    (isExtremalMap_unique (finite_range a) ⟨a ⟨0, hm⟩, mem_range_self _⟩ hf hg).1

/-! ## Section 5: applications -/

/-- **Theorem 5.1 (Makai, Hayman)**, with the constant `a = 1/16`: `λ_D ≥ 1 / (16 R_D²)` for every
simply connected domain `D`. -/
theorem makai {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
    1 / 16 / inradius D ^ 2 ≤ dirichletEigenvalue D := by
  exact dirichletEigenvalue_ge hD hs

/-- The function `J₀` has a positive zero, and `besselZero` is the smallest one. -/
theorem isLeast_besselZero : IsLeast {x : ℝ | 0 < x ∧ besselJZero x = 0} besselZero := by
  exact isLeast_besselZero_aux

/-- **Lemma 5.2 (Bañuelos, Carroll).** If `F z = ∑ a_n z^n` maps the unit disc conformally onto `D`
then `λ_D ∑ |a_n|² δ_n ≤ j₀²`. The paper takes the infimum of `j₀² / ∑ |a_n|² δ_n` over all these
`F`. -/
theorem dirichletEigenvalue_mul_le {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) :
    dirichletEigenvalue D *
        ∑' n : ℕ, ENNReal.ofReal (‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 * besselDelta n) ≤
      ENNReal.ofReal (besselZero ^ 2) := by
  exact dirichletEigenvalue_mul_tsum_le hF hbij

/-- **Lemma 5.2**, as in the paper, with the infimum over all the conformal maps onto `D`. -/
theorem dirichletEigenvalue_le {D : Set ℂ} :
    dirichletEigenvalue D ≤
      ⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : BijOn F (ball 0 1) D),
        ENNReal.ofReal (besselZero ^ 2) / ∑' n : ℕ, ENNReal.ofReal
          (‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 * besselDelta n) := by
  refine le_iInf fun F ↦ le_iInf fun hF ↦ le_iInf fun hb ↦ ?_
  have h0 : ENNReal.ofReal (besselZero ^ 2) ≠ 0 := by
    have := isLeast_besselZero.1.1
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact (ENNReal.le_div_iff_mul_le (Or.inr h0) (Or.inr ENNReal.ofReal_ne_top)).2
    (dirichletEigenvalue_mul_le hF hb)

/-- **Lemma 5.3 (Bañuelos, Carroll).** If `F z = ∑ a_n z^n` maps the unit disc conformally onto `D`,
the expected lifetime in `D` of the Brownian motion started at `F 0` is `½ ∑_{n ≥ 1} |a_n|²`. -/
theorem lintegral_exitTime {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω}
    (hB : IsPlanarBrownianMotion B P) {D : Set ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hbij : BijOn F (ball 0 1) D) :
    ∫⁻ ω, exitTime B (F 0) D ω ∂P =
      2⁻¹ * ∑' n : ℕ, ‖iteratedDeriv (n + 1) F 0 / (n + 1).factorial‖ₑ ^ 2 := by
  exact lintegral_exitTime_eq_tsum hB hF hbij

/-- The expected lifetime in a disc; the largest value is `R² / 2`, at the center. -/
theorem lintegral_exitTime_ball_eq {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ}
    {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫⁻ ω, exitTime B z (ball 0 R) ω ∂P = ENNReal.ofReal ((R ^ 2 - ‖z‖ ^ 2) / 2) := by
  exact lintegral_exitTime_ball_eq_aux hB hz

/-- **Inequality (5.2)**, with the constant `b = 32`: the expected lifetime of the Brownian motion
in a simply connected domain `D` is at most `32 R_D²`, for every starting point in `D`. -/
theorem lintegral_exitTime_le {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω}
    (hB : IsPlanarBrownianMotion B P) {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
    ⨆ z ∈ D, ∫⁻ ω, exitTime B z D ω ∂P ≤ 32 * inradius D ^ 2 := by
  exact iSup_lintegral_exitTime_le hB hD hs

/-- **Inequality (5.3)**, with the bound `𝒰 ≥ 1/4` that follows from Koebe's theorem: the image of
the disc by a conformal map `f` has inradius at least `𝒰 |f' 0|`. -/
theorem blochLandau_mul_le : 1 / 4 ≤ blochLandau ∧ blochLandau ≠ ⊤ ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
      blochLandau * ‖deriv f 0‖ₑ ≤ inradius (f '' ball 0 1) := by
  exact one_div_four_le_blochLandau_and_mul_le

/-- **Inequality (5.4)**: the density of the hyperbolic metric is at least `𝒰 / R_D`. -/
theorem blochLandau_div_inradius_le {D : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hbij : BijOn f (ball 0 1) D) :
    blochLandau / inradius D ≤ ‖deriv f 0‖ₑ⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := blochLandau_mul_le
  have h := h3 f hf hbij.injOn
  rw [hbij.image_eq] at h
  have hU : blochLandau ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  rcases eq_or_ne (inradius D) 0 with hR | hR
  · rw [hR] at h
    have : ‖deriv f 0‖ₑ = 0 := by simpa [hU] using h
    simp [this]
  refine ENNReal.div_le_of_le_mul ?_
  rcases eq_or_ne ‖deriv f 0‖ₑ 0 with hd | hd
  · simp [hd, hR]
  rw [mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl eNorm_ne_top)).2 h

/-- **Proposition 5.4.** Let `K` be the extremal continuum for the six points `0, 1, φ(z₁), φ(z̄₁),
φ(z₂), φ(z̄₂)`, where `z_j = w_j³`. There is a conformal map `f` of the unit disc onto `D_{w₁,w₂,R}`
with `f 0 = 0`, and every such map satisfies `1 / |f' 0| = R⁻¹ (|ψ(-8) - ψ(1)| cap K)^{1/3}`. In the
paper `0 < |w_j| < R`; the statement does not need it (for `w_j = 0` Lean gives a finite value to
`φ 0`, which is infinity in the paper, so this case has no meaning in the paper). -/
theorem proposition_5_4 {R : ℝ} (hR : 2 < R) {w₁ w₂ : ℂ} {K : Set ℂ}
    (hK : IsExtremalContinuum (sixPoints R (w₁ ^ 3) (w₂ ^ 3)) K) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ BijOn f (ball 0 1) (domainD R K) ∧
      f 0 = 0) ∧
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → BijOn f (ball 0 1) (domainD R K) → f 0 = 0 →
      1 / ‖deriv f 0‖ =
        1 / R * (‖psi R (-8) - psi R 1‖ * logCapacity K) ^ (1 / 3 : ℝ) := by
  exact exists_domainD_map_and_norm_deriv hR hK

end PolyaTchebotarev
