/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The Pólya–Tchebotaröv problem: definitions

Definitions used in the main theorems of J. Ortega-Cerdà, B. Pridhnani, *The Pólya–Tchebotaröv
problem*, Contemp. Math. 505 (2010), 153–170.

* `IsContinuum`: compact and connected subsets of the plane.
* `logCapacity K`: the logarithmic capacity, defined as the Chebyshev constant
  `inf_p (max_K |p|)^{1/deg p}`, `p` monic.
* `IsExtremalContinuum E K`: `K` solves Problem 1 for the set `E`.
* `IsAdmissibleMap E f`, `IsExtremalMap E f`: the competitors and the solutions of Problem 2.
* `NestedPartition n`: the properly nested partitions of the circle (Definition 2.2), given by the
  arguments of the `2n` cut points and the pairing of the intervals; `refl` is the involution `τ`.
* `IsWelding P f fb`: `f` is a conformal map of the disc into the plane which extends continuously
  to the closed disc, with values `fb` in the Riemann sphere, and `fb = fb ∘ τ` on the circle.
* `IsExteriorWelding P F`: the same for a conformal map `F` with a simple pole at the origin.
-/

@[expose] public noncomputable section

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

namespace PolyaTchebotarev

/-- A continuum: a compact and connected set (nonempty, possibly one point). -/
structure IsContinuum (K : Set ℂ) : Prop where
  isCompact : IsCompact K
  isConnected : IsConnected K

/-- The logarithmic capacity of a compact set, as its Chebyshev constant: the infimum of
`(max_K |p|)^{1/n}` over all monic polynomials `p` of degree `n ≥ 1`. -/
def logCapacity (K : Set ℂ) : ℝ :=
  ⨅ p : {p : ℂ[X] // p.Monic ∧ 0 < p.natDegree},
    (sSup ((fun z ↦ ‖p.val.eval z‖) '' K)) ^ (1 / (p.val.natDegree : ℝ))

/-- **Problem 1.** `K` is a continuum of minimal logarithmic capacity among those that contain
`E`. -/
structure IsExtremalContinuum (E K : Set ℂ) : Prop where
  isContinuum : IsContinuum K
  subset : E ⊆ K
  logCapacity_le : ∀ K', IsContinuum K' → E ⊆ K' → logCapacity K ≤ logCapacity K'

/-- The competitors of Problem 2: conformal (holomorphic and injective) maps `f` of the unit disc
into `ℂ \ E` with `f 0 = 0`. -/
structure IsAdmissibleMap (E : Set ℂ) (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  injOn : InjOn f (ball 0 1)
  mapsTo : MapsTo f (ball 0 1) Eᶜ
  map_zero : f 0 = 0

/-- **Problem 2.** `f` is a competitor with `|f' 0|` maximal. -/
structure IsExtremalMap (E : Set ℂ) (f : ℂ → ℂ) : Prop extends IsAdmissibleMap E f where
  norm_deriv_le : ∀ g, IsAdmissibleMap E g → ‖deriv g 0‖ ≤ ‖deriv f 0‖

/-- The point `e^{iθ}` of the unit circle. -/
def cis (θ : ℝ) : ℂ := cexp (θ * I)

/-- **Definition 2.2.** A properly nested partition of the unit circle in `2n` intervals: `cut`
gives the arguments of the end points, in increasing order along one turn; the interval `k` goes
from `cut k` to `cut (k + 1)`; `pair` is the pairing of the intervals. Paired intervals have equal
length, and a pair never separates another pair. -/
structure NestedPartition (n : ℕ) where
  /-- The arguments of the cut points; the last one is the first one after a turn. -/
  cut : Fin (2 * n + 1) → ℝ
  strictMono_cut : StrictMono cut
  cut_last : cut (Fin.last (2 * n)) = cut 0 + 2 * π
  /-- The pairing of the intervals. -/
  pair : Fin (2 * n) → Fin (2 * n)
  pair_pair : ∀ k, pair (pair k) = k
  pair_ne : ∀ k, pair k ≠ k
  length_eq : ∀ k, cut (pair k).succ - cut (pair k).castSucc = cut k.succ - cut k.castSucc
  nested : ∀ j k, j < k → k < pair j → j < pair k ∧ pair k < pair j

namespace NestedPartition

variable {n : ℕ} (P : NestedPartition n)

/-- The arguments of the points of the open interval `k`. -/
def arc (k : Fin (2 * n)) : Set ℝ := Ioo (P.cut k.castSucc) (P.cut k.succ)

/-- The involution `τ` in the interval `k`, on arguments: the reflection that takes the interval `k`
onto the interval `pair k`. -/
def refl (k : Fin (2 * n)) (θ : ℝ) : ℝ := P.cut k.castSucc + P.cut (P.pair k).succ - θ

/-- The cut point where the interval `k` starts. -/
def node (k : Fin (2 * n)) : ℂ := cis (P.cut k.castSucc)

/-- The leaves: the common end points of two paired intervals (the end of `k` is the beginning of
`pair k`). They are the points of the circle fixed by the continuous extension of `τ`. -/
def leafPoints : Set ℂ :=
  {ζ | ∃ k, ζ = cis (P.cut k.succ) ∧ ζ = cis (P.cut (P.pair k).castSucc)}

end NestedPartition

/-- `f` is a conformal map of the unit disc into `ℂ`; `fb` is its continuous extension to the closed
disc, with values in the Riemann sphere, and it takes the same value at two points of the circle
that correspond to each other in the partition `P`. -/
structure IsWelding {n : ℕ} (P : NestedPartition n) (f : ℂ → ℂ) (fb : ℂ → OnePoint ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  injOn : InjOn f (ball 0 1)
  continuousOn : ContinuousOn fb (closedBall 0 1)
  eq_coe : ∀ z ∈ ball (0 : ℂ) 1, fb z = (f z : OnePoint ℂ)
  glue : ∀ k, ∀ θ ∈ P.arc k, fb (cis (P.refl k θ)) = fb (cis θ)

/-- `F z = c / z + h z` near the origin, with `c ≠ 0` and `h` holomorphic in the disc: a holomorphic
function on the punctured disc with a simple pole at the origin of residue `c`. -/
def HasSimplePole (F : ℂ → ℂ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1 \ {0}, F z = c / z + h z

/-- `F` is a conformal map of the unit disc onto a neighbourhood of infinity in the Riemann sphere,
with a simple pole of residue `c` at `0`. (The value of the function `F` at `0` has no meaning.) -/
structure IsExteriorMap (F : ℂ → ℂ) (c : ℂ) : Prop where
  hasSimplePole : HasSimplePole F c
  injOn : InjOn F (ball 0 1 \ {0})

/-- The complement of the image of the punctured disc by `F`. It is used for exterior maps, with a
pole at `0`. -/
def omitted (F : ℂ → ℂ) : Set ℂ := (F '' (ball 0 1 \ {0}))ᶜ

/-- `F` is an exterior map, continuous up to the circle, and it takes the same value at two points
of the circle that correspond to each other in the partition `P`. -/
structure IsExteriorWelding {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (c : ℂ) : Prop extends
    IsExteriorMap F c where
  continuousOn : ContinuousOn F (closedBall 0 1 \ {0})
  glue : ∀ k, ∀ θ ∈ P.arc k, F (cis (P.refl k θ)) = F (cis θ)

/-- The image of the circle is, for each interval of `P`, a simple open analytic arc: on each
interval the boundary values are finite and given by an injective real analytic function of the
argument, with derivative different from zero; the arcs of different pairs are disjoint; and the cut
points are not sent to interior points of the arcs. -/
structure HasAnalyticArcs {n : ℕ} (P : NestedPartition n) (fb : ℂ → OnePoint ℂ) : Prop where
  exists_analytic : ∀ k, ∃ γ : ℝ → ℂ, AnalyticOnNhd ℝ γ (P.arc k) ∧ InjOn γ (P.arc k) ∧
    ∀ θ ∈ P.arc k, deriv γ θ ≠ 0 ∧ fb (cis θ) = (γ θ : OnePoint ℂ)
  disjoint : ∀ j k, j ≠ k → j ≠ P.pair k →
    Disjoint ((fun θ ↦ fb (cis θ)) '' P.arc j) ((fun θ ↦ fb (cis θ)) '' P.arc k)
  node_ne : ∀ j k, ∀ θ ∈ P.arc k, fb (P.node j) ≠ fb (cis θ)

/-- The quadratic differential `Q dz²` of Theorem 1.2, `Q z = -∏ (z - b) / ∏ (z - a)`. -/
def goluzinQ (E : Finset ℂ) (B : Multiset ℂ) (z : ℂ) : ℂ :=
  -(B.map fun b ↦ z - b).prod / ∏ a ∈ E, (z - a)

/-- `γ`, defined on `(0, 1)`, is a critical trajectory of `Q dz²`, where `Q = goluzinQ E B`:
`Q (γ t) (γ' t)² > 0`, and `γ t` tends to one of the zeros or poles of `Q` as `t` tends to `0`.
(Points that are in `E` and in `B` count as critical points.) -/
structure IsCriticalTrajectory (E : Finset ℂ) (B : Multiset ℂ) (γ : ℝ → ℂ) : Prop where
  differentiableAt : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ goluzinQ E B (γ t) * deriv γ t ^ 2 = r
  tendsto : ∃ p, (p ∈ E ∨ p ∈ B) ∧ Tendsto γ (𝓝[>] 0) (𝓝 p)

/-! ## The applications of Section 5 -/

/-- The inradius of a set: the supremum of the radii of the discs contained in it. -/
def inradius (D : Set ℂ) : ℝ≥0∞ := ⨆ (z : ℂ) (r : ℝ≥0) (_ : ball z r ⊆ D), (r : ℝ≥0∞)

/-- The first Dirichlet eigenvalue of the Laplacian in the open set `D`: the infimum of the
Rayleigh quotients of the smooth functions with compact support in `D`. -/
def dirichletEigenvalue (D : Set ℂ) : ℝ≥0∞ :=
  ⨅ (u : ℂ → ℝ) (_ : ContDiff ℝ (⊤ : ℕ∞) u) (_ : HasCompactSupport u) (_ : tsupport u ⊆ D)
    (_ : u ≠ 0),
    (∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ 2) / ∫⁻ z, ‖u z‖ₑ ^ 2

/-- The Bessel function `J₀`, by its power series. -/
def besselJZero (x : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k / (k.factorial : ℝ) ^ 2 * (x / 2) ^ (2 * k)

/-- The smallest positive zero of `J₀`. -/
def besselZero : ℝ := sInf {x | 0 < x ∧ besselJZero x = 0}

/-- The coefficients `δ_n` of Lemma 5.2, for `n ≥ 1`; `δ_0 = 0`. -/
def besselDelta (n : ℕ) : ℝ :=
  n ^ 2 * (∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r ^ (2 * n - 1)) /
    ∫ r in (0 : ℝ)..1, besselJZero (besselZero * r) ^ 2 * r

/-- `B` is a Brownian motion in the plane started at the origin: its real and imaginary parts are
independent real Brownian motions. -/
structure IsPlanarBrownianMotion {Ω : Type*} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℂ)
    (P : Measure Ω) : Prop where
  re : ProbabilityTheory.IsBrownianReal (fun t ω ↦ (B t ω).re) P
  im : ProbabilityTheory.IsBrownianReal (fun t ω ↦ (B t ω).im) P
  indepFun : ProbabilityTheory.IndepFun (fun ω t ↦ (B t ω).re) (fun ω t ↦ (B t ω).im) P

/-- The first exit time `τ_D` from `D` of the path `z + B`. -/
def exitTime {Ω : Type*} (B : ℝ≥0 → Ω → ℂ) (z : ℂ) (D : Set ℂ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : z + B t ω ∉ D), (t : ℝ≥0∞)

/-- The univalent Bloch–Landau constant `𝒰`: the largest constant in (5.3). -/
def blochLandau : ℝ≥0∞ :=
  ⨅ (f : ℂ → ℂ) (_ : DifferentiableOn ℂ f (ball 0 1)) (_ : InjOn f (ball 0 1)),
    inradius (f '' ball 0 1) / ‖deriv f 0‖ₑ

/-! ## The domains of Proposition 5.4 -/

/-- The Koebe function. -/
def koebe (z : ℂ) : ℂ := z / (1 - z) ^ 2

/-- The function `ψ z = -1 / k (z / R³)` of Proposition 5.4. -/
def psi (R : ℝ) (z : ℂ) : ℂ := -1 / koebe (z / R ^ 3)

/-- The function `φ` of the proof of Proposition 5.4. -/
def phi (R : ℝ) (z : ℂ) : ℂ := (psi R z - psi R 1) / ‖psi R (-8) - psi R 1‖

/-- The six points of Proposition 5.4. -/
def sixPoints (R : ℝ) (z₁ z₂ : ℂ) : Set ℂ :=
  {0, 1, phi R z₁, phi R (starRingEnd ℂ z₁), phi R z₂, phi R (starRingEnd ℂ z₂)}

/-- The domain `D_{w₁,w₂,R}` of Proposition 5.4, when `K` is the extremal continuum of the six
points: `z ∈ D` when `z³` is in the domain `Ω_{z₁,z₂,R}`, that is, in the part of the disc of
radius `R³` that `φ` maps to the complement of `K`. -/
def domainD (R : ℝ) (K : Set ℂ) : Set ℂ := {z | ‖z‖ < R ∧ (z = 0 ∨ phi R (z ^ 3) ∉ K)}

end PolyaTchebotarev
