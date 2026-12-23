# Referee rv4: Sections 4 and 5 (M20–M27, Section 5 of `Defs`, end of `Main`)
Compared with the printed article, pp. 159–169, page images and figures included. All corrected statements below were elaborated (`scratch/rv4_x.lean`, `scratch/rv4_y.lean`); those marked *proved* were also
proved from the present (`sorry`) main theorems.

## Verdicts
| module | verdict |
|---|---|
| Defs, Section 5 | correct; freeze |
| M20 Equation | correct; the statements in `Main` should be strengthened (F2) |
| M21 Continuity | correct; freeze |
| M22 Makai | correct; two shared lemmas are missing (F4) |
| M23 Bessel | correct; one shared lemma is missing (F4) |
| M24 TestFunction | correct; import missing (F4); a wrong "correction" of the paper (F5) |
| M25 ExitTime | true statements; the measurability of the exit time and the stopping lemma are not stated (F3) |
| M26 Lifetime | correct; import missing (F4) |
| M27 SixPoints | correct; freeze |
| Main, Section 4 on | no false statement; the two six-point systems are weaker than the paper (F1) |

**No blocker**: I could not refute any statement.

## Major

### F1. `sixPoint_system_one`, `sixPoint_system_two` (Main): weaker than the paper
The paper assumes `f(1)=∞` (p. 159, p. 161) and imposes `Im f(…)=0`. The Lean statements omit `f(1)=∞` and conclude "`= ∞` or real". They also omit `f(e^{iβ_k^j})=b_j`, `b_1,b_2∈ℝ` (first), `b_1∈ℝ`, `b_3=\bar b_2` (second), which
`threePoint_system` does have in its form. Replace by:
```lean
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
      (∃ x : ℝ, fb (cis ((P.cut 7 + P.cut 6) / 2)) = (x : ℂ))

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
      fb (cis ((P.cut 1 + P.cut 2) / 2)) = fb (cis ((P.cut 6 + P.cut 7) / 2))
```
Proof to add to M28. *Finite on the arcs*: `1 = P.node 0`, so `IsWelding.hasAnalyticArcs` applies. *Finite at the `β`*: `1` is a leaf (`pair 0` is the last interval). Let `F` be the exterior welding of `f-f(0)` (translate `fb`). For
`E={F ζ : ζ leaf}`, M18 `isExtremalContinuum` says that `omitted F` is extremal for `E`; M11 gives `IsGoluzinMap E Q F c` (`E` has two points or more, because the capacity is positive); `F` is even near `1`, so `localOrder_eq_one_of_even` and
`ncard_preimage` say that `1` is the only point of the circle with `F=0`, i.e. `fb=∞`. *Equal values*: glue at the end points: pairs `(0,13),(1,2),(3,10),(11,12)` give `1~13`, `1~3`, `3~11`, `4~10`, `11~13`; `(4,5),(6,7),(8,9)` give `4~6`,
`6~8`, `8~10`. In the second, `(0,15),(1,6),(7,8),(9,14)` give `1~15`, `1~7`, `2~6`, `7~9`, `9~15`, `10~14`; `(2,3),(4,5)`, `(10,11),(12,13)` give the other two classes. *Real / conjugate*: `cut i.rev = 2π - cut i` and the symmetry of `fb`.

Indices checked against the lists of p. 161 and Figures 5–7: first `1=β_1^1, 2=α_1, 3=β_2^1, 4=β_1^2, 5=α_2, 6=β_2^2, 7=α_3, 8=β_3^2, 9=α_4, 10=β_4^2, 11=β_3^1, 12=α_5, 13=β_4^1`; second `1=β_1^1, 2=β_1^2, 3=α_1, 4=β_2^2, 5=α_2,
6=β_3^2, 7=β_2^1, 8=α_3, 9=β_3^1, 10=β_1^3, 11=α_4, 12=β_2^3, 13=α_5, 14=β_3^3, 15=β_4^1`. Both `pair` vectors and all the equations agree, with the correction `β_3^2 → β_2^1`. `threePoint_system` agrees with Figure 4.

### F2. `IsExtremalMap.differentialEquation`, `…_radius` (Main): the two `B` are not related, and the count can be exact
In the paper (4.3) has the same `b_j` as (4.1). As stated, (4.3) has its own existential `B`. Also, by M13 `ncard_preimage` at `w=0`, the number of points of the circle sent to `∞` is `j+1`, `j=mult_0 P`, and `|B|=n-1-j`: so
`|B| + #{ζ : fb ζ=∞} = n` always. This gives both present clauses. One statement:
```lean
theorem IsExtremalMap.differentialEquation (E : Finset ℂ) (hne : E.Nonempty) (h0 : (0 : ℂ) ∉ E)
    {f : ℂ → ℂ} (hf : IsExtremalMap E f) :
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
        B.card + {ζ ∈ sphere (0 : ℂ) 1 | fb ζ = OnePoint.infty}.ncard = E.card
```
Checks: `E={a}`: `B=∅`, one point, `0+1=1`. `E={1,-1}`: `F=(z+1/z)/2`, `P=X`, `j=1`, `B=∅`, two points, `0+2=2`. (4.1), (4.3) and `C=∏(-b)/∏(-a)` agree with the paper; the computation of M20 is correct.
Proof text for M20: M13 needs `F` continuous on the closed disc, so use the `F` of `IsWelding.exists_isExteriorWelding`; it equals `1/f` in `D*`, so `IsGoluzinMap`, `omitted` and `deriv` transfer by congruence. The text does not say it.

### F3. M25: the exit time must be known to be a.e. measurable, and the stopping lemma must be a declaration
`lintegral_exitTime_iUnion` uses monotone convergence for `∫⁻`; the inequality `≤` is false in general for nonmeasurable functions, and `exists_exitPoint` does not give the measurability. "From (b)" is not an interface. Moreover the main step (stopping,
with the second moment) has no Lean statement, and its file `Applications/BrownianStopping.lean` is not in the skeleton or in the table of `README.md`. Add:
```lean
theorem IsPlanarBrownianMotion.exists_stopping {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ}
    (hD : IsOpen D) (hbd : Bornology.IsBounded D) {z : ℂ} (hz : z ∈ D) (t : ℝ≥0) :
    ∃ S : Ω → ℝ≥0, AEMeasurable S P ∧ AEMeasurable (fun ω ↦ B (S ω) ω) P ∧
      (∀ᵐ ω ∂P, (S ω : ℝ≥0∞) = min (exitTime B z D ω) t) ∧
      (∀ f : ℂ → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) → InnerProductSpace.HarmonicOnNhd f D →
        ∫ ω, f (z + B (S ω) ω) ∂P = f z) ∧
      ∫⁻ ω, ‖B (S ω) ω‖ₑ ^ 2 ∂P = 2 * ∫⁻ ω, (S ω : ℝ≥0∞) ∂P

theorem IsPlanarBrownianMotion.aemeasurable_exitTime {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {D : Set ℂ}
    (hD : IsOpen D) (z : ℂ) : AEMeasurable (exitTime B z D) P
```
Proof of the second: the vendored `UB.exists_stopping` with `f=0`, `K=Dᶜ` (no boundedness) gives `S_n` a.e. measurable with `S_n = min (exitTime B z D) n` a.s.; `exitTime = ⨆ n, S_n` a.s. In the first, the vendored lemma chooses `S` after `f`; this is
harmless because `S` is a.s. equal to `min(exit, t)` for all `f`: say it.
The rest of M25 is correct: the generator is `½Δ`, `E|B_δ|²=2δ`, `E|B_S|²=2E S`; the exhaustion argument; the orthogonality of the powers of `Y`.
*Possible shorter way for the second moment*: Tau Ceti has the martingale `W²-t` (`IsFilteredPreBrownianReal.martingale_sq_sub`), stopping times for exits of open sets, and `Martingale.integral_stoppedProcess_eq_zero_of_ae_continuous`; `BrownianMotion/IntervalExit.lean` is
the model. One needs that each coordinate is a filtered Brownian motion for the joint natural filtration (independence), and a version with everywhere continuous measurable paths (`BrownianMotion/Version.lean`). Decide before implementing.

### F4. Shared lemmas promised by the blueprint are not in the skeleton, and imports are missing
M22 says "put the conformal invariance of the energy in a public lemma: M24 uses it too", M23 says "state `besselJZero x = H (x²)` … M24 needs it", M26 says "use M24's lemma; then import it". None of these is there; `TestFunction.lean` does not import `Makai`,
`Lifetime.lean` does not import `TestFunction`, although the table of `README.md` says so. Independent implementers will prove them twice. Add to `Makai.lean`:
```lean
theorem lintegral_fderiv_comp_sq {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ D) :
    ∫⁻ z, ‖fderiv ℝ ((ball (0 : ℂ) 1).indicator (u ∘ F)) z‖ₑ ^ 2 = ∫⁻ w, ‖fderiv ℝ u w‖ₑ ^ 2

theorem contDiff_indicator_comp {D : Set ℂ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hbij : BijOn F (ball 0 1) D) {u : ℂ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ D) :
    ContDiff ℝ (⊤ : ℕ∞) ((ball (0 : ℂ) 1).indicator (u ∘ F)) ∧
      HasCompactSupport ((ball (0 : ℂ) 1).indicator (u ∘ F)) ∧
      tsupport ((ball (0 : ℂ) 1).indicator (u ∘ F)) ⊆ ball 0 1
```
to `Bessel.lean`:
```lean
theorem exists_besselJZero_eq :
    ∃ H : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) H ∧ ∀ x, besselJZero x = H (x ^ 2)
```
and `public import PolyaTchebotarev.Applications.Makai` to `TestFunction.lean`, `public import PolyaTchebotarev.Applications.TestFunction` to `Lifetime.lean`. Proof of the first: in the ball the indicator is locally `u∘F` and `‖fderiv‖=‖F'‖ ‖(fderiv u)(F z)‖`;
outside the closed ball it is locally `0`; the circle is a null set; then `TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`, which also gives `∫u²=∫v²|F'|²`.

### F5. NOTEBOOK item 9 and M24 "Correction": the paper is right about Lemma 5.2
M24 says that "the paper writes an equality with an infimum". The printed Lemma 5.2 is `λ_D ≤ j_0² inf_F {1/∑|a_n|²δ_n}`, which is equivalent to the inequality for each `F`. Delete the correction, delete the sentence in NOTEBOOK item 9, and state the lemma also in the printed form (*proved* from
`dirichletEigenvalue_mul_le` in `scratch/rv4_y.lean`):
```lean
theorem dirichletEigenvalue_le {D : Set ℂ} :
    dirichletEigenvalue D ≤
      ⨅ (F : ℂ → ℂ) (_ : DifferentiableOn ℂ F (ball 0 1)) (_ : BijOn F (ball 0 1) D),
        ENNReal.ofReal (besselZero ^ 2) / ∑' n : ℕ, ENNReal.ofReal
          (‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 * besselDelta n)
```

## Minor
1. `exists_lintegral_exitTime_le`: `D ≠ univ` is superfluous: for `D = ℂ` both sides are `⊤` (*proved* with `b=32`). Drop it, and use the form of (5.2), `⨆ z ∈ D, ∫⁻ ω, exitTime B z D ω ∂P ≤ b * inradius D ^ 2`.
2. M27, `g → 0` at `0`: say why: for `ε ≤ |z| < R³`, `|φ(z)| ≤ (4+R³/ε+|ψ(1)|)/μ`, so `φ(z)→∞` forces `z→0`; and `φ⁻¹` is holomorphic on `ℂ∖[s,t]` (inverse of an injective holomorphic map), so `g` is holomorphic in `D*`, bounded, and extends.
3. M23: Mathlib has `Complex.besselJ` and Tau Ceti has `besselJ_ode`, for `J_0` on the slit plane. The direct power series of M23 is simpler; keep it, but add `besselJZero x = besselJ 0 x` as a check of the definition (optional).
4. M24: polar coordinates are in the toolkit (`setLIntegral_ball_eq_lintegral_circleMap`): name them. `0<ε<1` is needed for `G_ε ≠ 0`, so in the limit take `ε=1/(k+2)`.
5. M25: `lintegral_exitTime_ball` can use `r ∈ Ioo 0 1` as stated; the sup in `Main` starts at `r=1/2`. Correct.
6. `README.md`, "Not formalized", should name: (4.2) as a case of (4.1); the claim that the arcs of `D_{w₁,w₂,R}` are harmonically symmetric (p. 165); the sufficient condition `|q| ≥ R-1` (p. 168); the quoted bounds `1/4 ≤ a < π²/4`, `0.619<a<2.13`, `1.584<b<3.228` and those of `𝒰`; the
statement about convex domains.

## Statements of Sections 4 and 5 that should be added
* **(5.4)**, `σ_D ≥ 𝒰/R_D` (*proved* from `blochLandau_mul_le`):
```lean
theorem blochLandau_div_inradius_le {D : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hbij : BijOn f (ball 0 1) D) :
    blochLandau / inradius D ≤ ‖deriv f 0‖ₑ⁻¹
```
* **The disc** (p. 164, "it is a fact that … `sup E_z(τ_D)=R_D²/2`"), from `exists_exitPoint` with `f` linear and `|X|=R`:
```lean
theorem lintegral_exitTime_ball_eq {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ}
    {P : Measure Ω} (hB : IsPlanarBrownianMotion B P) {R : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ∫⁻ ω, exitTime B z (ball 0 R) ω ∂P = ENNReal.ofReal ((R ^ 2 - ‖z‖ ^ 2) / 2)
```
* **p. 160**, "once we fix the derivative at the origin there is a single analytic branch that solves the equation" (optional, short: near `0`, `zf'/f=S(f)` with `S=√G`, `S(0)=1`, so the coefficients satisfy `(n-1)c_n = poly(c_1,…,c_{n-1})`; then the identity theorem). Statement `eqOn_of_differentialEquation` in `scratch/rv4_x.lean`.
* Lemma 5.2 in the printed form (F5).

## What was checked
* **Constants.** `1/16`: `|F'|(1-|z|²) ≤ 4R` and Hardy with constant `1`; `Δφ=-φ^{-1}-φ^{-3}` is right. `64` and `32`: `2π n²(1/(2n)-1/(2n+2))=π n/(n+1) ≥ π/2`; `(1+r)² ≤ 4`; `∫4e^{-|w|/(2R)}=32πR²`; so `∑ ≤ 64R²` and `½·64=32`. `J_0(3)`: partial sum up to `k=4` is
`-0.25629`, value `-0.26005`. `δ_n` as printed; `δ_0=0` in Lean, so the sum from `0` is the sum from `1`.
* **Proposition 5.4.** `ψ=2-u-1/u`; `ψ(1)<0`, `ψ(-8)>4` for `R>2`, so `0<s<t<1`; `|g'(0)|=R³/(μ cap K)`; the formula is the printed one. `R>2` is weaker than the `R>4` of p. 165 and is what is needed for `-8` to be in the disc. `segment_subset` holds for all `z₁, z₂` also with the junk value `φ(0)`, as it is real.
* **`ℝ≥0∞`.** `inradius ∅=0`, `inradius ℂ=⊤`; the eigenvalue is `⊤` only if there is no test function (`D=∅`, excluded because `IsSimplyConnected` implies nonempty); no `0/0`, since `u≠0` is continuous. `0*⊤=0` in Lemma 5.2 is harmless (`λ_D=0`). `blochLandau`: `f'(0)≠0`. `exitTime`: `⊤` if the path does not leave.
* **Brownian motion.** Mathlib's `IsBrownianReal X P` says: the finite-dimensional laws are those of the standard Brownian motion (variance `t`), and *almost surely* continuous paths. So `X 0=0` and measurability hold only a.e., `P` is automatically a probability measure, and there is no filtration. With the
independence of the two *processes* (product σ-algebra on paths) `IsPlanarBrownianMotion` is the usual definition, not vacuous. `inf{t>0}` in the paper and `inf{t≥0}` in Lean agree a.s. for `z∈D` open. `∫⁻` depends only on the a.e. class, so the statement of Lemma 5.3 is meaningful before F3 is proved.
* **Library names.** `IsCompact.exists_cthickening_subset_open`, `InnerProductSpace.HarmonicOnNhd`, `integral_eq_zero_of_hasDerivAt_of_integrable`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (use this one in M22), `TauCeti.exists_bijOn_ball_differentiableOn_invFunOn` exist. `integral_fderiv_eq_zero` was not found.

## For NOTEBOOK.md
1. **p. 161, "The extremal compact in this case may be of two types".** Not all cases: `a_3` need not be a free end. In the inverted picture, for `{0,1,N±iε,N±2iε}` with `N>1` and `ε` small the continuum is close to `[0,N]`, and `1` is an interior point of an arc of the real axis. Also the two vertices can coincide.
Proposition 5.4 is not affected (the Lean statement assumes no configuration), but Figure 11 is not the only case.
2. **p. 161**: "`f(e^{iβ_k^j})=b_j` for `j=1,2` and `k=1,2,3,4`": in the second configuration `j=1,2,3`, and `k≤3` for `j=2,3`.
3. **p. 161, second configuration, fourth equation** (item 8): be precise: with `β_3^2` the point `(α_3+β_3^2)/2` is in the arc `(β_2^1,α_3)`, and the equation holds, only if the arc `(β_3^2,β_2^1)` is shorter than `(β_2^1,α_3)`; with `β_2^1` it always holds.
4. **p. 167**: "`D(0,R)` … with radius `R>1`" should be `R>2` (the slits start at `2` times the cube roots of `-1`); p. 165 has `R>4`.
5. **p. 163–164**: (5.4) and Lemma 5.2 need `D≠ℂ`; "the unit disc of radius `R_D`" should be "the disc"; p. 164, 5.1, "compact set" should be "continuum".
6. Remove from item 9 the sentence about Lemma 5.2 (F5). The others (`w_j≠0`, `C_2∩C_3`, the slit, `R-1`) are correct.
