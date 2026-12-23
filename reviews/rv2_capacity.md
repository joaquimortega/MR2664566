# rv2: capacity, variation, Goluzin (Defs part, M06–M11, five theorems of Main)
Referee rv2, 2026-12-23. Every step below was derived again by hand. The sign of the variation and the residues of M08(b) and M11 were also tested numerically. The Lean fragments of this report elaborate (`scratch/rv2_check.lean`, `scratch/rv2_check2.lean`; the new lemmas with `sorry`).

## Verdicts
| module | statements | written proof |
|---|---|---|
| Defs (IsContinuum, logCapacity, IsExtremalContinuum, IsAdmissibleMap, IsExtremalMap, IsExteriorMap, omitted) | correct | – |
| M06 Koebe | correct | correct, complete |
| M07 Exterior | correct | correct except one step of `exists_isExteriorMap` (finding 2) |
| M08 Chebyshev | correct, but two shared lemmas are missing (finding 3) | correct |
| M09 Problems | correct | correct |
| M10 Variation | correct | mathematics correct; one library reference cannot be used (finding 4) |
| M11 Goluzin | correct | correct; needs finding 3 |
| Main (5 theorems) | true and faithful; one unused hypothesis (finding 1) | correct |

**No blocker: I found no false statement.** Majors: 1–4.

## Major
1. **`isExtremalMap_iff_isExtremalContinuum` (Main.lean, and the same text in `PolyaTchebotarevChallenge.lean`): `hE : E.Finite` is not used.** M08 and M09 prove the theorem without it, and the linter reports `hE` on that proof (checked). GUIDE_impl tells the implementer to stop on an unused hypothesis. `h0` is redundant too: `hf.mapsTo` at `0` with `hf.map_zero` gives `0 ∉ E`. Replace by
   ```lean
   theorem isExtremalMap_iff_isExtremalContinuum {E : Set ℂ} (hne : E.Nonempty)
       {f : ℂ → ℂ} (hf : IsAdmissibleMap E f) :
       (IsExtremalMap E f ↔
         IsExtremalContinuum (insert 0 (Inv.inv '' E)) (omitted fun z ↦ (f z)⁻¹)) ∧
       logCapacity (omitted fun z ↦ (f z)⁻¹) = ‖deriv f 0‖⁻¹
   ```
   Proof, checked against the present statements of M07–M09:
   ```lean
     have h0 : (0 : ℂ) ∉ E := by
       have := hf.mapsTo (mem_ball_self one_pos)
       rwa [hf.map_zero] at this
     exact ⟨isExtremalMap_iff_aux hne h0 hf, by
       rw [hf.isExteriorMap_inv.1.logCapacity_omitted, norm_inv]⟩
   ```
   Minimal change: delete only `hE`. (`hne` is not needed for the truth, since both sides are false for `E = ∅`, but the proof uses it. Keep it.)

2. **M07, `exists_isExteriorMap`, simple connectivity of `D'`: the text does not prove the hypothesis of the lemma it names.** `TauCeti.isSimplyConnected_of_filledHull_subset` needs `filledHull D' ⊆ D'` for the open set `D'` itself. The text proves `filledHull C ⊆ D'` for compact `C ⊆ D'`. The components of the closed set `ℂ∖D'` are not open, so the argument with "the bounded component `Q`" cannot be copied. Replacement text:
   > Let `x∈filledHull D'∖D'`. The component of `x` in the closed set `ℂ∖D'` is closed and bounded, so compact. By `IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier` (`TauCeti.Topology.ConnectedComponents`) there is an open `V∋x` with compact closure and `frontier V⊆D'`. As `x≠0` and `x∉D'`, `x=1/(y-a)` with `y∈Ĥ∖{a}`.
   > The set `Y={w∈Ĥ | w≠a, 1/(w-a)∈V}` contains `y` and not `a`, and it is open in `Ĥ`. It is closed in `Ĥ`: let `w` be a limit of points of `Y`. Then `w≠a` because `V` is bounded; `1/(w-a)∈closure V`; `1/(w-a)∉D'` because `w∈Ĥ`; so `1/(w-a)∉frontier V` and it is in `V`. This contradicts the connectedness of `Ĥ`.

   Also name the library results for the rest: `TauCeti.isConnected_compl_filledHull` (connectedness of `ℂ∖Ĥ`), `TauCeti.isBounded_filledHull`, and `TauCeti.exists_isNormalizedRiemannMapOn` (`TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization`), which gives at once `0↦0` and a positive derivative; the map of the text is its inverse.

3. **M08/M11, missing public lemmas.** M08(a) says "State this as a lemma (`exists_polynomial_sub_holomorphic`) … it is used again in M11", but it is not in `Capacity/Chebyshev.lean`. The residue computation is also needed twice (M08(b),(c) and M11 steps 3, 4). Without them the implementer of M11 cannot use M08 as a black box. Add to `Chebyshev.lean` before the freeze (in `namespace IsExteriorMap`, or with the full names):
   ```lean
   /-- The polynomial part, in terms of `F`, of a function with a pole at the origin. -/
   theorem IsExteriorMap.exists_polynomial_sub {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c) (n : ℕ)
       {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) :
       ∃ (P : ℂ[X]) (R : ℂ → ℂ), P.natDegree ≤ n ∧ P.coeff n = g 0 / c ^ n ∧
         DifferentiableOn ℂ R (ball 0 1) ∧ R 0 = 0 ∧
         ∀ z ∈ ball (0 : ℂ) 1 \ {0}, g z / z ^ n = P.eval (F z) + R z

   theorem IsExteriorMap.circleIntegral_div_sub {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
       {w : ℂ} (hw : w ∈ omitted F) (P : ℂ[X]) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball 0 1))
       {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
       (∮ z in C(0, r), (P.eval (F z) + R z) * deriv F z / (F z - w)) =
         -(2 * π * I * (P.eval w + R 0))

   theorem IsExteriorMap.circleIntegral_div_sub_apply {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
       {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (P : ℂ[X]) {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R (ball 0 1))
       {r : ℝ} (hr : r ∈ Ioo ‖z₀‖ 1) :
       (∮ z in C(0, r), (P.eval (F z) + R z) * deriv F z / (F z - F z₀)) =
         2 * π * I * (R z₀ - R 0)
   ```
   Uses. Faber polynomials: `g = c^n` constant, so `P.coeff n = 1`; `Polynomial.monic_of_natDegree_le_of_coeff_eq_one` gives `Monic`. M11 step 1: `n = m-2`, `g z = z^{m-2}A(F z)/(zF' z)²` with its limit `c^{m-2}` at `0`. For `m = 2`, `n = 0` and `P = 1`. M11 step 3 is the third lemma, step 4 the second one with `R = 0`.
   Proof of the first, by induction on `n`: for `n = 0`, `P = C (g 0)`, `R = g - g 0`. For `n+1`, `g(z) - g(0)c^{-(n+1)}(c+zh(z))^{n+1}` vanishes at `0`, so it is `z g_1(z)`; apply the case `n` to `g_1` and add `g(0)c^{-(n+1)}X^{n+1}`.

4. **M10 step 1: `TauCeti/Analysis/Complex/SeparationOfSingularities.lean` is not compiled in the shared store.** Importing it fails ("object file … does not exist"), and the packages are read-only for `scripts/lbuild`. Its Cauchy formulas are also stated for cycles. Use this elementary splitting; it needs only two fixed radii:
   > Fix `t_0>0` and radii `t_0<r'<t_1<r_0<r_1<t_2<t_3<r<1`. Put `p_+(z)=(2πi)^{-1}∮_{|ζ|=r}Φ(ζ)/(ζ-z)dζ` for `|z|<r`, and `p_-(z)=-(2πi)^{-1}∮_{|ζ|=r'}Φ(ζ)/(ζ-z)dζ` for `|z|>r'`. Then `Φ=p_++p_-` on `r'<|z|<r`: `dslope Φ z` is holomorphic in `t_0<|ζ|<1` (`Complex.differentiableOn_dslope`), so its integrals on the two circles are equal
   > (`Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable`, applied to `ζ·dslope Φ z ζ`), and `∮dζ/(ζ-z)` is `2πi` on `|ζ|=r` and `0` on `|ζ|=r'`. `p_+(0)=(2πi)^{-1}∮Φ(ζ)dζ/ζ=B`. Define directly, for `|z|<1/r'`,
   > `p_-^*(z)=z·conj((2πi)^{-1}∮_{|ζ|=r'}Φ(ζ)/(1-ζ\bar z)dζ)`. It is holomorphic, `p_-^*(0)=0`, and `p_-^*=conj(p_-)` on `|z|=1`.

   This is enough. `s_1` is only used for `|z|≤t_3<r`; `s_2` and the limit `|z|→1` only use `p_-` and `p_-^*`, which are holomorphic near `r_0≤|z|≤1`. No removable singularity and no condition at infinity are needed.
   (Alternative: compile that module in the store. Then `IsCompact.exists_eqOn_add_tendsto_cocompact` with `V = ball 0 1`, `K = closedBall 0 t_0` gives the splitting.)

## Minor
5. **M10 step 5, the maximum principle.** The text names "Mathlib's maximum principle for harmonic functions". I did not find one in Mathlib. Tau Ceti has it, compiled: `TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd` (`TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison`) and `TauCeti.le_of_laplacian_nonneg_le_frontier` (`….WeakMaximumPrinciple`). Together with `AnalyticAt.harmonicAt_log_norm` they cover (i) on `closedBall 0 r_1` and (ii) on `r_0≤|z|≤s`, `s→1`, including the term `a|ε|²log|z|`.
   Delete the paragraph on `exp` and rational powers.
6. **M10, order of the constants.** It is consistent, but write it once at the start: `F,ρ` → `t_0` → `r'<t_1<r_0<r_1<t_2<t_3<r` → `δ,M` → `C` (steps 3 and 4, independent of `a`) → `λ=½(log r_0+log r_1)`, `L=log r_1-log r_0` → `a=4(C+1)/L` → `ε_0`. This `a` satisfies both conditions: at `|z|=r_0` one needs `C-aL/2≤-1`; for `log|z'|-λ≥L/4` one needs `aL/4-C≥1`.
7. **`IsExteriorMap.exists_forall_mem`**: the conclusion `∃ r < 1` allows `r ≤ 0`, where the case `z = 0` uses the junk value `F 0`. It is true, but every use wants `0 < r`. Better:
   ```lean
       ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z, r < ‖z‖ → ‖z‖ < 1 → F z ∈ U
   ```
   (It follows from the present form with `max r (1/2)`; checked.)
8. **Translation of the capacity.** M09 uses it as a private lemma. It is a basic fact, true for every set; make it public in `Chebyshev.lean`: `lemma logCapacity_image_add (K : Set ℂ) (a : ℂ) : logCapacity ((fun z ↦ z + a) '' K) = logCapacity K`. M27 needs the analogue for complex conjugation.
9. **`logCapacity_mono`, `logCapacity_filledHull`**: true also for the empty set (`logCapacity ∅ = 0`, `filledHull ∅ = ∅`), so the nonemptiness hypotheses are not needed for the truth. They are used by the natural proof (`csSup_le_csSup`). Keep them.
10. **`isExtremalMap_unique`**: `h0` and `hne` follow from `hf` (for `E = ∅` the maps `f(z)=Mz` show that there is no extremal map). Harmless and faithful.
11. **M11 step 3**: say that the circle must satisfy `t>|z_0|`, and that M10 is used with `N=ℂ∖{w_0}`; in step 4, `N=ℂ∖{w_1}`.
12. **M11 step 4, `filledHull K_1 = O`**, shorter: `subset_filledHull_of_frontier_subset` with `S=closedBall w_1 δ`, whose frontier is in `K_1`, gives `O⊆filledHull K_1`. Conversely `K_1⊆O` and `filledHull_mono` give `filledHull K_1⊆filledHull O=O`.
13. **Definition of the capacity.** Tau Ceti has `TauCeti.logarithmicCapacity` (energy, values in `ℝ≥0∞`). The project uses the Chebyshev constant, which is equal to it on compact sets (Fekete–Szegő). This is legitimate, and `logCapacity_eq_conformalRadius` fixes the meaning on continua. Say in the docstring of `logCapacity` and in NOTEBOOK item 1 why the library definition is not used.

## What was checked
**Defs.** `logCapacity`: the exponent is a real division; the index type is nonempty; `sSup` is the maximum for compact `K≠∅`. All uses are on compact sets, so the junk value for unbounded sets does not matter. `IsExteriorMap`, `omitted`: independent of `F 0` and of the values outside the disc; `c` is determined by `F`. `deriv F` is only used in the open set `D*`, and `deriv f 0` at an interior point. `E={a}`: the only extremal continuum is `{a}`, capacity `0`.

**M06.** `μ=h_1ε²/\bar c`, `det T=1-|μ|²`, `|A|≤π|c|²ε^{-2}+O(ε)`, area `π|c|²(ε^{-2}-1)+π|h_1|²(1-ε²)`: correct. Coefficient `-k'(0)/k(0)²` of `1/φ`; `a_2'=a_2+a_1²/(w-f(0))`; the factor `4` with `iteratedDeriv 2`; `(4+2r)/(1-r²)` and its integral `r/(1-r)²`: correct.

**M07.** `isContinuum_omitted` (nonempty, not a point, connected), `exists_forall_mem`, `exists_forall_lt_norm`, `φ'(0)=d/c`, `isExteriorMap_inv` (also with `0⁻¹=0`), `isAdmissibleMap_inv` (needs `0∉E`, assumed): correct.

**M08.** `H(0)=c^n`; `∮q(F)F'/(F-w)=-2πi q(w)`; `L_r>0`, so `L_r^{1/n}→1`; residue `R\bar u` in the uniqueness of the conformal radius: correct.

**M09.** The direction of all the inequalities, Hurwitz for `f_k-a_k`, the reduction `E=insert 0 (E_1^{-1})`: correct. `hE.Finite` is necessary in `exists_isExtremalMap_aux` (`E={1/k}` has no competitors).

**M10.** Signs: with `Φ=ρ(F)/(zF')`, `ζ_ε=z(1+εΦ)+O(ε²)`, `s_1(ζ_ε)-s_2=-Re(εΦ)+Re(εp_+)+Re(εp_-)+O(ε²)=O(ε²)`; `s_2=0` on `|z|=1`; the value at `0` in (i) is `log|c_ε/c|+Re(εB)`. Tests with `K=[-2,2]`, `F=z+1/z`: `ρ=w-2` gives `B=-1` and `log|c_ε/c|=log|1+ε|`; `ρ=w³` gives `B=-4` and, for real `ε`, `log(1+4ε)`. Both agree with `log|c_ε/c|=-Re(εB)+O(ε²)`.
Uniformity: `C` depends only on `F,ρ` and the radii, because `V_ε(F z)-F z=ερ(F z)` on a compact annulus; nothing depends on `K_ε`. Step 5: `λ<0`, so the limit at the circle is `a|λ||ε|²`; the chain (iii), (iv) gives `m_1≤m_2-|ε|²` and `max_{|z|=r_0}≤m_2-2|ε|²`; `m_1`, `m_2` are finite; so `m_2≤a|λ||ε|²` for `ε≠0`. Correct. `K_ε` is nontrivial because `logCapacity K_ε≥‖c‖>0`. `E=∅` makes `hmin` false (take a point), so the statement is not contradicted.

**M11.** `Q=c^{m-2}z^{2-m}+…`; `P` is monic of degree `m-2`; `ρ(F)/(z²F')=Q F'/(F-w_0)`; residues `P(w_0)(1-1)` and `R(z_0)-R(0)` (also numerically); `K_1` is a continuum with the same hull; `-2πi P(w_1)`; `int O∖E` is infinite; `K=O`: correct. Test: `E={-2,2}`, `F=z+1/z`, `F²-4=(zF')²`.

**Main.** `logCapacity_eq_conformalRadius` (uniqueness of `R` with existence for `R=cap K`, so `R=cap K`; `f^{-1}→∞` at `∞` by injectivity and the open mapping theorem), `existsUnique_isExtremalContinuum` (including one point), `exists_isExtremalMap`, `isExtremalMap_unique` (also at `z=0`): true and faithful to Problems 1, 2 and Theorem 1.1.

## NOTEBOOK candidates
* p. 153, "This provides an equivalent formulation of Problem 1": the sets of points are not the same. Problem 2 for `{a_i}` is Problem 1 for `{0}∪{1/a_i}`, after a translation that puts one of the points at `0` and an inversion; `n` points of Problem 2 are `n+1` of Problem 1. The two statements use the same letters `E`, `n`.
* p. 154, Theorem 1.2: `n≥2` is needed (`n-2` factors), and the points must be distinct.
* NOTEBOOK item 3 is too strong. For maps with `g(∞)=∞` the usual derivative at `∞` is taken in the coordinate `1/z`, so `g'(∞)=lim z/g(z)=1/c`, and "maximizes `g'(∞)`" is correct in that convention. Say: "with `g(z)=cz+…`, the extremal `g` minimizes `|c|`; the paper's `g'(∞)` must be read as `1/c`".
* Simplification: the variational formula needs no kernel theorem and no smoothness of `K`; two circles and the maximum principle suffice (M10).
