# Referee rv3: extremal continua (M12–M19; in `Main.lean`: `IsExtremalMap.structure`, `isExtremalMap_iff_isWelding`, `IsWelding.isExtremalMap`, `goluzin`; `HasAnalyticArcs`, `goluzinQ`, `IsCriticalTrajectory`)
Read: PDF pp. 153–159, `Defs.lean`, `Main.lean`, the eight modules with their blueprints, the statements and blueprints of M01, M03–M05, M07–M11, M28, NOTEBOOK.

**Version reviewed**: commit `dcebc84`. The working tree changed during the review. In the current tree the statements of `Extremal/` in my scope are the same; `h0` is already removed from the theorems of `Main.lean` (finding 10) and the library name of M12 is already corrected (first part of finding 3). The scratch files refer to `dcebc84`: in `rv3_b.lean` delete the argument `h0` of `isExtremalMap_iff_aux` to use them with the new statements.

**Checked by machine** (`scratch/rv3_*.lean`; the module statements are used as black boxes, so this tests the interfaces and not the modules):
* `rv3_b.lean`: complete derivations of `IsExtremalMap.structure`, of `⇐` of `isExtremalMap_iff_isWelding` and of `IsWelding.isExtremalMap` from M01, M05, M07–M09, M18. No error. It contains the missing step of finding 1.
* `rv3_c.lean`: `IsExtremalContinuum.exists_isExteriorWelding` (M18) from M11, M12, M13, M15; and `goluzin` from M07, M09, M11, M12, M13, M19. No error; one `sorry`, the simple pole of `u ↦ g(1/u)` for an arbitrary `g`, which I checked by hand (finding 9).
* `rv3_a.lean`, `rv3_e.lean`: library names, and replacements for those that do not exist.

All the rest was derived by hand. I did not check numerically any nontrivial partition.

## Verdicts
| module | statements | written proof |
|---|---|---|
| Defs (`HasAnalyticArcs`, `goluzinQ`, `IsCriticalTrajectory`) | correct | – |
| M12 BoundaryExtension | correct | correct; one library name wrong (3) |
| M13 LocalModel | correct | correct; order of choices (6) |
| M14 Crossing | correct; one redundant hypothesis (2) | correct; library lemma to name (4) |
| M15 Extraction | correct | correct; library names wrong (5) |
| M16 QuadraticDifferential | correct | correct; small precisions (7) |
| M17 LengthArea | correct | correct |
| M18 Laurentiev | correct | correct |
| M19 Trajectories | correct | correct; dependencies (8) |
| Main, 4 theorems | correct; redundant hypotheses (10) | **gap in `IsWelding.isExtremalMap` (1)**; the other three complete |

No blocker. All the statements can be frozen as they are.

## Findings
**1. `IsWelding.isExtremalMap` (M28 sketch) — major (proof; the statement is true).** The set `E={a | ∃ζ∈leafPoints, fb ζ=a}` must be *nonempty*: `isExtremalMap_iff_isExtremalContinuum`, `isExtremalMap_iff_aux` and `isExtremalMap_iff_isWelding` all have the hypothesis `E.Nonempty`, and for `E=∅` no map is extremal (if `f` is a competitor for `∅`, so is `λf` for every `λ>0`). The sketch does not mention this. Text to add:

> *`E` is not empty.* Let `F` be the exterior welding `1/f` (M18). If every leaf is sent to `∞`, then `F=0` on `leafPoints`, which is not empty (M01), so `0∈F(circle)=omitted F` (M05 `image_sphere`). By M18 `isExtremalContinuum` with `E={0}`, `omitted F` is extremal for `{0}`, so `‖c‖=logCapacity(omitted F) ≤ logCapacity {0}=0` (M08), and `c≠0`: contradiction. `E` is finite by `leafPoints_finite`, and `0∉E` since `fb≠0` on the circle.

The Lean proof is `finite_leaf_nonempty` in `scratch/rv3_b.lean`, followed by the whole theorem; it can be copied.

**2. `IsExteriorMap.not_crossing`, `IsGoluzinMap.image_sphere`, `IsGluedMap.image_sphere` — minor (redundant hypothesis, duplicate).** `hsphere` follows from `h`, `hcont`, `hint`: the proof of `image_sphere` in M12 uses only that `F` is an exterior map, continuous, with `interior (omitted F)=∅`. Proposal: put in M07
```lean
theorem IsExteriorMap.image_sphere {F : ℂ → ℂ} {c : ℂ} (h : IsExteriorMap F c)
    (hcont : ContinuousOn F (closedBall 0 1 \ {0})) (hint : interior (omitted F) = ∅) :
    F '' sphere 0 1 = omitted F
```
derive `IsGoluzinMap.image_sphere` from it, and delete `hsphere` from `not_crossing`. The hypothesis `h0` of `not_crossing` is not necessary for the truth, but the proof uses it and M15 can always satisfy it: keep it.

**3. M12 `exists_continuousOn` — minor.** `IsDenseInducing.continuousOn_extend` does not exist. Use `continuousOn_extendFrom` with `A=ball 0 1\{0}`, `B=closedBall 0 1\{0}`, `G=extendFrom A F`, and `extendFrom_extends` for `EqOn G F A`: only the limit at each point of the circle is needed (Cauchy criterion from the estimate `2lη+C_ηκ`). For the measure use `addHaar_image_le_lintegral_abs_det_fderiv` on the open set of parameters where `|F-b_i|>η` for all `i`. Also say why `M` is finite: `F` is injective and maps a neighbourhood of `0` onto one of `∞`, or M07 `exists_forall_mem`.

**4. M14, step 2 — minor.** "A convex open set without `0` is connected" has no direct lemma in Mathlib. `TauCeti.Geometry.Manifold.Connected` has it, but its `.olean` is not in the shared build. A proof with built modules (`IsPreconnected.sdiff_of_isDiscrete`, `exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source`) is the first example of `scratch/rv3_e.lean`; it compiles.

**5. M15, step 5 — minor.** `Finset.card_involution…` and `Function.Involutive.card_fixedPoints` do not exist. Use `Finset.sum_involution` for the constant `1` in `ZMod 2` (second example of `scratch/rv3_e.lean`, compiles) or `Equiv.Perm.two_dvd_card_supportFinset`. The case `N=1` needs no special treatment: it gives `k'=k`, excluded by the midpoint argument, where `I_0` has length `2π` and `cis` is a homeomorphism of `I_0` onto the circle without a point.

**6. M13 `ncard_preimage` — minor (order of choices).** `localDegree_card` needs a fixed ball on which `w_0` is the only zero of `S` and `S'≠0` outside `w_0`, and gives `δ` afterwards. Write: first choose the neighbourhoods of the `ζ_i` where `S(F z)=log²(z/ζ_i)`, pairwise disjoint; then `r` such that `W=ball w_0 r` satisfies the two conditions above and `F z∈W`, `z∈X̄`, implies that `z` is in one of these neighbourhoods; then `δ`; then `0<x<δ` so small that `ζ_ie^{-√x}` is in its neighbourhood and in `F^{-1}(W)`.

**7. M16, step 2 — minor.** (a) "Near the end `α_k` or `α_{k+1}`" must be read with `|t|` less than half the length of the shortest arc, so that the end is determined. (b) For the node `cis α_0` the two arcs are `I_0` and `I_{2n-1}` (use `exists_node_eq_cut` for the upper ends). (c) The equality at the corresponding ends, `F(cis(refl k α_k))=F(cis α_k)`, is the glue identity extended to the closed arc by continuity; the same private lemma is `glue_closed` in M28. Put it once, in M05:
```lean
theorem IsGluedMap.glue_closed (h : IsGluedMap P F c) (k : Fin (2 * n)) {θ : ℝ}
    (hθ : θ ∈ Icc (P.cut k.castSucc) (P.cut k.succ)) : F (cis (P.refl k θ)) = F (cis θ)
```

**8. M19 — minor.** The dependencies are also M05 (`exists_continuation`, `exists_analytic`) and M12 (`image_sphere`). In `omitted_eq_iUnion` the factor of the parametrization is missing: `Q(γ_k)γ_k'²=(α_{k+1}-α_k)²`, positive.

**9. M28 `goluzin` — minor.** For an arbitrary `g`, write: `φ(u)=1/g(1/u)` is holomorphic near `0`, `u≠0`, and tends to `0`; it extends by `φ(0)=0`, and is injective near `0`, so `φ'(0)≠0`. Hence `u·g(1/u)=u/φ(u)→d:=1/φ'(0)≠0`, and `g(1/u)-d/u` is `o(1/|u|)`, so removable at `0` (`Complex.differentiableOn_update_limUnder_of_isLittleO`).

**10. Redundant hypotheses in `Main.lean` — minor.** `IsAdmissibleMap E f` implies `0∉E` (`f 0=0`), so `h0` is redundant in `IsExtremalMap.structure`, `isExtremalMap_iff_isWelding`, and in every theorem that has `hf : IsExtremalMap E f` or `IsAdmissibleMap E f`. In `isExtremalMap_iff_isWelding` also `hne` is redundant: for `E=∅` both sides are false (finding 1). They are harmless, since they are the hypotheses of the paper; if they stay, the proofs must use them (M09 does). They need not be changed.

## Verification of the critical points
* **`ncard_preimage`.** For small `x>0` the solutions of `S(w)=x` near `w_0` are the values at `z` with `log(z/ζ_i)=±√x`, and `|z|≤1` leaves `ζ_ie^{-√x}`: one for each preimage, different by injectivity. So `N=m`. Consistency: with `V=E∪roots(P)`, `∑_{V}localOrder=2(|V|-1)`, the number of ends of edges of a tree with vertices `V`. This confirms that the number of nodes is even.
* **`exists_partner`.** Equal signs would give `F(ζ_0e^{-ε})=F(ζ_1e^{-ε})`; so the signs are opposite and the identification reverses the orientation. Correct.
* **`localOrder_eq_one_of_even`.** `Λ(x)=F(ζ_0e^{-√x})` is continuous across the slit exactly by the hypothesis; the slit is contained in a line, and `TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap` applies. `S∘Λ=id`. Correct.
* **`not_crossing`.** Correct: `p∉F(D*)`, so the curve is simple; `p'≠p` and `p'∈O`, so `p'` is not on it; `W` is connected and dense in the complement of the curve. The two sides follow from the sign of `cos(θ-(θ_1+φ_1)/2)-cos((φ_1-θ_1)/2)`.
* **Extraction.** The lift `θ↦s-θ` is right, with `s=α_k+α_{k'+1}`, which is `refl`. Both cases of nestedness satisfy the hypotheses of M14, with the order `φ_2<θ_1<θ_2<φ_1<φ_2+2π` in the second one.
* **M16.** `q=S'²/(4S)` has order `m-2`; `m=1` forces one preimage, which is then a leaf. Correct also for `n=1` (`q=1/(w²-4)` for `z+1/z`).
* **M17.** `F^{-1}(G(D_ε))⊆{|u|≥κε}` for `κ<|c|/|d|`; so `log(1/ε)≤log(1/(κε))`, `κ≤1`. The direction of the inequality is the one of the statement. The equality case is correct.
* **M18 `isExtremalContinuum`.** The case of a trivial competitor is correctly excluded with short segments.
* **Trajectories at a point of `E` and `B`.** If `p∈E` has multiplicity `k` in `B`, `localOrder=k+1`; for `k=1` the reduced `Q` is regular at `p`, but `goluzinQ=0` at `p` in Lean, so no trajectory crosses `p`, and the two arcs that end at `p` are critical trajectories. The argument of M19 covers this case since `S` has order 2 there.

## Attempts to refute the statements
* `E` of two points: `P=1`, `B=0`, two nodes, `n=1`, `K` a segment. All the statements hold.
* `E={0,1,2}`: `B={1}`, orders `1,2,1`, `n=2`; no `b∉E`; `K=[0,2]` is the union of the closures of the four trajectories from `0,1,1,2`.
* `E={1,i,-1,-i}`: `B={0,0}`, `count+2=4` points of the circle over `0`; `n=4`.
* `E={1,2}` and `E={1,-1}` in Problem 2: `2`, respectively `∞`, is a node that is not a leaf; the statement of `structure` allows it.
* `n=0`: `NestedPartition 0` is empty. The value `F 0` never appears: `omitted` and all the statements use the punctured disc.
* `E={a}` in `goluzin`: excluded by `hE`, and it must be, because there is no map `g`.

## Faithfulness
`structure` and `isExtremalMap_iff_isWelding` are Theorem 1.1 with the necessary corrections (NOTEBOOK 2). The condition "at least three nodes with this value" is the number of arcs that end at the vertex. `goluzin` is Theorem 1.2 with Remark 1.3; the set of critical trajectories includes initial pieces of trajectories, which does not change the union of the closures.

## Candidates for NOTEBOOK.md
* **p. 154, Theorem 1.2.** `n≥2` is necessary: for one point `K` is a point, and there is no map `g`.
* **p. 154, Remark 1.3.** If `b` is one of the given points and `m` arcs end there, the factor `g-b` appears `m-1` times, not `m-2` (`localOrder`).
* **p. 157, Remark 2.4.** The set of points of the problem must be specified: the finite images of the leaves (there is always at least one), or any finite set between this one and `Γ`. So the graph does not determine the set of points: the vertices of order 2 of the collinear case are lost in Definition 2.1.
* **p. 155–156.** "Endpoints in the points `z_1,…,z_n`" should be "the end points are among `z_1,…,z_n`".
* **p. 154, (3) of Theorem 1.1.** The equality of lengths must hold for every subarc; this is what gives the reflection `τ`.
* **Simplification.** The number of points of the circle over the vertices is `2(|V|-1)`, by the count of M13.
