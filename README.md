# Formalization of Ortega-Cerdà and Pridhnani, *The Pólya–Tchebotaröv problem* (2010)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, B. Pridhnani, *The Pólya–Tchebotaröv problem*, in: Harmonic Analysis and Partial Differential Equations, Contemp. Math. **505** (2010), 153–170. MR2664566. [arXiv:0809.2483](https://arxiv.org/abs/0809.2483).

The formalization was directed by J. Ortega-Cerdà, one of the authors of the paper.

The Pólya–Tchebotaröv problem asks for the continuum of least logarithmic capacity that contains a given finite set `E` of the plane. Equivalently, one looks for the conformal map `f` of the disc into the complement of a finite set, with `f(0) = 0`, that has the largest `|f'(0)|`.
The paper describes all the solutions by a combinatorial object, a partition of the circle in pairs of intervals of equal length that do not cross: the extremal maps are the maps that glue each interval with its pair. It also gives a method for the computation of the solutions
and applications to the fundamental frequency of a domain, to the lifetime of Brownian motion and to the Bloch–Landau constant.

## What is proved

The results below have complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The theorems that the paper quotes (Laurentiev's theorem, Goluzin's theorem, Makai's theorem, the results of
Bañuelos and Carroll) are proved too.

| Paper | Lean (namespace `PolyaTchebotarev`) |
|---|---|
| p. 153: the capacity of a continuum with more than one point is its conformal radius | `logCapacity_eq_conformalRadius` |
| p. 153: Problems 1 and 2 are equivalent | `isExtremalMap_iff_isExtremalContinuum` |
| Problems 1 and 2: existence and uniqueness | `existsUnique_isExtremalContinuum`, `exists_isExtremalMap`, `isExtremalMap_unique` |
| Theorem 1.1 (Laurentiev), corrected | `IsExtremalMap.structure`, `isExtremalMap_iff_isWelding` |
| Theorem 1.2 (Goluzin) and Remark 1.3 (for `b` not in `E`) | `goluzin` |
| Theorem 2.3: the welding map of a partition | `exists_welding`, `welding_unique`; `exists_welding_not_affine` shows that the point sent to infinity must be fixed |
| Lemmas 3.1 and 3.2 are false as printed, for quasisymmetric identifications | `not_exists_gluing_of_isQuasisymmetricOn`, `not_exists_welding_of_isQuasisymmetricOn` |
| Lemmas 3.1 and 3.2, corrected: for bi-Lipschitz identifications | `existsUnique_discWelding`, `existsUnique_arcWelding` |
| Remark 2.4: welding maps are extremal, and conversely | `IsWelding.isExtremalMap`, `IsWelding.refl_unique`, `isExtremalMap_iff_isWelding` |
| Equations (4.1) and (4.3), with the number of parameters | `IsExtremalMap.differentialEquation`, `eqOn_of_differentialEquation` |
| Section 4.1: the equations for three points | `threePoint_system` |
| Section 4.2: symmetric sets; the equations for six points | `IsExtremalMap.symmetric`, `sixPoint_system_one`, `sixPoint_system_two` |
| Remark 4.1: continuity in the points | `tendsto_isExtremalMap` |
| Theorem 5.1 (Makai), with the constant `1/16` | `makai` |
| Lemma 5.2: the first eigenvalue and the coefficients | `isLeast_besselZero`, `dirichletEigenvalue_mul_le`, `dirichletEigenvalue_le` |
| Lemma 5.3: the expected lifetime and the coefficients; the disc | `lintegral_exitTime`, `lintegral_exitTime_ball_eq` |
| (5.2): the expected lifetime and the inradius, with the constant `32` | `lintegral_exitTime_le` |
| (5.3), (5.4): the Bloch–Landau constant | `blochLandau_mul_le`, `blochLandau_div_inradius_le` |
| Proposition 5.4: the derivative at the origin of the conformal map onto the domains with symmetry of order three, and the capacity for six points | `proposition_5_4` |

Not formalized:

- the correspondence between PT-graphs and partitions (Section 2). The combinatorial object in Lean is the partition;
- the proof of Theorem 2.3 by successive gluing (Section 3), with quasiconformal maps. The theorem has another proof;
- the numerical method and its results (Sections 4 and 5.3), the geometric construction of Section 5.2, for which the paper has no error analysis, and the numerical bounds quoted from the literature.

## Errors found in the paper

The main ones, with all the details in [`NOTEBOOK.md`](NOTEBOOK.md):

- Lemmas 3.1 and 3.2 are false for general quasisymmetric identifications, for example `e^{ix} ~ e^{-ix²/π}`. They hold for bi-Lipschitz identifications. Theorem 2.3 is true, but in the induction of its proof the extension used in Lemma 3.1 is in general not quasisymmetric (from the second step on). The corrected paper proves the theorem with the uniformization theorem, and the
  formalization with a linear problem in a Hilbert space;
- in Theorem 1.1 the points are not always end points of `n + 1` different arcs: this fails, for example, for two or more points on a line through the origin;
- in Theorem 2.3 the map is unique up to affine maps only when the end point that is sent to infinity is fixed;
- in equation (4.1) there are fewer than `n - 1` parameters if infinity is not a free end of the continuum;
- some misprints in the systems of equations of Section 4.2 and in Section 5.

The corrected paper is [`fixed/polya_tchebotarev_fixed.pdf`](fixed/polya_tchebotarev_fixed.pdf).

## Statements

- The definitions are in [`Defs.lean`](PolyaTchebotarev/Defs.lean) and the statements in [`Main.lean`](PolyaTchebotarev/Main.lean). For Lemmas 3.1 and 3.2 the definitions are in [`Gluing/Defs.lean`](PolyaTchebotarev/Gluing/Defs.lean), and the two counterexamples are in
  [`Gluing/Counterexample.lean`](PolyaTchebotarev/Gluing/Counterexample.lean). Two adjacent arcs are given by the argument `α` of the common end point, their lengths `ℓ`, `m` and an increasing function `s`: `τ(e^{i(α+x)}) = e^{i(α-s(x))}`.
- The logarithmic capacity is the Chebyshev constant. `logCapacity_eq_conformalRadius` proves that for a continuum with more than one point it is the conformal radius of the unbounded component of the complement, as the paper says on p. 153.
- A partition (`NestedPartition n`) is a sequence of `2n + 1` cut points and an involution of the `2n` intervals between them; paired intervals have equal length, and two pairs do not cross.
- The boundary values of the maps are in the Riemann sphere `OnePoint ℂ`.
- The first eigenvalue is the infimum of the Rayleigh quotient of the smooth functions with compact support in the domain, with values in `ℝ≥0∞`.
- The Brownian motion is any process with two independent coordinates that are Brownian motions in the sense of Mathlib, and the exit time has values in `ℝ≥0∞`.

## Proofs

Theorem 1.1, Theorem 2.3 and the corrected Lemmas 3.1 and 3.2 have proofs that are not in the paper: `exists_welding` solves a linear problem in `ℓ²` and proves that the solution is univalent; `goluzin` follows the method of inner variations, with an elementary comparison of harmonic functions; `IsExtremalMap.structure` obtains the partition
from Goluzin's equation; and the converse is a length–area argument. For the corrected Lemmas 3.1 and 3.2 the conformal map is obtained from a linear problem in the space `H^{1/2}` of the circle, a maximum principle and a length–area argument. [`blueprint/README.md`](blueprint/README.md) has the plan and the dependencies of the modules.

## Repository

| Path | Content |
|---|---|
| `PolyaTchebotarev/` | the formalization |
| `PolyaTchebotarevChallenge.lean`, `PolyaTchebotarevSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module |
| `reviews/` | independent reviews: statements and proof documents before the implementation (rv1–rv4), corrected paper (rv5), final statements (rv6), Lemmas 3.1 and 3.2 (rv7, rv8) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- No `sorry`, no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (all the constants of the project were checked), and no hypotheses taken from the literature.
- The build has no warnings, and no linter is switched off.
- [comparator](https://github.com/leanprover/comparator) accepts the 34 main theorems in one run ([`comparator/last_run.log`](comparator/last_run.log)): they are stated exactly as in the self-contained file `PolyaTchebotarevChallenge.lean`, which imports only Mathlib.
- [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md) describes the final quality pass.

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a library of the same author.

```sh
lake exe cache get
lake build PolyaTchebotarev
```
