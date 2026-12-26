# Blueprint: *The Pólya–Tchebotaröv problem* (J. Ortega-Cerdà, B. Pridhnani)
Authoritative text: the printed article, Contemp. Math. 505 (2010), 153–170. Statements: `PolyaTchebotarev/Defs.lean` and `PolyaTchebotarev/Main.lean`; for Lemmas 3.1 and 3.2 also `Gluing/Defs.lean` and `Gluing/Counterexample.lean`.

## Strategy
The central object is the *exterior welding* `F(z)=c/z+h(z)`: conformal in the disc, with a pole at `0`, continuous on the closed disc, and with `F∘τ=F` on the circle for the involution `τ` of a nested partition. `f=1/F` is the map of the paper.
1. **Existence of the welding** (M01–M05). The boundary function is found by an orthogonal projection (M02), it is continued across the arcs (M03), it is continuous at the vertices by a length–area argument (M04), and it is injective by an open–closed argument (M05). The paper uses instead a gluing lemma for quasisymmetric
   identifications (Lemma 3.1), whose statement is not correct and whose tools (Beurling–Ahlfors extension, measurable Riemann mapping theorem) are not available.
2. **Capacity** (M06–M09): Koebe's theorems, exterior maps, capacity = conformal radius, the equivalence of the two problems, existence of the extremal objects.
3. **Extremal continua are weldings** (M10–M15): variation of the capacity, Goluzin's differential equation, the local structure, the partition. **Weldings are extremal and unique** (M16, M17): the quadratic differential and a comparison of areas. The paper quotes these theorems of Laurentiev and Goluzin; here they are proved.
4. **Consequences** (M18–M21) and **Section 5** (M22–M27). M28 collects the main theorems.

## Modules and dependencies
| | file | depends on | paper |
|---|---|---|---|
| M01 | Welding/Partition | Defs | Def. 2.2 |
| M02 | Welding/Hilbert | M01 | replaces Lemmas 3.1, 3.2 |
| M03 | Welding/Crossing | M02 | |
| M04 | Welding/Vertices | M03 | Thm 2.3 |
| M05 | Welding/Univalence | M04 | Thm 2.3 |
| M06 | Capacity/Koebe | – | quoted |
| M07 | Capacity/Exterior | M06 | Section 1 |
| M08 | Capacity/Chebyshev | M07 | Section 1 |
| M09 | Capacity/Problems | M08 | Problems 1, 2 |
| M10 | Extremal/Variation | M09 | quoted (Goluzin) |
| M11 | Extremal/Goluzin | M10 | Thm 1.2 |
| M12 | Extremal/BoundaryExtension | M11 (M04) | |
| M13 | Extremal/LocalModel | M12 | Remark 1.3 |
| M14 | Extremal/Crossing | M01, M07 | |
| M15 | Extremal/Extraction | M13, M14, M05 | Thm 1.1 |
| M16 | Extremal/QuadraticDifferential | M05 | |
| M17 | Extremal/LengthArea | M16, M09 | Thm 1.1 |
| M18 | Extremal/Laurentiev | M15, M17 | Thm 1.1 |
| M19 | Extremal/Trajectories | M15 | Thm 1.2 |
| M20 | Extremal/Equation | M18 | (4.1), (4.3) |
| M21 | Extremal/Continuity | M18 | Remark 4.1 |
| M22 | Applications/Makai | M06 | Thm 5.1 |
| M23 | Applications/Bessel | Defs | |
| M24 | Applications/TestFunction | M23, M22 | Lemma 5.2 |
| M25 | Applications/BrownianStopping, Applications/ExitTime | Defs | Lemma 5.3 |
| M26 | Applications/Lifetime | M22, M24 | (5.2) |
| M27 | Applications/SixPoints | M18 | Prop. 5.4 |
| M28 | Main | all | |
| M29 | Gluing/ | M01, M03, M04, M14 | Lemmas 3.1, 3.2: counterexamples and corrected version |

## Not formalized
* The correspondence between trees embedded in the plane (Definition 2.1) and nested partitions, up to homeomorphisms of the plane: the paper describes it informally, and the theorems are stated for partitions.
* The proof of Theorem 2.3 by successive gluing. Lemmas 3.1 and 3.2 are false for quasisymmetric identifications; M29 proves this and a version for bi-Lipschitz ones (added on 26 December 2026; only `Main` uses it).
* The numerical part: the algorithm of Section 4, the inradius of the domains of Section 5.2, the bounds of Section 5.3, for which the paper has no error analysis, and its sufficient condition `|q|≥R-1` (p. 168); the numerical bounds quoted from the literature (`1/4≤a<π²/4`, `0.619<a<2.13`, `1.584<b<3.228`, those of `𝒰`) and the remark on convex domains.
* The harmonic symmetry of the arcs of `D_{w₁,w₂,R}` (p. 165). Equation (4.2) is (4.1) for two points and is not stated again.

Guides: `GUIDE_review.md`, `GUIDE_impl.md`, `GUIDE_quality.md`.
