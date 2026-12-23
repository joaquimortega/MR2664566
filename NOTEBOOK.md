# Notebook: mistakes, clarifications and simplifications
Pages of the printed article (Contemp. Math. 505, 153–170).

## Mistakes and imprecisions of the paper
1. **p. 153, Problem 1.** The complement of a continuum in the sphere need not be simply connected; the conformal map is defined in the component that contains infinity. A continuum with one point has capacity `0` and there is no map onto `|w|>R`, `R>0`. In Lean the capacity is the Chebyshev constant, and `logCapacity_eq_conformalRadius` identifies it with the conformal radius.
   The equivalence of the two problems changes the points: Problem 2 for `{a_i}` is Problem 1 for `{0}∪{1/a_i}`.
2. **Theorem 1.1.** `0∉E` is needed. The statement that the points `a_i` and `∞` are end points of `n+1` different arcs is false for points on a line through the origin: for `E={1,2}`, `Γ=[1,∞]` and `2` is interior; for `E={1,-1}` infinity is interior. True: all of them are among the images of the cut points, the free ends are in `E∪{∞}`, and at any other vertex at least three arcs meet.
3. **Theorem 1.2.** With `g(z)=cz+…` the extremal `g` *minimizes* `|c|` (the capacity); "maximizes `g'(∞)`" is correct only if the derivative is taken in the coordinate `1/z`, `g'(∞)=1/c`. The points must be different and `n≥2`. The domain of `g` is the exterior of the closed disc. A number `b_j` may be equal to a given point `a_i`; Remark 1.3 is for `b_j` different from the `a_i`.
   **Remark 1.3**: if `b` is one of the given points and `m` arcs end there, the factor `g-b` appears `m-1` times, not `m-2` (`localOrder`).
4. **Theorem 2.3, uniqueness.** One must say which cut point is sent to infinity: `z/(1-z)²` and `z/(1+z)²` are welding maps for the same partition and are not related by `az+b` (`exists_welding_not_affine`).
5. **Lemma 3.1.** Not correct for general quasisymmetric identifications: for `τ(x)=-x²` near the common point, the two sides are not comparable and the glued end is a disc and not a point; the extension that is linear outside the intervals is not quasisymmetric either if `τ` is not comparable to a linear map at the other end points,
   and this happens in the induction, where the new identification behaves as `x²`. Also: "since `τ` is asymmetric" should be "quasisymmetric", "Laplace–Beltrami equation" should be "Beltrami equation", and in the induction "one less than in `Π_1`" should be "in `Π`".
   **Lemma 3.2** asks too much: `f(0)=0`, the end point at `1` and `f'(0)>0` cannot be required together (the maps are determined up to `w↦aw`, and the end point fixes `a`).
   **Pp. 155–156.** Cutting a pair of intervals in two pairs gives another nested partition with the same `τ` and the same map, so only `τ` is determined by the map (`IsWelding.refl_unique`), not the partition. In Definition 2.2 (2), "no nested pairs" means that no two pairs cross, and the caption of Figure 1 uses "nested" with the opposite meaning (left: crossing pairs, not allowed). The length `1/2` in Definition 2.1 and "one half of the harmonic measure" in Remark 2.4 suppose that the length of the circle is `1`.
   **Remark 2.4**: the set of points of the extremal problem must be specified: the finite images of the leaves (there is at least one), or a finite set between this one and `Γ`. The continuum of a graph is unique only up to a rotation and a dilation. "Endpoints in the points `z_1,…,z_n`" should be "the end points are among them". In (3) of Theorem 1.1 the equality of the lengths must hold for every subarc.
6. **Equation (4.1).** If infinity is not an end point of `Γ` some of the `b_j` are infinite, and there are fewer than `n-1` factors.
7. **Section 4.1.** `z'(0)=f'(0)e^{iα}`, `z(1)=f(e^{iα})` should have `γ`. The figure and the equations are for a vertex of order three, that is for `a_1/a_2` not real.
8. **Section 4.2.** `β_1^2` is twice in the list of unknowns; the second one is `β_2^2`. In the second configuration, in the equation of the point of the real axis, `(α_3+β_3^2)/2` should be `(α_3+β_2^1)/2` (with `β_3^2` the equation holds only if the arc `(β_3^2,β_2^1)` is shorter than `(β_2^1,α_3)`). There `j=1,2,3`, and `k≤3` for `j=2,3`. The two types of p. 161 are not all the cases: for points near a segment, `a_3` may be interior to an arc of the real axis, and the two vertices may coincide; Proposition 5.4 is not affected.
9. **Section 5.** In Proposition 5.4 `w_j≠0` holds because `0` is in the domain (the Lean statement does not need it), and `R>2` is enough. In Theorem 5.1 the constant must be positive. "The unit disc of radius `R_D`" → "the disc of radius `R_D`"; "contains discs of radius less that `𝒰|f'(0)|`" → "discs of every radius less than".
10. **Section 5.2.** `w_2` is in `C_2∩C_3` (printed `C_1∩C_2`). "`dist(z,T)≤1`" should be the distance to the slit, which begins at `2e^{iπ/3}`, and not to the half line; the few other points at distance `≤1` from the half line are in `D_{w_1}`. For the points with `y≤1` one needs `x≥1`; those with `x<1` are in the discs of radius one centred at `1` and `2e^{iπ/3}`.
   The disc `D(0,R)` must have `R>2` (printed `R>1`; p. 165 has `R>4`), as the slits start at `2` times the cube roots of `-1`.
11. **Section 5.3.** "`|q|≥1-R`" should be "`|q|≥R-1`".

## Changes in the proofs
* **The corrected paper** (`fixed/`) replaces the proof of Theorem 2.3 by a short one: the closed disc glued by `τ` is a compact simply connected Riemann surface (chart `e^{-2πij/m}(log(ζ_j/z))^{2/m}` in the `j`-th sector at a vertex with `m` arcs), and the uniformization theorem gives the map. This theorem is not in the libraries, so the Lean proof is another one:
* **Theorem 2.3** is proved by a linear problem in a Hilbert space instead of quasiconformal gluing (reasons: item 5; the measurable Riemann mapping theorem is not available). The theorem is proved in full.
* **Theorems 1.1 and 1.2** are quoted in the paper from Laurentiev and Goluzin. They are proved here: Goluzin's variation with an explicit comparison of harmonic functions (M10), and extremality of weldings with a comparison of areas (M17).
* **Uniqueness** in Theorem 2.3: a compact set of the plane with finite frontier is finite; no removability theorem is needed.

## Simplifications
* The projection argument (the shadow of a compact set is the shadow of its frontier) replaces topological arguments at the vertices (M04) and gives the continuity up to the boundary (M12).
* Remark 4.1 follows from the upper semicontinuity of the Chebyshev constant and normal families (M21).
* Inequality (5.2) follows from Koebe's theorem and one integral, with `b=32` (M26): `|F'(z)|(1-|z|²)≤4R_D` gives `(1-|z|)/(1+|z|)≤exp(-|F(z)-F(0)|/(2R_D))`.
* Theorem 5.1 with `a=1/16`: Koebe's theorem and Hardy's inequality in the disc (M22).
