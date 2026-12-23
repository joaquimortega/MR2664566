# Referee rv6: definitions and main statements

Read: `PolyaTchebotarevChallenge.lean` (all), the printed paper (text of all pages), `README.md`, `NOTEBOOK.md`, `formalization.yaml`, the Mathlib definitions used by the statements, the statement of p. 153 and Section 1 of the corrected paper.
Method: each statement was compared by hand with the paper. Doubts that a machine can decide were tested in `scratch/rv6_a.lean`, `rv6_b.lean`, `rv6_c.lean`; the three files compile without errors. The earlier reviews were not used (only the first lines of rv5 were opened, after the conclusions, for the format). The proofs were not reviewed.

## Verdict
**The definitions and the 30 statements are correct and say what they claim. No blocker.** One major finding: the README gives the constants `1/16` and `32`, and the statements do not contain them. The other findings are minor: two optional improvements of statements, and wording.

## Findings

### Major
1. **`makai`, `exists_lintegral_exitTime_le`: the constants are not in the statements.** The README table says "Theorem 5.1 (Makai), with the constant `1/16`" and "(5.2) …, with the constant `32`"; `formalization.yaml` (`fidelity`) says the same. The statements say only that a constant exists. For (5.2) there is a second reason: `Ω : Type u_1` is inside `∃ b`, so the statement gives one `b` for each universe and not one universal constant (checked with `pp.universes`). The project already has the explicit results (`dirichletEigenvalue_ge`, `iSup_lintegral_exitTime_le`). Replace the two theorems by (both compile, `rv6_b.lean`):
   ```lean
   /-- **Theorem 5.1 (Makai, Hayman)**, with the constant `a = 1/16`: `λ_D ≥ 1 / (16 R_D²)` for every
   simply connected domain `D`. -/
   theorem makai {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
       1 / 16 / inradius D ^ 2 ≤ dirichletEigenvalue D :=
     dirichletEigenvalue_ge hD hs

   /-- **Inequality (5.2)**, with the constant `b = 32`: the expected lifetime of the Brownian motion in
   a simply connected domain `D` is at most `32 R_D²`, for every starting point in `D`. -/
   theorem lintegral_exitTime_le {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℂ} {P : Measure Ω}
       (hB : IsPlanarBrownianMotion B P) {D : Set ℂ} (hD : IsOpen D) (hs : IsSimplyConnected D) :
       ⨆ z ∈ D, ∫⁻ ω, exitTime B z D ω ∂P ≤ 32 * inradius D ^ 2 :=
     iSup_lintegral_exitTime_le hB hD hs
   ```
   The new name must also be changed in the README, `formalization.yaml` and `comparator/`. If the statements stay as they are, the README must say "with a universal constant (the proof gives `1/16`)" and "(the proof gives `32`)".

### Minor: statements
2. **`logCapacity_eq_conformalRadius`: the hypothesis `IsConnected Kᶜ` is not needed.** The paper speaks of any continuum, and `NOTEBOOK.md` (item 1) and the corrected paper use the component of the complement that contains infinity. The README says "the capacity of a continuum is its conformal radius" and "for a continuum it is the conformal radius", which is more than the statement. The general form has a proof of ten lines from the present theorem (`logCapacity_eq_conformalRadius'` in `rv6_c.lean`). Either use it: remove `hc`, add
   ```lean
       {Ω : Set ℂ} (hΩ : Ω = {z | ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)})
   ```
   write `Ω` for `Kᶜ` in the conclusion, and in the docstring "The logarithmic capacity of a continuum with more than one point is its conformal radius: let `Ω` be the unbounded component of the complement; there is a unique conformal map `f` of `Ω` onto …". Or correct the README (finding 5).
3. **`IsExtremalMap.differentialEquation`: `ncard` of an infinite set is `0`.** The equality `B.card + {…}.ncard = E.card` does not say that the set is finite and not empty. Alone it admits `B.card = E.card`, with an infinite set of points sent to infinity. This does not happen, and `structure` with the project lemma `ncard_preimage` proves it (`card_lt` in `rv6_c.lean`). To have it in the statement, replace the last line by
   ```lean
           B.card < E.card ∧ B.card + {ζ ∈ sphere (0 : ℂ) 1 | fb ζ = OnePoint.infty}.ncard = E.card := by
   ```
   and add to the docstring, after "sent to infinity": "(at least one, and finitely many)".

### Minor: docstrings
4. Exact replacements.
   - `proposition_5_4`. "the formulas make sense" is not true for `w_j = 0`: in the paper `φ(0) = ∞`, and in Lean `φ 0` is the finite number `-ψ(1)/|ψ(-8)-ψ(1)|`, because `1 / 0 = 0`. Replace the last sentence by: "In the paper `0 < |w_j| < R`; the statement does not need it (for `w_j = 0` Lean gives a finite value to `φ 0`, which is infinity in the paper, so this case has no meaning in the paper)."
   - `goluzin`, third point. The points of the circle need the continuous extension of `g`, which is in the statement and not in the docstring. Replace by: "one of these maps `g` extends continuously to the closed exterior, with `g (circle) = K`; and if a point `b` which is not in `E` is repeated `k` times, then `b ∈ K` and `g` sends exactly `k + 2` points of the circle to `b`: this is the number of arcs of `K` that end at `b` (Remark 1.3)."
   - `sixPoint_system_one`, `sixPoint_system_two`. The hypotheses are not in the docstrings. Add to both: "Hypotheses: `f(1) = ∞`, and the partition and the map are symmetric with respect to the real axis."
   - `isExtremalMap_iff_isExtremalContinuum`. The set `E` may be infinite. Replace "for `a₁, …, a_m`" by "for a nonempty set `E`" and "for `0, 1/a₁, …, 1/a_m`" by "for `{0} ∪ {1/a : a ∈ E}`".
   - `IsWelding.refl_unique`: "cut points of any of them" → "cut points of either of them".
   - `eqOn_of_differentialEquation`: "has only one analytic solution" → "has only one analytic solution with `f 0 = 0` (the equation is written without denominators)".
   - `besselDelta`: "of Lemma 5.2" → "of Lemma 5.2, for `n ≥ 1`; `δ_0 = 0`".
   - `omitted`: "The complement of the image of an exterior map." → "The complement of the image of the punctured disc by `F`. (It is used for exterior maps, with a pole at `0`.)"

### Minor: README and the other texts
5. **README, capacity.** If finding 2 is not applied: in the table, "the capacity of a continuum is its conformal radius" → "the capacity of a continuum with more than one point and connected complement is its conformal radius"; in "Statements", the same restriction. In both cases "which is the definition of the paper" is not correct: the paper defines the conformal radius and says that the capacity is equal to it. Replace by "as the paper says on p. 153".
6. **README, "this fails for collinear points".** Not correct as a general statement: `1+i` and `1-i` are collinear, and with infinity they are the three free ends of `Γ` (the points `0, 1/(1+i), 1/(1-i)` of Problem 1 are not collinear, checked). The line must contain the origin. Replace by "this fails, for example, for two or more points on a line through the origin". The same in `NOTEBOOK.md`, item 2 ("is false for collinear points" → "is false for points on a line through the origin") and in `formalization.yaml` ("for collinear points the given points" → "for points on a line through the origin the given points").
7. **README, Proposition 5.4.** The theorem does not give the capacity of the domains. Replace "the capacity of the domains with symmetry of order three" by "the derivative at the origin of the conformal map onto the domains with symmetry of order three, and the capacity for six points".
8. **README, Remark 1.3.** The statement has it only for the points `b` that are not in `E` (the corrected form). Replace "Theorem 1.2 (Goluzin) and Remark 1.3" by "Theorem 1.2 (Goluzin) and Remark 1.3 (for `b` not in `E`)".
9. **README and `formalization.yaml`, "homeomorphism between PT-graphs and partitions".** It is a correspondence. Replace "homeomorphism" by "correspondence".
10. **Placeholders and reviews.** `@CHECKS@` (README) and `@WALL@` (`formalization.yaml`) are still there. The README line on `reviews/` must include rv6.

## Checked and found right

**The file.** The 30 theorems of the challenge, with their docstrings, are the same text as in `Main.lean` (script). The definitions are those of `Defs.lean`, without three auxiliary ones that the statements do not use. The challenge imports only Mathlib. The 30 theorems use only `propext`, `Classical.choice`, `Quot.sound`. The comparator log ends with "Your solution is okay!".

**How Lean reads the formulas** (by `rfl`). In (5.2) the supremum does not include the inequality. The quotients in `makai`, `goluzinQ`, `besselJZero` are the intended ones.

**Mathlib definitions.** `IsConnected` includes nonempty. `IsSimplyConnected` is for the induced topology and gives nonempty. `IsBrownianReal` has the finite-dimensional laws of the Brownian motion and almost surely continuous paths; so `B 0 = 0` almost surely (checked), and `P` is a probability measure. The coordinates are independent as processes.

**Definitions.**
- `logCapacity`: the infimum over the degrees is the limit, because the Chebyshev numbers are submultiplicative; it is the usual capacity of a compact set. For one point it is `0` (checked).
- `IsExtremalContinuum`, `IsAdmissibleMap`, `IsExtremalMap`: as in Problems 1 and 2. There is no competitor if `0 ∈ E`.
- `NestedPartition`: `nested` is equivalent to "no two pairs cross". A crossing pairing is refused, there is no partition with `n = 0`, and equal lengths with any non-crossing pairing give a partition (checked). `refl` is the reflection of the paper. `leafPoints` includes the end point `cut 0 = cut (2n)` modulo `2π`.
- `IsWelding`, `HasAnalyticArcs`: right, with the value infinity on the circle. The arcs of paired intervals have the same image by `glue`.
- `IsCriticalTrajectory`: at the poles Lean gives `Q = 0`, so `Q γ'² > 0` excludes them. `deriv` is used only where `γ` is differentiable.
- `inradius`: `0` for the empty set, infinity for the plane (checked). `dirichletEigenvalue`: the norm of `fderiv` is the norm of the gradient; the denominator is not zero; the value is infinity for the empty set (checked).
- `besselJZero`, `besselZero`, `besselDelta`: right; `2 * n - 1` in `ℕ` is harmless because of the factor `n²`.
- `exitTime`: `t ≥ 0` instead of `t > 0` makes no difference for a starting point in the open set `D`. `blochLandau`: the largest constant in (5.3); `deriv f 0 ≠ 0` for injective `f`.
- `koebe`, `psi`, `phi`, `domainD`: as in Section 5. The point `z = 0`, where Lean gives a junk value, is treated apart in `domainD`. The segment `[0, 1]` is in `K` by symmetry, so `K` contains the image of the circle `|z| = R³`.

**Theorems.**
- Theorem 2.3: existence for every cut point, uniqueness and the counterexample. The two half circles are the only partitions with `n = 1`.
- Problems 1 and 2, Theorem 1.1, Remark 2.4: they agree with the corrected statements of `NOTEBOOK.md`. The count `3 ≤ ncard` is on a finite type. `0 ∉ E` is a hypothesis only where it is needed.
- Theorem 1.2: signs, `m - 2`, and the equation for every `g`. The count at `b` is at least `2`, so `ncard` is the true number.
- (4.1), (4.3), the constant `C`, the number of parameters. `f z ≠ 0` for `z ≠ 0`. The derivative along the radius is the real derivative.
- Sections 4.1 and 4.2: the pairings and the indices agree with the lists of p. 161 and with every equation, with `β₂¹` for `β₃²` in the fourth one of the second system. The hypotheses of the two systems can be satisfied together (proved for equal lengths, `exists_symm` in `rv6_a.lean`).
- Remark 4.1: also for points that coincide. Theorem 5.1 and (5.2): right for `D = ℂ`, where the inradius is infinity.
- Lemma 5.2: the normalization and `δ_1 = 1` are right; if the series diverges the statement gives `λ_D = 0`; the infimum over the empty family is infinity, as it should be. Lemma 5.3 and the disc: the factor `1/2` is that of the standard Brownian motion.
- (5.3), (5.4): right, for every point `f 0` of `D`. Proposition 5.4: the formula is right, by the expansion at the origin; `R > 2` is enough.
- A planar Brownian motion exists if a real one does (checked, by the product). A real one is given by two theorems of Tau Ceti, which were read but are not compiled in this project.

**README.** The other lines of the table, "Not formalized", "Errors found in the paper" and "Statements" agree with the statements.
