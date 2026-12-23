# Referee rv1: welding (Defs, M01–M05, four theorems of Main)
Read: PDF pp. 153–159, `Defs.lean`, `Welding/*.lean`, `Main.lean` (4 theorems), M01–M05, M12, M18, M28, `Laurentiev.lean` (interfaces), NOTEBOOK.
Checked by machine: `scratch/rv1_a.lean` (casts in the statements, library names, finding 1, the partition in two half circles), `scratch/rv1_num.py` (numerical solution of the linear problem). All the rest is a derivation by hand.

## Verdicts
| module | statements | written proof |
|---|---|---|
| Defs (NestedPartition, IsWelding, HasSimplePole, IsExteriorMap, omitted, IsExteriorWelding, HasAnalyticArcs) | accept | – |
| M01 Partition | accept | accept |
| M02 Hilbert | accept | accept |
| M03 Crossing | accept (superfluous hypotheses, finding 1) | accept |
| M04 Vertices | accept | accept after findings 2, 3 (text) |
| M05 Univalence | accept | accept (finding 4, precision) |
| Main: `exists_welding`, `welding_unique`, `exists_welding_not_affine`, `IsWelding.refl_unique` | accept | accept |

**No blockers, no majors.** I found no false statement. Finding 1 changes signatures, so decide it before the freeze.

## Findings
1. **minor, signatures** — `cis_mem_crossingDomain`, `exists_crossing`, `exists_crossing_of_continuousOn`, `exists_crossing_of_differentiableOn`: `hαβ : α < β` and `hβ : β < α + 2 * π` are not used by the proof (the linter of unused variables will complain).
   Reason: `v=w-w(s-·)` is zero a.e. in `(α,β)∩(α,α+2π]`, so in every case its restriction to `(α,α+2π]` lives in `[β,α+2π]`, and `C` is holomorphic in `crossingDomain α β`. A point of the circle is `cis θ`, `θ∈(α,α+2π]`; if it is in the domain then `θ<β`. `cis_mem_crossingDomain`: if `θ<β≤φ≤α+2π<θ+2π` then `cis φ≠cis θ`. Both facts on `cis` are checked in `scratch/rv1_a.lean`. Exact statements:
   ```lean
   lemma cis_mem_crossingDomain {α β θ : ℝ} (h : θ ∈ Ioo α β) : cis θ ∈ crossingDomain α β
   theorem exists_crossing {w : ℝ → ℂ} {c : ℂ} {a : ℕ → ℂ} (hw : HasBoundaryCoeff w c a) {s α β : ℝ}
       (hglue : ∀ᵐ θ, θ ∈ Ioo α β → w (s - θ) = w θ) : (same conclusion)
   theorem exists_crossing_of_continuousOn {F : ℂ → ℂ} {c : ℂ} (hF : HasSimplePole F c)
       (hcont : ContinuousOn F (closedBall 0 1 \ {0})) {s α β : ℝ}
       (hglue : ∀ θ ∈ Ioo α β, F (cis (s - θ)) = F (cis θ)) : (same conclusion)
   theorem exists_crossing_of_differentiableOn {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
       (hcont : ContinuousOn H (closedBall 0 1)) {s α β : ℝ}
       (hglue : ∀ θ ∈ Ioo α β, H (cis (s - θ)) = H (cis θ)) : (same conclusion)
   ```
   (Keeping the hypotheses is also correct.)
2. **minor, proof text** — M04 step 3. The weight as written is not square integrable in the plane: `ζ_j+u` passes through `0`, where `|F'|²~|z|^{-4}`, and the lemma of the library asks `∫⁻ z, g z ^ 2 ≠ ∞` on all `ℂ`. Also the lemma to use is only `TauCeti.exists_circleLIntegral_lt_of_lintegral_sq_ne_top`; `exists_mul_circleLIntegral_lt_of_lintegral_ne_top` bounds `ρ·∫g`, which is not what is needed. Replace by:
   > Let `g(u)=1_{|u|<ρ_0} ∑_j 1_{|ζ_j+u|<1} ‖deriv F(ζ_j+u)‖ₑ`, measurable (`measurable_deriv`). On its support `|ζ_j+u|>3/4`, so `∫g² ≤ N∑_j∫_{3/4<|z|<1}|F'|² < ∞`. `exists_circleLIntegral_lt_of_lintegral_sq_ne_top` with centre `0`, threshold `δ` and `R=min(δ,ρ_0)` gives `0<ρ<min(δ,ρ_0)` with `circleLIntegral g 0 ρ=∑_jℓ_j(ρ)<δ`.
3. **minor, proof text** — M04 step 4, the claim "`ζ_j` is an end point of `I_k`" is true but has no proof, and the step depends on it. Add:
   > Let `θ∈I_k`, `|cis θ-ζ_j|<ρ_0`, and suppose that `ζ_j` is neither `cis α_k` nor `cis α_{k+1}`. Choose the argument `β` of `ζ_j` in `(α_k,α_k+2π)`; as there are no nodes in `I_k`, `β>α_{k+1}`. For `t∈[α_k,α_{k+1}]`, `|cis t-ζ_j|=2 sin((β-t)/2)` with `(β-t)/2∈(0,π)`, where `sin` is concave; so the minimum is at an end point of the interval, and it is the distance between two different nodes, `>2ρ_0`. Contradiction.

   The rest of the frontier claim is correct: `cis(s_k-α_k)=cis α_{k'+1}`, `cis(s_k-α_{k+1})=cis α_{k'}` are nodes; `|cis(s-θ)-cis(s-φ)|=|cis θ-cis φ|`; for `z'` near `cis θ`, `|z'|>1`, `e^{is_k}/z'` is in the open disc and near `cis(refl k θ)`, so in `R_i`. State also that `G_k` is not constant near `cis θ` (otherwise `F` is constant in an open subset of `D*`, so in `D*`, against the pole).
4. **minor, proof text** — M05. (a) *Charts*: the sentence with the cases is confused. Write: if `|z|,|z'|≤1`, `p` is the identity, and `z'=τz` is impossible because `τz` is near `τz_0≠z_0`; if `|z|,|z'|>1`, `p(z)≠p(z')` are in the open disc; if `|z|≤1<|z'|`, `p(z)` is near `z_0`, and `p(z')` is in the open disc near `τz_0`, so they are different and `p(z')` is not on the circle. In all the cases `p(z)≁p(z')`.
   (b) *`B` closed, critical points*: say that the chart at `z_i` is the chart at `z` near `z_i`: for `|z_i|<1`, `F=G_k` near `z_i`; for `|z_i|=1`, `z_i∈cis I_k` for large `i`.
   (c) *`B` open (ii)*: the hypotheses of `localDegree_card` come from `AnalyticAt.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero`, and the order `≥2` from `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` (the lemma of TauCeti that does this is private).
   (d) *`unique`*: `H(0)` must be defined as `h_G(0)-(d/c)h_F(0)`; the value of `G-(d/c)F` at `0` is junk.
5. **minor, docstring** — `HasAnalyticArcs`: "a simple analytic arc" is claimed and proved for the *open* arc. That the two ends of an arc are different points is not in the statement. It is true (otherwise `omitted F` contains a Jordan curve and, as `F(D*)∪{∞}` is connected, one component of its complement; but `omitted F` has empty interior). Write "simple open analytic arc", or add the field if M14 gives the Jordan curve at low cost.
6. **minor, docstring** — `leafPoints`: `τ` has in general no continuous extension to the cut points (the two sides give different points). Better: "the cut points at which `τ` extends continuously with a fixed point".
7. **outside my scope** — M12 cites `IsDenseInducing.continuousOn_extend`; this constant does not exist in the pinned Mathlib. `continuousOn_extendFrom` (Mathlib, `Topology/ExtendFrom.lean`) does the work, there and in M04 step 5.

## What was derived again
* **Defs.** `length_eq` gives `refl k (α_k,α_{k+1})=(α_{k'},α_{k'+1})`. `nested` for `pair j<j` follows by exchanging the pair. `n=0` is excluded by `cut_last`; for `n=1` there are two leaves, as it must be. The value `F 0` enters in no field (`\ {0}` everywhere). In `IsWelding` the value `∞` may be taken in the interior of an arc; so `hasAnalyticArcs` needs a node with value `∞`, and `exists_welding` has it.
* **M01.** `∫_{α_{k'}}^{refl k θ}ψ=-∫_θ^{α_{k+1}}ψ`; `{j | k<j<k'}` is stable by `pair` by `nested`. `exists_of_mem_leafPoints`: `refl k (α_{k+1}-t)=α_{k'}+t`.
* **M02.** `v̂_n=inφ̂_n`; `⟨Jb,a⟩=∑nφ̂_n conj ŵ_n=-i⟨v,w⟩` (the convention for the inner product is irrelevant, the value is `0`); `⟨v,w∘τ⟩=⟨v∘τ,w⟩=-⟨v,w⟩`, so `‖v‖²=0`. `ε=Jv+u`, `x=u-v`: for `n<0`, `(Jv)_n=-v_n`, so `x_n=ε_n`; for `n>0` `x_n=2u_n`; `x_0=0`. The function `w̃-w̃∘τ` is odd at every point of the arcs, for every representative.
* **M03.** Coefficients of `w(s-θ)`: `ce^{-is}` at `1`, `a_me^{ims}` at `-m`. `C=∑_{m≥1}a_mz^m-ce^{-is}z` inside, `C=-c/z+∑_{m≥1}a_m(e^{is}/z)^m` outside; `G=C+c/z+a_0+ce^{-is}z` is right on both sides (`c/(e^{is}/z)=ce^{-is}z`). `z↦e^{is}/z` exchanges `1/z` and `e^{-is}z`.
* **M04.** Projection lemma, with the factor 2 (`Re` and `Im`), `2N` sets, total `<2δ`, distance `≤4δ`. `|ζ_j(1-re^{iφ})|≤1 ⇔ r≤2cos φ`.
* **M05.** Open/closed argument: `z≁z'` ⇒ `{z,τz}∩{z',τz'}=∅`, so small charts have inequivalent images; the limit case `z~z'` gives different `u_i,u_i'` (for `y` near `τz`: `u=e^{is_k}/y`, or `u=τy` on the circle) and so `g'(z)=0`. `F(X̄°)∩V=∅`, surjectivity, `unique`: correct, no circularity.
* **Main.** `welding_unique`: `F_g=(d/c)F_f+b`, `b=0` from the node, `a=c/d≠0`. `exists_welding_not_affine`: `f=1/(z+1/z-2)`, `g=1/(z+1/z+2)`; the statement allows `a=0`, so it is stronger than needed. `refl_unique`: `cis(Q.refl k φ)` is not a node of `P` by `node_ne`, and it is not `cis θ` by `Q.cis_refl_ne`.
* **Numerical test** (400 coefficients). Residual of the glue equation: segment `2e-15`; three partitions with vertices of order ≥3 `1e-3` (slow convergence at the vertices, as expected). In the disc, 60 random values each: always taken once. For the partition that is not nested `(02)(13)` the residual is `2.0`: the hypothesis `nested` is necessary.
* **Interfaces.** M18 `exists_isWelding`, `exists_isExteriorWelding`, `hasAnalyticArcs`, `compl_image` give what M28 uses for the four theorems. `IsGluedMap` repeats the fields of `IsExteriorWelding` without `injOn`; acceptable. No duplicates.

## Candidates for NOTEBOOK.md
1. **p. 158, Lemma 3.2 is overdetermined, false as stated.** `f(0)=0`, the finite end point at `1` and `f'(0)>0` cannot be asked together: the maps are determined up to `w↦aw`, and the end point fixes `a`. If the common points are `±e^{iα}` and `τ` is the reflection that fixes them, the only candidates are `f(z)=±4e^{-iα}z/(1±e^{-iα}z)²`, with `f'(0)=±4e^{-iα}`, not positive if `α∉πℤ`. Fix: delete `f'(0)>0` and say which common point is sent to `∞`. (Harmless for Theorem 2.3.) Not in NOTEBOOK item 5.
2. **pp. 155–156, the partition is not unique.** If a pair is cut in two pairs (`(0,π),(π,2π)` into `(0,a),(a,π),(π,2π-a),(2π-a,2π)`), the result is another properly nested partition with the same `τ` and the same `f`. So "is in correspondence with a unique nested partition" and "any PT-graph provides a nested partition and conversely" need the condition that no two consecutive intervals have consecutive partners, which corresponds to "no nodes of order 2". What is determined is `τ` (`IsWelding.refl_unique`). On the other hand for collinear points (`E={1,2}`) nodes of order 2 are needed at the points of `E`.
3. **p. 156, Definition 2.2 (2).** "There are no nested pairs", "since all pairs are not nested" and "properly nested" use "nested" with opposite meanings; it should be "no two pairs cross".
4. **Definition 2.1 (3), Remark 2.4.** Total length `1/2` and "one half of the harmonic measure" suppose that the length of `𝕋` is normalized to `1`.
5. Item 5 of NOTEBOOK on Lemma 3.1 is correct: with `x~-x²` the loops around the common point join `t` with `2t` in `t=log x`; for the metric `1/|t|` they have length bounded below and the area is finite, so the end is an annulus of finite modulus, not a puncture. The formula `k_{\bar z}=Ψ_{\bar z}\overline{g_z}+Ψ_z g_{\bar z}` of p. 158 is correct in print (the bar is lost by pdftotext).
