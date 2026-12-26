# Referee rv7: plan for Lemmas 3.1 and 3.2 (`scratch/PLAN.md`)
Read: PLAN.md, pp. 155-159 of the paper, `Defs.lean`, `Extremal/Crossing.lean`, `Welding/{Hilbert,Crosscut,Energy}.lean` (statements), NOTEBOOK item 5, `Gluing/*.lean` (state of 03:48, statements only), TauCeti (search).
Every step was derived again by hand. Numerical tests (scripts not kept): Douglas constant; `C²=1`, `C*JC=-J`; solution of the linear problem for a smooth and a piecewise linear `s`; `(F-F(z₀))G=αF+β`; the whole construction of B2; the order of the points in F2. No Lean was run.

## Verdict
| part | statement | proof |
|---|---|---|
| A1, A2, A3 | correct | correct and complete |
| B1 | correct, complete, not vacuous, right uniqueness | correct after F2, F5-F8, F10 |
| B2 | **false as written** (F1); correct after the repair, right uniqueness | uniqueness has a gap (F3); the rest correct after F2, F11 |
| size | – | **not realistic** (F4) |

**No obstruction to the mathematics.** The method (linear problem in H^{1/2} + maximum principle) is correct. Major: F1, F2, F3, F4. All have a repair below. Recommendation: Part A; then B1 with the simplifications of this report; B2 only if B1 ends well below 3,000 lines.

## Findings
**F1 (major, statement of B2).** "`K` = complement of the open arcs", `|f|=1` on `K`. The common point `p` is in neither open arc, so `p∈K` and `|f(p)|=1`, against `f(p)∈D`. *Repair:* `K = {cis φ : α+ℓ ≤ φ ≤ α-m+2π}` (the complement of the open arc from `cis(α-m)` to `cis(α+ℓ)`), and "`|f|<1` on `cis '' Ioo (α-m) (α+ℓ)`". (Already so in `Gluing/Defs.lean`, see §8.)

**F2 (major, gap in B.4, boundary).** The plan leaves this open. The claim is true, and the proof is short: first move `y` to the side of `x` with `σ`, then take as the main chord the chord of `t, σt`, not the one of `x, y`. Full proof in §1. It answers all the questions (cyclic order, fixed points, origin, which arc).

**F3 (major, gap in B.6, uniqueness).** `M₂⁻¹∘f₁∘L` has its pole at the point of `[-1,1]` where `f₁∘L = M₂(∞)`. This point depends on `f₁`, and it is not known that it is `0`, that it is unique, or that it is not taken in `D⁺` or on the upper arc; so the Liouville step does not apply. *Repair:* reflect `f₁∘L` itself in the unit circle. The pole is then at `conj z₀`, `z₀=L⁻¹(0)`, the same point for all `f₁`. Full proof in §6. It needs neither `M₂` nor `f₁(D)⊂D`.

**F4 (major, planning).** The size is underestimated, see question 3. Part A, estimated at 350-450 lines, is already about 930 lines in `Gluing/` without A3.

**F5 (moderate, simplification that also removes a gap).** B.4 uses Theorem C for `M⁻¹∘σ∘M`, but the hypotheses are on a map `σ` of `ℝ`, so one needs a lift of `M`. (It exists: `m(x)=x+2 arg(1+z₀e^{-ix})` for `M(z)=(z+z₀)/(1+conj z₀ z)`, `m'=(1-|z₀|²)/|e^{ix}+z₀|²>0`, so the regularity claim is right.) *Better:* put the pole at `z₀` from the beginning. In step 5 replace `e_{-1}` by `ε`, `ε_n=|n|^{1/2} z₀^{|n|-1}` for `n<0`, `ε_n=0` for `n≥0`. The same line gives `a∈V` with `a_n=ε_n` for `n<0`, that is `G=1/(z-z₀)+g`. B.2 and B.3 use only that the pole is at a positive distance from `T`. So state everything for `F=λ/(z-z₀)+h`, `z₀∈D`, `λ∈ℂ`. Tested numerically.

**F6 (minor, gap, step 5).** `V=ker(C-1)` is a space of functions modulo constants: `Ca=a` gives only `f∘σ=f+κ` a.e. Apply it twice (`σ∘σ=1`, `σ` preserves null sets): `2κ=0`.

**F7 (minor, hypothesis of Lemma M).** "`ρe^{iθ}∈U` for `ρ` near 1 iff `θ∈A`" says for `θ∉A` only "not eventually in `U`". (iv) needs: for a.e. `θ∈A` eventually in `U`, and for a.e. `θ∉A` eventually **outside** `U`. For the boxes both hold, except on the rays through the ends.

**F8 (minor, step 4).** The sentence is garbled ("`⟨JCw... ⟩: ⟨Jw,Cx⟩ = …`") but the result is right. Complete algebra in §2.

**F9 (simplification).** The Douglas formula is correct, with its constant, but it is not needed; and (i) of Lemma M follows from the Green formula that is used for `B_ρ` anyway. See §2, §3.

**F10 (minor, B.3).** (a) One matched end (`f(a)=f(σa)`) is enough to join the two paths; `f(b)=f(σb)` is not needed. (b) One common height is enough. (c) `F∘σ=F` on `T` follows directly, as `U` is a neighbourhood of both points. (d) The bound of the oscillation gives a limit at each point. (e) The "consequence" (`F` bounded) is not used: boundedness in B.4 comes from the continuity. Delete it. Written out in §4.

**F11 (minor, B.6).** "`|√u-√v| ≍ …`" is a local argument for each end. A global one with explicit constant is in §6. Say also that the fixed points of `σ''` are `e^{±iφ_p}`, that `±1` are exchanged, and that the lift is `σ''(φ)=2π+(-t̃(-φ))` on `[-π,0]`. As `σ''` is not given by `(α,ℓ,m,s)`, state B.1-B.4 for `σ:ℝ→ℝ`.

**F12 (minor, text on the class).** (a) "The optimal hypothesis is …" is not correct: quasisymmetry of the involution is sufficient (it corresponds to quasislits), not necessary for the existence of a gluing. Write "the natural hypothesis of the proof of the paper". (b) "there the proof of the paper is correct" contradicts NOTEBOOK item 5: the extension that is linear outside `I∪J` is not quasisymmetric if `s` is not comparable to a linear map at the outer ends (`s(ℓ-t)=m-t²`); the proof works with another quasisymmetric extension there. (c) "after one step the new identification behaves like `x²`" is true only at the **outer** ends (pairs `I₁J₁I₂J₂`: after the first step `s₂(ℓ₂-t) ≈ m₂-ct²`). At the common point of an adjacent pair all the other arcs of that vertex are already glued, both sides behave as `t^{1/k}` with the same `k`, and `s₂` is smooth with `s₂'(0)≠0`. So the example of Part A never occurs in the induction of the paper, and B1 is enough for its last step; only the class of B2 is too small. The NOTEBOOK must say this: otherwise it suggests that the scheme of the proof of Theorem 2.3 fails.

**F13 (minor, candidate for NOTEBOOK).** The uniqueness of the printed Lemma 3.1 is false also for good `τ`: it asks only `f(I)⊂γ`. Extend `τ` to larger arcs `I'⊃I`, `J'⊃J` in two different ways; both maps satisfy the statement. One needs `γ=f(I)` (in B2: `|f|=1` on `K`).

**F14 (remarks, Part A).** (a) A1 uses `k` on the real axis up to `x₀/2>x₀`; choose `x₀` with `e^{x₀/2}/c` in the range where the identification holds. (b) Say in the docstring why "continuous on the closed disc" is no restriction: `γ` is an arc, so `∂(D∖γ)` is locally connected and `f` extends (Carathéodory); in fact A1 needs continuity only near `p`. (c) The Lean statement `not_exists_gluing_of_isQuasisymmetricOn` negates the printed lemma: it is stronger (no condition on `f(0)`, `γ`, the range), it holds for every `α`, and there are no junk values (all arguments are in the closed disc and in `[0,ℓ]`).

## 1. F2: injectivity on the circle, complete proof
Let `σ:ℝ→ℝ` be a continuous strictly decreasing involution, `σ(x+2π)=σ(x)-2π`; `F` as in B.4 (exterior map, continuous on `closedBall∖{0}`, `F∘cis∘σ=F∘cis`, `interior (omitted F)=∅`).
*Claim.* `F(cis x)=F(cis y)` implies `cis y=cis x` or `cis y=cis(σx)`.
*Proof.* `σ(x)-x` is strictly decreasing and takes the values `0` and `-2π` at `x_p<q<x_p+2π`. For B1: `x_p=α`, `q=α+ℓ`. Every point of `T` is `cis x`, `x∈[q-2π,q]`, and `σ` maps `[q-2π,x_p]` onto `[x_p,q]`. So we may replace `x` and `y` by `u,v∈[x_p,q]` (`u=x` or `σx`, and `v=y` or `σy`, mod `2π`), with the same values of `F`. Suppose `u<v`. Let `u<t<v`. Then `σt∈(q-2π,x_p)`, so
  `θ₁=σt < θ₂=u < φ₁=t < φ₂=v < θ₁+2π`   (first: `σt<x_p≤u`; last: `v≤q<σt+2π`).
`F(cis θ₁)=F(cis φ₁)` is the identification and `F(cis θ₂)=F(cis φ₂)` is the hypothesis. The chord `[cis σt, cis t]` contains `0` only if `t-σt=π` (`0<t-σt<2π`), and `t-σt` is strictly increasing: at most one `t`. So `IsExteriorMap.not_crossing` gives `F(cis t)=F(cis u)` for all `t∈(u,v)` but one, so `F` is constant on an arc and so constant (`TauCeti.not_eqOn_const_inter_sphere_of_injOn`, already used in `Gluing/Counterexample.lean`). Contradiction. So `u=v`. ∎
With the parameters of B1: `θ₁=α-s(t)`, `θ₂=α+u`, `φ₁=α+t`, `φ₂=α+v`, `0≤u<t<v≤ℓ`; the last inequality is `v+s(t)<ℓ+m=2π`. No case distinction for fixed points.

## 2. B.1
*Step 1* is correct. *Step 2* is correct: `|e^{iσx}-e^{iσy}| ≥ (2/π)dist(σx-σy,2πℤ) ≥ (2/(πL))|e^{ix}-e^{iy}|`, because `σy+2πk=σ(y-2πk)`; norm² `≤ π²L⁴/4`.
*Shorter, without Douglas.* For a trigonometric polynomial `u` put `w(r,φ)=∑û_k r^{|k|}e^{ikφ}` and `c_n(r)` = the `n`-th coefficient of `θ↦w(r,σθ)`. For `n≠0` it is a polynomial in `r` with `c_n(0)=0`, so
  `|n||c_n(1)|² ≤ ∫₀¹ 2|n||c_n||c_n'| dr ≤ ∫₀¹ (r|c_n'|²+n²|c_n|²/r) dr`.
`c_n'` is a coefficient of `w_r(r,σθ)`, `in c_n` a coefficient of `σ'(θ)w_φ(r,σθ)` (`w∘σ` is Lipschitz). Bessel and `∫g(σθ)dθ≤L∫g` give `∑|n||c_n(1)|² ≤ (L³/2π)∫₀¹∫(r|w_r|²+|w_φ|²/r)dφdr = L³∑|k||û_k|²`. Extend by density. No double integral with singular denominator, no differentiation under the integral.
*Step 3* is correct, sign included: it is `(1/2πi)∫(u∘σ)' conj(v∘σ)`, and `σ(2π)-σ(0)=-2π`. In Mathlib: `LipschitzOnWith.absolutelyContinuousOnInterval`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `.integral_mul_deriv_eq_deriv_mul` (real valued: split in real and imaginary parts).
*Step 4, written out.* `J*=J`, `J²=1`, `C²=1`, `⟨JCa,Cb⟩=-⟨Ja,b⟩` (3).
 - `(1+C)x∈V` for all `x`, since `C(1+C)x=(1+C)x`.
 - Let `w⊥JV`. For all `x`: `0=⟨w,J(1+C)x⟩=⟨Jw,x⟩+⟨Jw,Cx⟩`. As `w=C(Cw)`, (3) with `a=Cw`, `b=x` gives `⟨Jw,Cx⟩=⟨JC(Cw),Cx⟩=-⟨JCw,x⟩`. So `⟨J(w-Cw),x⟩=0` for all `x`, `J(w-Cw)=0`, `w=Cw`.
 - For `v,v'∈V`: `⟨Jv,v'⟩=⟨JCv,Cv'⟩=-⟨Jv,v'⟩`, so `=0`. Hence `(JV)^⊥=V`.
*Step 5* is correct (with F5, F6): `(Jv)_n=-v_n` for `n<0`, so `a_n=u_n-v_n=ε_n`. `JV` is closed because `J` is an isometry and `V` a kernel. By isotropy `∑n|b_n|²=1` for `F=1/z+h` (numerically 1.0000000).

## 3. Lemma M, complete proof
*Class:* `F=λ/(z-z₀)+h`, `h` holomorphic in `D`, `∫_D|h'|²<∞`, boundary function `f∘σ=f` a.e. It is stable by complex multiples, so "the same for `Re(e^{iβ}F)`" is free. `U⊂D` open, `U∩{|z|≤R}=∅`, `|z₀|<R`; `A` as in F7; `Re F<c` on `∂U∩D` (pointwise, strict).
`χ'(t)=1-1/(1+t)²` for `t>0`: `0≤χ'<1`, `χ` is `C¹` and 1-Lipschitz, `0≤χ(t)≤t₊`. `Ψ=1_U χ(Re F-c)` is `C¹` in `D`: near a point of `∂U∩D` one has `Re F<c`, so `Ψ=0`. Nothing is needed at the points of `∂U` on the circle, except F7. `Ψ` is real, `|∇Ψ|≤1_U|F'|`, so `∫_D|∇Ψ|²≤∫_U|F'|²<∞`.
*Green* (`TauCeti.integral_ball_conjWirtingerDeriv_eq_circleIntegral`, applied to `ΨH'`, which is `0` near the pole): for `H` holomorphic on the support of `Ψ`, `R<ρ<1`,
  `∫_{|z|<ρ} ∂̄Ψ·H' dA = ½∫₀^{2π} Ψ(ρe^{iθ}) (zH')(ρe^{iθ}) dθ`.        (G)
(i) Let `c_n(ρ)` be the coefficients of `Ψ_ρ` and `S=∑_{n=1}^N n|c_n(ρ)|²`. (G) with `H=∑_{n=1}^N c_n(ρ)(z/ρ)^n` has right side `πS` (`c_{-n}=conj c_n`); `|∂̄Ψ|=½|∇Ψ|` and `∫_{|z|<ρ}|H'|²=πS`. So `πS≤½‖∇Ψ‖√(πS)`, `S≤‖∇Ψ‖²/4π`, and `∑_{n∈ℤ}|n||c_n(ρ)|²≤‖∇Ψ‖²/2π`: the bound of the plan, without derivatives of `c_n(r)`.
(ii) (G) with `H=F`, and `∂̄Re F=½conj F'`: `½∫_{U∩{|z|<ρ}} χ'(Re F-c)|F'|² = π∑_n n f̂_ρ(n)c_{-n}(ρ)`. As `ρ→1`, `∑|n||f̂_ρ(n)-f̂(n)|²→0` (dominated; for `n<0` the coefficients are `λz₀^{|n|-1}ρ^{-|n|}`, and `|z₀|<R<ρ`). By (i) the right side is `Λ(Ψ_ρ)+o(1)`, `Λ(w)=π∑ n f̂(n)ŵ(-n)`.
(iii) By step 3 and `f∘σ=f`, `Λ(w∘σ)=-Λ(w)`, so `Λ(w)=½Λ(w-w∘σ)`.
(iv) `|Ψ_ρ-1_Aχ(Re f-c)| ≤ |F_ρ-f| + |1_U(ρe^{iθ})-1_A(θ)|·|f-c|`, which tends to 0 in `L²` (dominated convergence, F7). The limit is `σ`-invariant a.e., so `Ψ_ρ-Ψ_ρ∘σ→0` in `L²`; it is bounded in `H^{1/2}`, so `Λ(Ψ_ρ)→0` (split the sum at `|n|=N`).
So `∫_Uχ'(Re F-c)|F'|²=0`. If `Re F(z)>c` at some `z∈U`, then `F'=0` near `z`, `F` is constant in `D∖{z₀}`; then `U≠D` has a point of its boundary in `D`, where `F<c`: contradiction. ∎ **Boundedness of `F` is not used** (`0≤χ(t)≤t₊` and `f∈L²` are enough).
*Liouville* is correct: `h` holomorphic, `h'∈L²`, `h∘σ=h` a.e. on `T` ⇒ `a∈V`, `0=⟨Ja,a⟩=∑_{n≥1}n|ĥ(n)|²`.

## 4. B.3, complete proof
`k(w)=F(e^{iw})`, `e^{-2r}>R`, `4rL<2π`, `E_r=∫_{e^{-2r}<|z|<1}|F'|²`. For a.e. `x` the vertical integral of `|k'|` is finite and the radial limit is `f(x)` (`L²` limit; `TauCeti.ae_exists_tendsto_circleMap_of_lintegral_enorm_deriv_sq_ne_top`).
`V(x)=∫₀^{2r}|k'(x+iy)|dy`: `∫_{x₀-2r}^{x₀-r}(V(x)+V(σx))dx ≤ √2(1+L^{3/2}) r√E_r` (the pull-back by `σ` costs a factor `L`, the window has length `≤Lr`). Same on `[x₀+r,x₀+2r]`. The horizontal integral at height `y` over both windows `[x₀-2r,x₀+2r]`, `[σ(x₀+2r),σ(x₀-2r)]` has `∫_r^{2r} ≤ 2(1+√L) r√E_r`. The set where a function is `≤` its mean has positive measure, so there are `a`, `b`, `η` outside every null set, with `f(σa)=f(a)`, and total length `≤C_L√E_r`.
`U` = image of `((a,b)∪(σb,σa))×(0,η)`. `∂U∩D` is contained in the images of the six sides, also if the boxes overlap (`∂(Q₁∪Q₂)⊂∂Q₁∪∂Q₂`, also after reduction mod `2π`). Each three-sided path is connected; the first starts at `f(a)`, the second at `f(σa)=f(a)`. So `|F-f(a)|≤C_L√E_r<δ` on `∂U∩D`, for any `δ>C_L√E_r`. Lemma M for `e^{iβ}F` with `c=Re(e^{iβ}f(a))+δ` (strict inequality: yes, for this `c`), all `β`: `|F-f(a)|≤δ` on `U`. `U` contains the points of `D` near `cis x₀` and near `cis σx₀`. Let `r→0`: the limit exists at each point of `T`, so `F` extends continuously, and `|F(cis x₀)-F(cis σx₀)|≤2δ` gives `F∘σ=F` everywhere. For `σx₀=x₀` nothing changes. ∎

## 5. B.4, algebra (correct; explicit form)
`F=1/z+h`, `G=1/(z-z₀)+g`, `z₀∈D∖{0}`, `α=G(0)=g(0)-1/z₀`. Since `1/(z(z-z₀))=(1/z₀)(1/(z-z₀)-1/z)`,
  `(F-F(z₀))G-αF = dslope h z₀ z + dslope g 0 z + (h(z)-F(z₀))g(z) - αh(z)`   on `closedBall∖{0,z₀}`
(checked numerically). So no removable singularity theorem is needed; the right side is holomorphic in `D`, continuous on the closed disc, of finite energy near `T` (products of bounded functions of finite energy), and `σ`-invariant. Liouville: `=β`. If `F(z₁)=F(z₀)`, `z₁∈closedBall∖{0,z₀}`, then `β=-αF(z₀)` and `(F-F(z₀))(G-α)=0`; near `z₀`, `|G|>|α|`, so `F=F(z₀)` near `z₀` and `F` is constant, against the pole. So `F` is injective in `D∖{0}` and `F(T)∩F(D∖{0})=∅`.
*Surjectivity:* correct (`|F-w|` has a positive minimum on a closed ring, so `1/(F-w)` has finite energy). So `omitted F=F(T)`.
*Empty interior:* the last sentence of (**) is a correct proof; delete the rest: if `w=F(x)`, `x∈T`, is interior to `F(T)`, then `F(rx)→w` is in `F(T)` for `r` near 1, but `F(rx)∈F(D∖{0})`.

## 6. B1 and B2
*B1, existence:* write `f(z)=Az/(1+z(h(z)-F(q)))`, `A=F(p)-F(q)≠0` (§1): no junk at `0`. *Uniqueness:* correct; add that `f₁≠0` on `T` (`f₁(0)=0`, open mapping and injectivity), needed for the continuity of `1/f₁`. `1/f₁-cF=d`; the values at `q` and `p` give `d=-cF(q)`, `cA=1`. The condition `fb(q)=∞` is necessary (without it one may send any point of the arc to `∞`).
*B2, `j` and the half planes:* correct. `Im j(re^{iφ})=½(r-1/r)sin φ<0`. Explicit: `μ=α+(ℓ-m)/2`, `T=tan((ℓ+m)/4)`, `L(ζ)=e^{iμ}(2iζ+T(ζ²+1))/(2iζ-T(ζ²+1))`; `L(1)=cis(α-m)`, `L(-1)=cis(α+ℓ)`, `L(0)=-e^{iμ}` (middle of `K`); the denominator is `≠0` on the closure of `D⁺`.
*Bi-Lipschitz (F11).* Let `t` be a decreasing `L`-bi-Lipschitz involution of `[-1,1]`, `t(1)=-1`, and `cos φ'=t(cos φ)`, `cos ψ'=t(cos ψ)`. From `1+t(x)≥(1-x)/L`, `1-t(x)≥(1+x)/L` and half angles: `cos(φ'/2)≥L^{-1/2}sin(φ/2)`, `sin(φ'/2)≥L^{-1/2}cos(φ/2)`. So `sin((φ'+ψ')/2)=sin(φ'/2)cos(ψ'/2)+cos(φ'/2)sin(ψ'/2) ≥ L⁻¹ sin((φ+ψ)/2)`, and by `|cos φ-cos ψ|=2 sin((φ+ψ)/2) sin(|φ-ψ|/2)`
  `sin(|φ'-ψ'|/2) ≤ L² sin(|φ-ψ|/2)`   on `[0,π]`.
So `t̃` is Lipschitz on `[0,π]`, `σ''` is Lipschitz on each `[kπ,(k+1)π]`, so on `ℝ`; an involution that is Lipschitz is bi-Lipschitz.
*Symmetry:* `conj F''(conj z)-F''(z)=κ` by Liouville; twice: `κ+conj κ=0`; `F''+κ/2` is symmetric. *Real values:* `F''(z)∈ℝ` ⇒ `F''(conj z)=F''(z)` ⇒ `conj z=z` or `conj z=σ''z` with `z∈T`; as `σ''` preserves the closed upper and lower half circles, `z` is real. `closure(D⁺)∖[-1,1]` is connected and `F''≈1/z` at `0`, so `Im F''<0` there. *Image:* by surjectivity and symmetry the lower half plane is the disjoint union of `F''(D⁺)` and `F''`(open upper half circle). Correct.
*Definition of `f`:* `f∘L=c(F''-w₀)/(F''-conj w₀)`, `w₀=F''(z₀)`, `z₀=L⁻¹(0)`, `c=(F''(-1)-conj w₀)/(F''(-1)-w₀)`, `|c|=1`; the value at `0` is `c`.
*Uniqueness (F3).* Let `f₁` be continuous on the closed disc, holomorphic and injective in `D`, `f₁(0)=0`, `|f₁|=1` on `K`, `f₁(cis(α+ℓ))=1`, with the identification. `g₁=f₁∘L` on `closure(D⁺)` vanishes only at `z₀` (open mapping, injectivity). Put `ĝ₁=g₁` for `Im z≥0` and `ĝ₁(z)=1/conj(g₁(conj z))` for `Im z≤0`. They agree on `[-1,1]`, where `|g₁|=1`. `ĝ₁` is continuous on `closedBall∖{conj z₀}`, holomorphic off the axis, so holomorphic (`TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero`), with a simple pole at `conj z₀` and `ĝ₁(z₀)=0`; it is `σ''`-invariant; its energy near `T` is finite (`f₁` is injective and bounded; `|g₁|` is bounded below near `T`). The same for `ĝ`, from `f`. Choose `c'` so that `ĝ₁-c'ĝ` has no pole: it is constant by Liouville, the value at `z₀` is `0`, the value at `-1` gives `1=c'`. So `f₁=f`. ∎ `f₁(D)⊂D` is a consequence, not a hypothesis.
Numerically (`ℓ=1.9`, `m=1.2`, smooth and piecewise linear `s`): `|f∘L|=1` on `[-1,1]`, `<1` in `D⁺` and on the upper arc, `f∘L(±1)=1`.

## 7. Part A: what was checked
* `k(x+iπ)=k(x/2)`: `-c r²=-e^x/c` with `r=e^{x/2}/c`. `∫∫_S dxdθ/x²=π/|x₀|`. The energy: `∫∫_S|∇φ(k)|²|k'|²=∫_{k(S)}|∇φ|²≤E(φ)`; injectivity is used only here, and `e^w/c` is injective in the strip. `∫_X^{X/2}dx/|x|=log 2`; the telescoping identity holds with signs for every `X<x₀`. (*) is correct.
* `E(φ_δ)≤4π/L`: `dA=π du`, `∫₀^∞du/((u+δ)(u+δ+1))=log(1+1/δ)`; numerically 1.30 ≤ 1.82 for `δ=10⁻³`. Limit `δ→0`: dominated convergence on a compact interval. Last step: constant boundary values on an interval ⇒ constant.
* `x²/π`: `|x²-y²|=|x-y|(x+y)`, `x+y≤2x+t|x-z|≤(2+t)(x+z)`; `η(t)=t(t+2)` is even sharp. `t=1` gives the Beurling-Ahlfors condition with `M=3`; on arcs of length `≤π` chords and arguments are comparable.
* *Readings of "quasisymmetric":* Tukia-Väisälä, M-condition, and also "restriction of a quasisymmetric homeomorphism of `T`": `cis(α+x)↦cis(α-x|x|/π)`, `|x|≤π`, is one, so the example also covers this reading (worth a line in the docstring). Only if "quasisymmetric" is asked of the involution `τ∪τ⁻¹` is the example excluded.
* A3: `s(π)=π`; if `fb(p)=∞`, then `1/fb` is finite, continuous and injective near `p`. Correct.

## Questions
**1. Is bi-Lipschitz the natural class?** Yes, at this cost. Boundedness of `u↦u∘σ` on `H^{1/2}` characterizes quasisymmetric `σ`, but such `σ` need not preserve null sets, so `f∘σ=f` a.e., step 3, `L²` convergence in (iv) and the choice of `a`, `b` all fail as written; the bi-Lipschitz class is the one where each is a change of variables. State the general theorem for `σ:ℝ→ℝ` with `LipschitzWith L σ`, `σ(σx)=x`, `σ(x+2π)=σ(x)-2π` (bi-Lipschitz and decreasing follow), and B1 for `s`. For Lemma 3.2 the class is right also for the paper (F12c). For Lemma 3.1 it is not what the induction needs: there `s` should be bi-Lipschitz at the common point and may behave as a power at the outer ends; this needs composition estimates for power maps and is not available at the same cost. Say so in the docstring.
**2. Shorter proofs.** F2, F3, F5, F9, F10, §5: together about 600-800 lines less than the plan. Considered and not shorter: Theorem 2.3 with short extra pairs and a limit (needs an equicontinuity estimate, and Liouville anyway); univalence first and then the crosscut enclosure of TauCeti (its crosscuts are circular, the ends do not match under `σ`); quasiconformal maps (TauCeti has the Beurling operator on `L^p` and the Beltrami equation for small Hölder coefficients, not for bounded measurable ones).
**3. Size.** Not realistic. Part A: about 930 lines now (`Strip` 514, `Counterexample` 370, its part of `Defs` 48) without A3, against 350-450: factor 2. `Welding/Hilbert.lean`, the same linear problem for isometries, has 698 lines. My estimate for Part B **with** the simplifications: involution from `s` 200; composition operator 250; step 3 200; steps 4-5 120; function, energy, radial limits 200; Green and (i) 200; Lemma M 250; continuity 400; Liouville, algebra, surjectivity 300; boundary 80; B1 250: **about 2,500 for B1 (range 2,300-3,000)**; B2 **another 900-1,200**. As planned, without the simplifications, 4,500-5,500 in all. So B1 + B2 is above the limit of 3,000 lines, B1 alone is just below it. Proposal: do B1 as one item, with a check after the continuity (B.3): if more than 2,000 lines are used there, stop and keep Part A only. Do not start B2 before B1 is finished; its full proof is in §6, and it can stay on paper.
**4. Statements.** B1: correct, not vacuous (`s(x)=x`, `ℓ=m=π`, `α=0`: `f=4z/(1+z)²`), uniqueness with the minimal hypotheses, `f'(0)>0` rightly omitted; add in the docstring that the paper does not say which common point goes to `∞` (the other choice gives another map). B2: correct after F1; the uniqueness holds as stated, by §6.

## 8. The statement files of `Gluing/` that appeared during this review (03:57, read once, not compiled)
`Defs, Fold, LinearProblem, Dirichlet, MaximumPrinciple, Continuity, Rigidity, ArcWelding, DiscWelding`: **no false statement found.**
* Already repaired there: F1 (`norm_eq` on `Icc (α+ℓ) (α+2π-m)`), F5 (`polarMap z₀ a`), F7 (`hAU` is "eventually (`∈U ↔ θ∈A`)"), the class `IsFold σ L` of question 1. F2, F3, F6, F10 and §5 are still needed for the proofs.
* Checked: the sign in `integral_mul_deriv_eq` (`k_y=ik_x`, so `(iΨ_x-Ψ_y)k = i∂_x(Ψk)-∂_y(Ψk)`; the boundary term at `y=η` has sign `+`); the constant `D/(2π)` in `sum_abs_mul_sq_circleCoeff_le`; `re_le_of_frontier` also for `β=0`; `σ(α+ℓ)=α-m=α+ℓ-2π`; `0<m` follows from `IsArcIdentification`; `IsDiscWelding` without `f(D)⊂D` still gives uniqueness (§6) and `image_ball`.
* **F15 (minor, completeness of B2).** The plan says "`f(x)=f(y)` only for identified points". The files give the injectivity on the arc `I` and the image, but nothing on `K`. Add `InjOn (fun θ ↦ f (cis θ)) (Ico (α+ℓ) (α+2π-m))`; it follows from the injectivity of `F''` on `[-1,1)`. For B1 `injOn_arc` and `image_ball` say everything.
* `lintegral_douglas` can be dropped if the composition estimate of §2 is used; `IsFold.exists_norm_le` is not used by the proofs of this report.
