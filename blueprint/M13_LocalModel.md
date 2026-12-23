# M13 The local model (`Extremal/LocalModel.lean`)
Depends on M11, M12. `A=∏(X-a)`. `localOrder w=mult_w(P)+2-1_{w∈E}≥1` (natural subtraction is not truncated).

`localOrder_eq_one_iff`: arithmetic, `rootMultiplicity_pos`.
**`exists_localCoordinate`.** `P/A=(w-w_0)^{m-2}u(w)` near `w_0`, `m=localOrder`, `u` analytic, `u(w_0)≠0` (`E` is a set, so `A` has simple zeros). Let `v` be an analytic square root of `u`, `v=∑v_n(w-w_0)^n`, `V=∑v_n/(n+m/2)(w-w_0)^n`: `(m/2)V+(w-w_0)V'=v`, `V(w_0)≠0`. `S=(w-w_0)^mV²`. Then
`S'=2(w-w_0)^{m-1}V((m/2)V+(w-w_0)V')=2(w-w_0)^{m-1}Vv`, `S'²=4(w-w_0)^{2m-2}V²u=4S·(w-w_0)^{m-2}u`. Multiply by `A`, near `w_0` (at `w_0` by continuity). Order `m`.

**`eventually_eq_log_sq`.** `w_0=F(ζ_0)∈O`. For `z` in a small convex set `U=ball 0 1∩ball ζ_0 r`, `y(z)=S(F z)`: `A(F z)≠0` (`E⊆O`), so `P(F z)≠0` by the equation, and `(zy')²=S'(F)²(zF')²=4y`. `S` has no other zero near `w_0`, and `F(z)≠w_0`, so `y≠0` on `U`; let `x` be a holomorphic square root of `y` on `U`: `(zx')²=1`, `zx'=σ` constant `=±1`
(continuous on a connected set). `log(z/ζ_0)` is a primitive of `1/z` near `ζ_0`: `x=σlog(z/ζ_0)+κ`. When `z→ζ_0`, `x²→S(w_0)=0`, so `κ=0`. For `z` on the circle, by continuity.

**`finite_preimage`.** If `F(ζ_0)=w`, `S(F z)=log²(z/ζ_0)≠0` for `z≠ζ_0` near `ζ_0` in the closed disc, so `ζ_0` is isolated in the compact set `{ζ | F ζ=w}`.

**`ncard_preimage`.** Let `w_0∈O`, `ζ_1,…,ζ_N` its preimages on the circle (`N≥1` by `image_sphere`), `m=localOrder w_0`. There is a neighbourhood `W` of `w_0` such that for small `x>0` the equation `S(w)=x` has exactly `m` solutions in `W` (`localDegree_card`). And we may take `W` so small that `F z∈W`, `|z|≤1`, implies that `z` is in the neighbourhood of some `ζ_i` where
`S(F z)=log²(z/ζ_i)` (compactness; the preimages of a neighbourhood of `w_0` tend to the `ζ_i`). Every `w∈W` is `F(z)`, `z∈X̄` (`O=F(circle)`). If `S(F z)=x>0`, `log(z/ζ_i)=±√x`, and `|z|≤1` forces `z=ζ_ie^{-√x}`. Conversely these `N` points are solutions if `x` is small, with different images. So `N=m`.
*Order of the choices*: first the disjoint neighbourhoods of the `ζ_i` where `S(F z)=log²(z/ζ_i)`; then `r` such that in `W=ball w_0 r` the only zero of `S` is `w_0`, `S'≠0` outside `w_0` (hypotheses of `localDegree_card`), and `F z∈W`, `z∈X̄`, implies that `z` is in one of these neighbourhoods; then `δ` of `localDegree_card`; then `0<x<δ` so small that each `ζ_ie^{-√x}` is in its neighbourhood and in `F^{-1}(W)`.

**`exists_partner`.** `w_0=F(cis θ)∉E`, not a root: `m=2`, so there is exactly one other preimage `cis φ`. `S=s²` near `w_0`, `s=(w-w_0)V`, a local biholomorphism. Near `ζ_0=cis θ`, `s(F z)=σ_0log(z/ζ_0)`, near `ζ_1=cis φ`, `s(F z)=σ_1log(z/ζ_1)`, `σ_i=±1` constant (as before, continuity on `U` and its closure).
If `σ_0=σ_1`, the points `ζ_0e^{-ε}`, `ζ_1e^{-ε}` have the same image: contradiction. So `σ_1=-σ_0` and `s(F(ζ_0e^{it}))=σ_0it=s(F(ζ_1e^{-it}))`, for small `t`; `s` is injective near `w_0`.

**`localOrder_eq_one_of_even`.** `w_0=F(ζ_0)`, `F(ζ_0e^{it})=F(ζ_0e^{-it})` for small `t`. For small `x∉(-∞,0]` let `Λ(x)=F(ζ_0e^{-√x})` (principal root, positive real part); holomorphic in a slit disc. It extends continuously to the slit: from above and below, `√x→±i√|x|`, and the values agree by hypothesis; `Λ(0)=w_0`. By removability of a segment
(`TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap`) `Λ` is holomorphic near `0`. `S(Λ(x))=x`, so `S'(w_0)Λ'(0)=1`, and the order of `S` at `w_0` is `1`.

## Implementation notes
* `V` is the integral `∫₀¹ 2t^{m-1}v(w_0+t²(w-w_0))dt` instead of a power series (`hasDerivAt_weighted_integral`, `weighted_integral_ode`).
* The square roots come from `TauCeti.exists_eventuallyEq_pow_iff_dvd` (`exists_analytic_sqrt`, public) and `TauCeti.exists_differentiableOn_pow_eq`.
* `ncard_preimage`: the discs around the preimages need not be disjoint; injectivity of the `N` solutions follows from the injectivity of `F` in the disc.
* New public lemma `cis_arg_of_norm_eq_one`.
