# M16 The quadratic differential of a welding (`Extremal/QuadraticDifferential.lean`)
Depends on M01, M05. `h.isGluedMap` gives all the results of M05; `V=F(nodes)`; every `w∈ℂ` is `F(z)`, `z∈X̄=closedBall 0 1∖{0}`, unique up to `~`, for `w∉V`.
1. *On `ℂ∖V`.* `q(w)=1/(zF'(z))²` if `w=F(z)`, `|z|<1`. For `w_0=F(cis θ)`, `θ∈I_k`: `G_k` is locally biholomorphic at `cis θ` (M05). For `u=e^{is_k}/z`, `G_k(z)=F(u)`, `zG_k'(z)=-uF'(u)`. So `q_k(G_k(z))=1/(zG_k'(z))²` defines a holomorphic function near `w_0`, equal to `q` on `F(D*)`. This gives a well defined holomorphic `q` on `ℂ∖V`
   (define `q` on `F(arcs)` as the limit of `q` from `F(D*)`, or by `Function.extendFrom`; the local functions `q_k` show that the limit exists and is holomorphic).
2. *At a vertex `v∈V∖F(leafPoints)`.* Let `ζ_1,…,ζ_N` be the points of the circle with value `v`; all are nodes (M05 `node_ne`) and none is a leaf. Near `v` define `S(F z)=log²(z/ζ_i)`, `z∈X̄` near `ζ_i`. For `w` near `v` all the preimages of `w` are near some `ζ_i` (compactness). (Take `|t|` less than half the length of the shortest arc, so that the end is determined; the arcs at the node `cis α_0` are `I_0` and `I_{2n-1}`.) *Well defined and continuous*: for `w≠v` near `v`, `w∉V`; if `w=F(cis θ)`, `θ∈I_k` near the end `α_k` (or `α_{k+1}`),
   `cis θ=ζ_ie^{it}`, then `cis(refl k θ)=ζ_{i'}e^{-it}`, where `ζ_{i'}` is the corresponding end of `I_{k'}`; `F ζ_{i'}=v` by M05 `glue_closed`. Both give `-t²`. *Holomorphic* off `v`: on `F(D*)` clear; near `F(cis θ)`: `S(G_k(z))=log²(z/ζ_i)` for `|z|≥1` also, since `e^{is_k}/z=ζ_{i'}·(ζ_i/z)`. By Riemann's theorem `S` is holomorphic near `v`, `S(v)=0`, not constant.
   Differentiating `S(F z)=log²(z/ζ_i)`: `S'²(zF')²=4S`, so `S'²=4Sq` near `v`, `≠v`.
3. *Order.* Let `m≥1` be the order of `S` at `v`. `q=S'²/(4S)` has order `m-2`. If `m≥2`, `q` is bounded near `v` and extends. Suppose `m=1`. For small `x>0`, `S(w)=x` has only one solution near `v`, but the points `F(ζ_ie^{-√x})`, `i≤N`, are different solutions: so `N=1`. Then `ζ_1` is a leaf: let `ζ_1=cis α_{k'}` be the beginning of the interval `k'`; the end of its partner `k=pair k'`, `cis α_{k+1}`, corresponds to it under
   `refl`, so `F(cis α_{k+1})=v` by continuity, and `cis α_{k+1}=ζ_1`. So `ζ_1∈leafPoints`, contradiction.
4. Conclude with the removable singularity theorem at each of the finitely many points of `V∖F(leafPoints)`; `F(leafPoints)` is finite, so its complement is open.

## Implementation notes
* Step 1: `q` is `extendFrom (omitted F)ᶜ` of `1/(zF'z)²`; `HasNiceNear` expresses the existence of the local continuations.
* Step 2 is split into `exists_log_radius` (well-definedness, using `sq_eq_sq_of_apply_eq` on the circle), `exists_isNodeCoordinate`, `continuousAt_nodeCoordinate`,
  `eventually_differentiableAt_nodeCoordinate` and `eventually_deriv_sq_nodeCoordinate`; `IsNodeCoordinate` is the property `S (F z) = log (z/ζ)²`.
* Step 3: that a simple zero forces a single preimage is proved with the points `ζ e^{-x}` and the local injectivity of `S`.
