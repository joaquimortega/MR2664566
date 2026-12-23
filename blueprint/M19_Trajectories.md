# M19 The critical trajectories (`Extremal/Trajectories.lean`; Theorem 1.2)
`P=∏(X-b)`, `Q=-P/A`. Depends on M05 (`exists_continuation`, `exists_analytic`), M12, M13, M15. Let `γ` be critical: `Qγ'²=r(t)>0`. In particular `γ(t)∉E` and `P(γ t)≠0` for all `t∈(0,1)`: at such points `goluzinQ=0` (numerator `0`, or division by `0`).
**Local description.** For `w_0∈O` and `S` as in M13, for `w` near `w_0`: `w∈O ⇔ S(w)∈(-∞,0]`. Indeed `w=F(z)`, `z∈X̄` near some preimage `ζ_i` of `w_0`, `S(w)=log²(z/ζ_i)`, `Re log(z/ζ_i)≤0`; the square is in `(-∞,0]` iff `log(z/ζ_i)` is imaginary iff `|z|=1` iff `w∈O`.
**`trajectory_subset`.** `T={t∈(0,1) | γ t∈O}`, closed in `(0,1)`. `y=S∘γ` satisfies `y'²=S'(γ)²γ'²=4(P/A)(γ)Sγ'²=-4ry`.
* *`T` contains a right neighbourhood of `0`.* `γ(t)→p∈E∪B`; the points of `B` are in `O`: if `b=F(z)`, `A(b)=P(b)(zF')²=0`, `b∈E⊆O`. Take `w_0=p`; for small `t`, `γ(t)≠p` so `y(t)≠0`. Let `x` be a continuous (so differentiable) function with `x²=-y` on `(0,δ)` (a nonvanishing continuous function on an interval has a continuous square root). `4x²x'²=y'²=4rx²`, `x'²=r>0`, so `x'` is real, `Im x` is constant;
  `x→0` as `t→0`, so `x` is real and `y=-x²≤0`.
* *`T` is open.* `t_0∈T`, `w_0=γ(t_0)` regular, `m=2`, `S=s²`, `s` holomorphic near `w_0`, `s(w_0)=0`, `s'≠0`. `s'²=P/A` near `w_0`, so `((s∘γ)')²=-r<0`: `(s∘γ)'` is imaginary, `Re s(γ t)=0` near `t_0`, `S(γ t)≤0`.
`(0,1)` is connected, so `T=(0,1)`.
**`omitted_eq_iUnion`.** `⊇`: `O` is closed. `⊆`: M15 gives a partition with nodes `Z`. For each `k` let `γ_k(t)=F(cis(α_k+t(α_{k+1}-α_k)))`. By M05 the boundary function is `G_k(cis θ)`, `d/dθ=iζG_k'(ζ)`, and `A(G_k)=P(G_k)(ζG_k')²` on the arc by continuity from inside, with `A,P≠0` there. So `Q(∂_θF)²=(-P/A)·(-(ζG_k')²)=1`, and `Q(γ_k)γ_k'²=(α_{k+1}-α_k)²>0`. `γ_k(0^+)=F(ζ_k)∈E∪roots`.
So `γ_k` is critical, and its closure contains `F(I_k)` and `F(ζ_k)`. All of `O=F(circle)` is covered.

## Implementation notes
* Only the implication `S(w)∈(-∞,0] ⇒ w∈O` of the local description is proved and used (`eventually_mem_omitted`), by compactness, without the finiteness of the preimages.
* `trajectory_subset` shows that the set of times `t` with `γ t∈O` near `t` is closed and open: `exists_mem_omitted_of_trajectory`, `eventually_trajectory_mem_omitted`, `exists_sqrt_localCoordinate`.
* `omitted_eq_iUnion`: `goluzin_ode_on_arc`, `isCriticalTrajectory_arc`.
