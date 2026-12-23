# M05 The glued map is conformal (`Welding/Univalence.lean`)
Depends on M04; `TauCeti…LocalDegree`. `F` glued, residue `c`, nodes `ζ_j`, `V=F({ζ_j})` finite. `G_k` = `exists_continuation` = `exists_crossing_of_continuousOn` for `I_k`, `s_k`.
Write `D*=ball 0 1∖{0}`, `X̄=closedBall 0 1∖{0}`, `X̄°=X̄∖{nodes}`. For `z=cis θ`, `θ∈I_k`, let `τz=cis(refl k θ)`. `z~z'` in `X̄°` means `z'=z`, or `|z|=1` and `z'=τz`.

**Charts.** For `z_0∈X̄°` let `g` be `F` (if `|z_0|<1`) or `G_k` (if `z_0∈cis I_k`), holomorphic near `z_0`, and `p(z)=z` if `|z|≤1`, `p(z)=e^{is_k}/z` if `|z|>1`; `g=F∘p` near `z_0`. `p(z)` is near `z_0` or near `τz_0`, and `τz_0≠z_0`. So for `z≠z'` near `z_0`, `p(z)≁p(z')`:
if `|z|,|z'|≤1`, `p` is the identity, and `z'=τz` is impossible because `τz` is near `τz_0≠z_0`; if `|z|,|z'|>1`, `p(z)≠p(z')` are in the open disc; if `|z|≤1<|z'|`, `p(z)` is near `z_0` and `p(z')` is in the open disc near `τz_0`, so they are different and `p(z')` is not on the circle.
`g` is not constant near `z_0`: otherwise `F` is constant on `D*` (identity theorem, `D*` preconnected), but it has a pole.

**Double points.** `B={w∉V | ∃ z≁z' in X̄°, F z=F z'=w, or ∃ z_0∈X̄° with F z_0=w and g'(z_0)=0}`.
* *`B` is open*: (i) `z≁z'` have disjoint `p`-images of small chart neighbourhoods, and both charts are open maps at `z,z'`: values near `w` are taken at inequivalent points. (ii) `g'(z_0)=0`: every value near `w`, `≠w`, is taken at two different points of the chart (`localDegree_card` with degree `≥2`; its hypotheses come from `AnalyticAt.eventually_analyticOnNhd_closedBall_and_ne_and_deriv_ne_zero`, and the order `≥2` from `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`; or `not_injOn_of_deriv_eq_zero` in its quantitative form), so at inequivalent points.
* *`B` is closed in `ℂ∖V`*: `w_i→w∉V`, `z_i≁z_i'`. As `F→∞` at `0`, the points are in a compact subset of `X̄`; subsequences converge to `z,z'`, `F z=F z'=w`, not nodes. If `z≁z'`, `w∈B`. If `z~z'`, then for large `i` there are different points `u_i,u_i'` of the chart at `z` with `p(u_i)=z_i`, `p(u_i')=z_i'`, up to equivalence,
  so `g` is not injective near `z`, and `g'(z)=0` (`exists_injOn_nhds_iff_deriv_ne_zero`). If `w_i` have critical preimages `z_i→z`, `g'(z)=0` by continuity: the chart at `z_i` is the chart at `z` near `z_i` (for `|z_i|<1`, `F=G_k` near `z_i`; for `|z_i|=1`, `z_i∈cis I_k` for large `i`).
* *`B` misses a neighbourhood of infinity*: `F` is bounded on `|z|≥r`; near `0`, `1/F` is holomorphic, vanishes at `0`, with derivative `1/c≠0`, so it is injective in a small disc, with nonzero derivative.
* `ℂ∖V` is connected (complement of a countable set, `Set.Countable.isPathConnected_compl_of_one_lt_rank`). So `B=∅`.
**Surjectivity.** `F(X̄)` is closed (`F→∞` at `0`), `F(X̄)∖V=F(X̄°)∖V` is open and closed in `ℂ∖V`, not empty: `F(X̄)=ℂ`.
**`node_ne`, and `F(D*)∩V=∅`.** Suppose `F(z_0)=F(ζ_j)`, `z_0∈X̄°`. The chart at `z_0` is open: a small neighbourhood of `z_0` covers `F(U∩D)` for a small neighbourhood `U` of `ζ_j`, disjoint from the points used at `z_0,τz_0`. Choose `z∈U∩D` with `F(z)∉V` (`F` is not constant). Then `F(z)∈B`, a contradiction.
**`injOn`, `eq_or_eq_refl`**: `F z=F z'=w`, `z,z'∈X̄°`: by the previous step `w∉V`, so `z~z'`. In terms of angles use `disjoint_arc`, `cis_injOn_Ico`.
`isExteriorWelding`: the fields. `image_sphere`: `F(X̄)=ℂ` and `F(circle)∩F(D*)=∅`. `exists_analytic`: `θ↦G_k(cis θ)`; the derivative is `G_k'(ζ)·iζ≠0` as `B=∅`.
`volume_omitted`: `F(circle)` is `V` with the images by `G_k` of the null sets `cis I_k` (`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`). `interior_omitted`: a nonempty open set has positive measure.

**`unique`.** `H=G-(d/c)F` extends holomorphically to `0` (define `H(0)=h_G(0)-(d/c)h_F(0)`; the value of `G-(d/c)F` at `0` is junk), is continuous on the closed disc and glued. Suppose that it is not constant. By M03 (`exists_crossing_of_differentiableOn`) and the open mapping theorem, each `H(z)`, `z` not a node, is an interior point of `K=H(closedBall 0 1)` (for `|z|=1` the crossing map is not constant, by the identity theorem in the
connected set `crossingDomain`, or just in a neighbourhood of an arc). So `frontier K⊆H(nodes)` is finite, `K` is finite (M04) and connected, so a point: contradiction. (Remark: the paper deduces uniqueness from the removability of `Γ`.)
**`glue_closed`.** On the open interval it is the glue identity; both sides are continuous on `[α_k,α_{k+1}]`, the closure of the open interval (`Set.EqOn.closure`, or `closure_Ioo`).

## Implementation notes

* The relation `z' ∈ {z, τ z}` is `Glued`, and the charts of the written proof are collected in the
  structure `IsChart`: a holomorphic germ `g` at a point of the closed disc that is not a node,
  with `g = F ∘ p`. At a point of an open interval, `p` is `fold`: the identity in the closed disc
  and the reflection `z ↦ e^{is} / z` outside.
* A critical point (`IsCrit`) is defined with any holomorphic extension of `F` across the point; the
  identity theorem shows that the choice does not matter, so no case distinction between interior
  and boundary points is needed when one passes to the limit.
