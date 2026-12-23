# M04 Continuity at the cut points (`Welding/Vertices.lean`)
Depends on M01–M03. Library: `TauCeti.circleLIntegral` and the Wolff lemma of `TauCeti/MeasureTheory/Integral/Circle/LIntegral.lean` (`exists_mul_circleLIntegral_lt_of_lintegral_ne_top` for an arbitrary weight, `exists_circleLIntegral_lt_of_lintegral_sq_ne_top`).

**`finite_of_finite_frontier`.** For `x∈A` the vertical line through `x` meets the compact `A`; the point of the intersection with the largest imaginary part is in `frontier A`. So `Re(A)⊆Re(frontier A)`, finite; the same for `Im`.

**`dist_le_of_frontier_subset`** (projection lemma). As above `Re(A)⊆Re(frontier A)⊆⋃_i Re(S_i)`, and `Re(S_i)` is contained in an interval of length `d_i`. `Re(C)` is an interval, so for `x,y∈C` the interval between `Re x` and `Re y` is in `⋃ Re(S_i)`; measures: `|Re x-Re y| ≤ ∑d_i`. Same for `Im`; `|x-y| ≤ |Re|+|Im|`.

**`exists_isGluedMap`.** Let `w,a` be given by M02, `F=laurentMap 1 a` in the disc.
1. *Extension to the arcs.* For each `k`, M03 with `s=s_k`, `(α,β)=I_k` gives `G_k` on `Ω_k=crossingDomain α_k α_{k+1}`. Define `F(cis θ)=G_k(cis θ)`, `θ∈I_k`. `F` is continuous on the closed disc without `0` and without the cut points.
   Glue: `F(cis(refl k θ))=lim_{r→1^-}F(r cis(s_k-θ))=lim G_k(r^{-1}cis θ)=G_k(cis θ)`. So near `cis θ`, `G_k(z)=F(z)` for `|z|≤1` and `=F(e^{is_k}/z)` for `|z|≥1`.
2. *Energy.* `∫_{1/2<|z|<1}|F'|²<∞`: polar coordinates and orthogonality; `F'=-z^{-2}+∑m a_mz^{m-1}`, `∑m|a_m|²<∞`. (Bound `|F'|²≤2|z|^{-4}+2|h'|²` and `∫_{disc}|h'|²=π∑m|a_m|²`.)
3. *Short crosscuts.* Let `ζ_1,…,ζ_N` be the nodes, `ρ_0<1/4` smaller than half the distances between them. `R_j(ρ',ρ)={|z|≤1, ρ'≤|z-ζ_j|≤ρ}`, `C_j(ρ)={|z|≤1,|z-ζ_j|=ρ}`. `ℓ_j(ρ)=∫_{C_j(ρ)}|F'||dz|`. Wolff's lemma for the weight `g(u)=∑_j 1_{|ζ_j+u|<1}|F'(ζ_j+u)|` (centre `0`)
   gives, for every `δ>0`, a radius `ρ<δ` with `∑_jℓ_j(ρ)<δ`; `g²≤N∑_j|F'(ζ_j+u)|²` is integrable in `|u|<ρ_0`. The points of `C_j(ρ)` in the open disc form an arc; the diameter of `F(C_j(ρ))` is at most `ℓ_j(ρ)` (integrate `F'` along the arc; end points by continuity).
4. *Frontier.* `A=⋃_jF(R_j(ρ',ρ))` is compact, and `frontier A⊆⋃_jF(C_j(ρ))∪F(C_j(ρ'))`. Proof: let `z∈R_j`, `ρ'<|z-ζ_j|<ρ`. If `|z|<1`, `F` is open at `z` (nonconstant analytic: `AnalyticAt.eventually_constant_or_nhds_le_map_nhds`). If `z=cis θ`, `θ∈I_k`, then `G_k` is open at `z`. The values
   `G_k(z')` for `z'` near `z` are values of `F` at points of `R_j` or at `e^{is_k}/z'`, near `cis(refl k θ)`. Now `ζ_j` is an end point of `I_k`, `cis α_k` or `cis α_{k+1}`, and `z'↦e^{is_k}/z'` sends it to an end point of `I_{k'}`, a node `ζ_i`, and on the circle it preserves distances (it is `z'↦e^{is_k}\bar z'`). So
   `ρ'<|cis(refl k θ)-ζ_i|<ρ`, and `e^{is_k}/z'∈R_i`.
5. *Cauchy property.* Let `ρ` with `∑ℓ_j(ρ)<δ`. For two points `z,z'` of `{|z|≤1,0<|z-ζ_j|≤ρ}` choose `ρ'` with `∑ℓ_j(ρ')<δ`, smaller than the distances of `z,z'` to `ζ_j`. `R_j(ρ',ρ)` is connected, so the projection lemma, with the `2N` sets `F(C_i(ρ)),F(C_i(ρ'))`, gives `|F(z)-F(z')| ≤ 4δ`.
   So `F` has a limit at `ζ_j`. Define `F(ζ_j)` as the limit; `F` is continuous on the closed disc without `0`.
`HasSimplePole F 1`: `h(z)=∑a_mz^m`. Connectedness of `R_j`: write it as the image of a rectangle in polar coordinates centred at `ζ_j` (for `ρ<1`, `|ζ_j(1-re^{iφ})|≤1 ⇔ r≤2cos φ`, an interval of `φ` for each `r`), or as a union of arcs `C_j(r)` meeting the radius `ζ_j(1-r)`.
