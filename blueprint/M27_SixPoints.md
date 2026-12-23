# M27 Proposition 5.4 (`Applications/SixPoints.lean`)
`ψ(z)=-1/k(z/R³)`, `u=z/R³`: `ψ=-(1-u)²/u=2-u-1/u`. `μ=|ψ(-8)-ψ(1)|`, `φ=(ψ-ψ(1))/μ`.
**`phi_bijOn`.** `u↦u+1/u` is a bijection of the punctured disc onto `ℂ∖[-2,2]` (the two solutions of `u²-vu+1=0` have product `1`; both on the circle iff `v∈[-2,2]`). So `ψ` maps `ball 0 R³∖{0}` onto `ℂ∖[0,4]`. `ψ(1)=-(1-R^{-3})²R³<0`; `ψ(-8)=(1+8R^{-3})²R³/8>4`, because `(1+x)²/x>4` for `x=8R^{-3}∈(0,1)`. So `φ(1)=0`, `φ(-8)=1`, `[0,4]` goes to `[s,t]`,
`s=-ψ(1)/μ>0`, `t=(4-ψ(1))/μ<1`.
**`segment_subset`.** `E'=sixPoints` is finite, symmetric (`φ(\bar z)=\overline{φ(z)}`), contains `0,1`. By uniqueness `K=\bar K` (`logCapacity_image_conj`). `K=omitted F`, `c>0` real (M18, M07). `\overline{F(\bar z)}` is an exterior map with the same omitted set and residue `c`; by `exists_rotation` it is `F(uz)`, `u=1`. So `F` is real on `(-1,1)∖0`, and if `F(z)` is real, `F(\bar z)=F(z)`, `z` is real. `F` is continuous and injective on
`(0,1)`, so monotone, with limit `+∞` at `0^+`: `F((0,1))=(t_1,∞)`; `F((-1,0))=(-∞,s_1)`. So `K∩ℝ=[s_1,t_1]`, an interval that contains `0` and `1`.
**`exists_cube_root`.** `g(ζ)=ζg_1(ζ)`, `g_1≠0` in the disc; `k` a holomorphic cube root of `g_1`; `f(z)=zk(z³)`. `f(z)³=g(z³)`; injective: `f(z)=f(z')` ⇒ `z³=z'³`, `k(z³)=k(z'³)≠0` ⇒ `z=z'`.
**In `Main`** (`proposition_5_4`; the statement excludes `w_j=0`, where `φ` is not defined). `F` as above, residue `c=logCapacity K>0`. `F(D*)=ℂ∖K⊆ℂ∖[s,t]`, so `g=φ^{-1}∘F` maps `D*` into `ball 0 R³∖{0}`, injective, `φ^{-1}` holomorphic on `ℂ∖[s,t]`; `g→0` at `0`, because for `ε≤|z|<R³`, `|φ(z)|≤(4+R³/ε+|ψ(1)|)/μ`; so `g(0)=0` extends it; `g(disc)={u∈ball 0 R³ | u=0 or φ(u)∉K}=:Ω`. The cube root `f` of `g` maps the disc into `{z | z³∈Ω}=domainD R K`; onto:
if `z³=g(ζ)`, `ζ=η³`, `f(η)³=z³`, `z=ω f(η)=f(ωη)`, `ω³=1` (`f(ωη)=ωf(η)`). `φ(z)·z→-R³/μ` as `z→0`, `F(z)z→c`: `|g'(0)|=R³/(μc)`; `|f'(0)|³=|g'(0)|`. So `1/|f'(0)|=R^{-1}(μc)^{1/3}`. For another map `f_1` onto the same domain, `f_1(0)=0`, Schwarz's lemma for `f^{-1}∘f_1` and its inverse gives `|f_1'(0)|=|f'(0)|`.

## Implementation notes

* `segment_subset` does not compute the images of `(0, 1)` and `(-1, 0)` and does not use monotonicity: if `x ∈ (0, 1)` is a value of `F`, then by the intermediate value theorem so is `0` or `1`, which lie in `K`. Its steps are `image_conj_of_isExtremalContinuum`, `apply_conj_of_image_conj_omitted` and `exists_apply_eq_zero_or_one`.
* The assembly of Proposition 5.4 is in `Final/Applications.lean`; surjectivity of the cube root follows from a count of the roots of `X³ - z³`, and `g → 0` at the origin from the boundedness of `g` and `F → ∞`.
* The paper assumes `R > 4` (p. 165) and `R > 1` (p. 167) in different places; `R > 2` is what is needed.
