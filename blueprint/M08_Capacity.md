# M08 Capacity (`Capacity/Chebyshev.lean`)
`logCapacity K=inf_p (max_K|p|)^{1/deg p}`, `p` monic, `deg p≥1` (Chebyshev constant; the definition of the capacity in the paper is the conformal radius, see `logCapacity_eq_conformalRadius`).

`logCapacity_nonneg`: `Real.iInf_nonneg`. The index type is not empty (`X`). `logCapacity_mono`: `max_K|p| ≤ max_L|p|`, monotone powers, `ciInf_mono` (bounded below by `0`). `logCapacity_singleton`: `p=X-a`. `logCapacity_filledHull`: maximum principle in the bounded components: the maxima are equal for each `p`.

**`logCapacity_omitted`**, `≥`. Let `p` be monic of degree `n≥1`, `M=max_O|p|`. `H(z)=p(F(z))z^n` extends to the disc with `H(0)=c^n`. For `M'>M`, by `exists_forall_mem` with `U={|p|<M'}⊇O⊇frontier O`, `|H|<M'` for `|z|` near `1`; maximum principle: `|c|^n≤M'`. So `|c|≤M^{1/n}`.

`≤` (Faber polynomials). (a) For each `n≥1` there is a monic `p_n` of degree `n` and `h_n` holomorphic in the disc, `h_n(0)=0`, with `p_n(F(z))=c^nz^{-n}+h_n(z)`. Induction: for each function `q(z)=∑_{j≤n}β_jz^{-j}+`holomorphic, there is a polynomial `P` of degree `≤n` with `q-P∘F` holomorphic and zero at `0`; subtract `β_nc^{-n}F^n`.
State this as a lemma (`exists_polynomial_sub_holomorphic`), with leading coefficient `β_nc^{-n}`; it is used again in M11.
(b) For `w∈O`, `0<r<1`, and every polynomial `q`: `∮_{|z|=r}q(F)F'/(F-w)dz=-2πi q(w)`. Indeed `q(X)=q(w)+(X-w)s(X)`; `∮s(F)F'dz=0` (derivative of `S∘F`, `S'=s`); `F'/(F-w)=-1/z+`holomorphic in the disc, because `(F-w)z` is holomorphic without zeros.
(c) `∮h_nF'/(F-w)dz=0`, since `h_n(0)=0`. So `|p_n(w)|=|(2πi)^{-1}∮c^nz^{-n}F'/(F-w)dz| ≤ (|c|/r)^n L_r`, `L_r=r max_{|z|=r}|F'|/dist(F(|z|=r),O)`, for all `w∈O`. Hence `logCapacity O ≤ (|c|/r)L_r^{1/n}→|c|/r`, and `r→1`.

**`logCapacity_pos`**: `logCapacity K=logCapacity(filledHull K)=|c|>0`, by `exists_isExteriorMap`.
**`logCapacity_eq_conformalRadius_aux`.** `filledHull K=K`. With `F,c>0` of M07, `f(w)=c/F^{-1}(w)` maps `ℂ∖K` onto `{|w|>c}`; `F(z)=c/z+h(z)` gives `f(w)-w=-h(z)→-h(0)`. Uniqueness: for `f,R` as in the statement `F_1(z)=f^{-1}(R/z)` is an exterior map with omitted set `K` and residue `R`:
`f^{-1}` is holomorphic, and `1/F_1` tends to `0`, so it extends, with derivative `lim 1/(zF_1)=1/R`. By `exists_rotation`, `F_2(z)=F_1(uz)`, so `S=R\bar u`; both positive: `u=1`, `R=S`, `f=g`.
