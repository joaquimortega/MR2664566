# M08 Capacity (`Capacity/Chebyshev.lean`)
`logCapacity K=inf_p (max_K|p|)^{1/deg p}`, `p` monic, `deg p≥1` (Chebyshev constant; the definition of the capacity in the paper is the conformal radius, see `logCapacity_eq_conformalRadius`).

`logCapacity_nonneg`: `Real.iInf_nonneg`. The index type is not empty (`X`). `logCapacity_mono`: `max_K|p| ≤ max_L|p|`, monotone powers, `ciInf_mono` (bounded below by `0`). `logCapacity_singleton`: `p=X-a`. `logCapacity_filledHull`: maximum principle in the bounded components: the maxima are equal for each `p`.

**`logCapacity_omitted`**, `≥`. Let `p` be monic of degree `n≥1`, `M=max_O|p|`. `H(z)=p(F(z))z^n` extends to the disc with `H(0)=c^n`. For `M'>M`, by `exists_forall_mem` with `U={|p|<M'}⊇O⊇frontier O`, `|H|<M'` for `|z|` near `1`; maximum principle: `|c|^n≤M'`. So `|c|≤M^{1/n}`.

**`exists_polynomial_sub`.** Induction on `n`. `n=0`: `P=C(g 0)`, `R=g-g(0)`. `n+1`: `g(z)-g(0)c^{-(n+1)}(c+zh(z))^{n+1}` vanishes at `0`, so it is `zg_1(z)`; apply the case `n` to `g_1` and add `g(0)c^{-(n+1)}X^{n+1}`.
**`circleIntegral_div_sub`**, **`circleIntegral_div_sub_apply`.** `P(X)=P(w)+(X-w)s(X)`; `∮s(F)F'dz=0` (derivative of `S∘F`, `S'=s`); `F'/(F-w)=-1/z+`holomorphic in the disc, because `(F-w)z` is holomorphic without zeros. If `w=F(z_0)`: `F'/(F-F(z_0))=1/(z-z_0)-1/z+`holomorphic, because `(F-F(z_0))z/(z-z_0)` is holomorphic without zeros (value `-c/z_0` at `0`). Cauchy's formula for `R`.

`≤` (Faber polynomials). Apply the first lemma to the constant `g=c^n`: `p_n` monic of degree `n` (`Polynomial.monic_of_natDegree_le_of_coeff_eq_one`) and `R_n`, `R_n(0)=0`, with `p_n(F)+R_n=c^nz^{-n}` in `D*`. For `w∈O`, `0<r<1`, by the second lemma `-2πi p_n(w)=∮c^nz^{-n}F'/(F-w)dz`.
So `|p_n(w)| ≤ (|c|/r)^n L_r`, `L_r=r max_{|z|=r}|F'|/dist(F(|z|=r),O)`. Hence `logCapacity O ≤ (|c|/r)L_r^{1/n}→|c|/r`, and `r→1`.

`logCapacity_image_add`, `logCapacity_image_conj`: change of the polynomial, `p(X-a)` and the conjugate of the coefficients; true for all sets, by a bijection of the index type (`Equiv.iInf_congr`).
**`logCapacity_pos`**: `logCapacity K=logCapacity(filledHull K)=|c|>0`, by `exists_isExteriorMap`.
**`logCapacity_eq_conformalRadius_aux`.** `filledHull K=K`. With `F,c>0` of M07, `f(w)=c/F^{-1}(w)` maps `ℂ∖K` onto `{|w|>c}`; `F(z)=c/z+h(z)` gives `f(w)-w=-h(z)→-h(0)`. Uniqueness: for `f,R` as in the statement `F_1(z)=f^{-1}(R/z)` is an exterior map with omitted set `K` and residue `R`:
`f^{-1}` is holomorphic, and `1/F_1` tends to `0`, so it extends, with derivative `lim 1/(zF_1)=1/R`. By `exists_rotation`, `F_2(z)=F_1(uz)`, so `S=R\bar u`; both positive: `u=1`, `R=S`, `f=g`.

## Implementation notes
* The upper bound is proved for `‖c‖/r` with `L_r+1` in place of `L_r`, so that the constant is positive (`logCapacity_omitted_le_div`). The lower bound is `pow_norm_le_sSup_norm_eval`.
* Uniqueness of the conformal radius: `R` and `S` are identified with the capacity by `IsExteriorMap.logCapacity_omitted`; `exists_rotation` is only used for the equality of the maps.
* The simple pole of `z ↦ f^{-1}(R/z)` comes from the removable singularity theorem applied to `f^{-1}v-v`.
