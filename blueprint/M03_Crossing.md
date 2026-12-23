# M03 Continuation across an arc (`Welding/Crossing.lean`)
Depends on M02 (only the structure `HasBoundaryCoeff`). `w∈L²`, coefficients `c` (at `-1`), `a_m` (at `m≥0`); `s∈ℝ`, `α<β<α+2π`; `w(s-θ)=w(θ)` a.e. on `(α,β)`.

`isOpen_crossingDomain`: complement of the union of `{0}` and the compact `cis([β,α+2π])`. `cis_mem_crossingDomain`: `cis_injOn_Ico α` (with `cis(α+2π)=cis α`).

**`exists_crossing`.** `v(θ)=w(θ)-w(s-θ)`, zero a.e. on `(α,β)`. `w(s-θ)` has coefficients `c e^{-is}` at `+1` and `a_m e^{ims}` at `-m`. Let `C(z)=(2π)^{-1}∫_α^{α+2π} v(θ) cis θ/(cis θ-z) dθ` (Cauchy integral). The integral is over `[β,α+2π]`.
* `C` is holomorphic off the closed arc `cis[β,α+2π]` (differentiation under the integral; `v∈L¹`; the kernel is bounded on compact sets. `hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
* `|z|<1`: geometric series `cisθ/(cisθ-z)=∑_{n≥0}z^n cis(-nθ)`, so `C(z)=∑_{n≥0}v̂_n z^n = ∑_{m≥0}a_m z^m - a_0 - c e^{-is}z` (the coefficient `v̂_0=a_0-a_0=0`, `v̂_1=a_1-ce^{-is}`, `v̂_n=a_n`, `n≥2`).
* `|z|>1`: `C(z)=-∑_{n≥1}v̂_{-n}z^{-n}`, `v̂_{-1}=c-a_1e^{is}`, `v̂_{-m}=-a_me^{ims}`: `C(z)=-c/z+∑_{m≥1}a_m(e^{is}/z)^m`.
* `G(z)=C(z)+c/z+a_0+c e^{-is}z`. Inside `G=c/z+∑a_mz^m`; outside `G=∑_{m≥0}a_m(e^{is}/z)^m+c/(e^{is}/z)`, that is `laurentMap c a (e^{is}/z)`.
The series converge absolutely for `|z|<1` because `a` is bounded.

**`hasBoundaryCoeff_of_continuousOn`.** `F(z)=c/z+h(z)`, `h=∑a_mz^m`. For `0<r<1`, `(2π)^{-1}∫F(r cisθ)cis(-nθ)dθ` equals `a_n r^n` (`n≥0`), `c/r` (`n=-1`), `0` (`n≤-2`). Let `r→1`: `F` is uniformly continuous on `1/2≤|z|≤1`.

**`exists_crossing_of_continuousOn`.** Apply the two previous results. On `cis(α,β)`, `G` is continuous in the open set `crossingDomain`, `F` is continuous on the closed disc without `0`, and they agree inside: so `G=F` there (limits along radii). For `|z|>1`, `G z=laurentMap c a (e^{is}/z)=F(e^{is}/z)`; for `|z|=1`, take limits from outside.

**`exists_crossing_of_differentiableOn`.** `F(z)=H(z)+1/z+e^{-is}z`. It has a simple pole with residue `1`, and `z↦e^{is}/z` exchanges the two added terms, so `F` has the same symmetry on the arc. Take `G_F-1/z-e^{-is}z`.
At `z=0` nothing is claimed, `0∉crossingDomain`.

## Implementation notes

* No relation between `α` and `β` is assumed: the density `w θ - w (s - θ)` vanishes on the arc, so
  its Cauchy integral over one period is holomorphic in `crossingDomain α β` in every case.
* The two expansions of the Cauchy integral are `cauchy_density_of_norm_lt` and
  `cauchy_density_of_one_lt_norm`.
* The module also contains `HasSimplePole.analyticAt`, `HasSimplePole.not_eventually_const` and
  `tendsto_ofReal_mul`, used by the later modules.
