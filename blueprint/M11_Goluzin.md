# M11 Goluzin's differential equation (`Extremal/Goluzin.lean`; Theorem 1.2)
Depends on M07–M10. `A=∏_{a∈E}(X-a)`, degree `m=|E|≥2`; `K` extremal, `O=omitted F=filledHull K`, `logCapacity K=‖c‖`. `hmin` of M10 is the extremality of `K`.

1. *The polynomial.* `Q(z)=A(F z)/(zF'(z))²` is holomorphic in `D*`; `g(z)=z^{m-2}Q(z)` extends to `0` with the value `c^{m-2}`. By `exists_polynomial_sub` (M08) with `n=m-2` there is `P` monic of degree `m-2` and `R` holomorphic in the disc, `R(0)=0`, with `Q=P∘F+R` in `D*`. (For `m=2`, `P=1`.)
2. *The equation.* Fix `z_0∈D*`, `w_0=F(z_0)∉O`. `ρ=A/(w-w_0)` is holomorphic in `N=ℂ∖{w_0}⊇K`, zero on `E`. By M10, for `t` near `1`, `t>|z_0|`: `0=∮ρ(F)/(z²F')dz=∮(P(F)+R)F'/(F-w_0)dz=2πi(R(z_0)-R(0))` by `circleIntegral_div_sub_apply`. So `R(z_0)=0` for all `z_0∈D*`: `A(F)=P(F)(zF')²`.
3. *No interior points.* Suppose `w_1∈int O`, `w_1∉E`. Choose `δ` with `closedBall w_1 δ⊆int O∖E`, `K_1=O∖ball w_1 δ`. `K_1` is a continuum: if `K_1=X⊔Y` (closed), the circle `|w-w_1|=δ` is in one of them, `X`, and `O=(X∪ball)⊔Y`, both closed, contradicts the connectedness of `O`. `E⊆K_1`. `filledHull K_1=O`: `subset_filledHull_of_frontier_subset` with `S=closedBall w_1 δ` gives `O⊆filledHull K_1`; and `filledHull K_1⊆filledHull O=O` (`filledHull_mono`). Apply M10 to `K_1` (same `F`) with `N=ℂ∖{w_1}`, `ρ=A/(w-w_1)`: `0=∮(P∘F)F'/(F-w_1)dz=-2πiP(w_1)` (`circleIntegral_div_sub`, `R=0`). So `P` vanishes on the infinite set `int O∖E`, a contradiction.
4. `K=O`: `frontier O⊆K⊆O` (M07) and `O=frontier O`.
In 3 the hypothesis `hmin` for `K_1` is the same as for `K`: it speaks of all the continua that contain `E`.

## Implementation notes
* Step 1: `z^{m-2}Q(z)` is written directly as `∏(c+z(h z-a))/(-c+z²h' z)²`, where `F z=c/z+h z` (`exists_pole_form`), so there is no removable singularity to treat.
* The variational identity used in steps 2 and 3 is one lemma, `eventually_circleIntegral_eq_zero`; the steps are `goluzin_remainder_eq_zero` and `goluzin_interior_eq_empty`.
