# M11 Goluzin's differential equation (`Extremal/Goluzin.lean`; Theorem 1.2)
Depends on M07–M10. `A=∏_{a∈E}(X-a)`, degree `m=|E|≥2`; `K` extremal, `O=omitted F=filledHull K`, `logCapacity K=‖c‖`. `hmin` of M10 is the extremality of `K`.

1. *The polynomial.* `Q(z)=A(F z)/(zF'(z))²` is holomorphic in `D*`; `Q=c^{m-2}z^{2-m}+…` at `0`. By the lemma of M08 (a) there is `P` monic of degree `m-2` with `R=Q-P∘F` holomorphic in the disc and `R(0)=0`. (For `m=2`, `Q(0)=1`, `P=1`.)
2. *Logarithmic derivative.* For `z_0∈D*`: `F'/(F-F(z_0))=1/(z-z_0)-1/z+`holomorphic in the disc, since `(F-F(z_0))z/(z-z_0)` is holomorphic without zeros (injectivity; `F'(z_0)≠0`; value `-c/z_0` at `0`). For `w_1∈O`: `F'/(F-w_1)=-1/z+`holomorphic.
3. *The equation.* Fix `z_0∈D*`, `w_0=F(z_0)∉O`. `ρ=A/(w-w_0)` is holomorphic near `K`, zero on `E`. By M10, for `t` near `1`, `0=∮ρ(F)/(z²F')dz=∮Q F'/(F-w_0)dz=∮(P∘F)F'/(F-w_0)dz+∮R F'/(F-w_0)dz`. The first integral is `P(w_0)·2πi(1-1)=0` (write `P(X)=P(w_0)+(X-w_0)s(X)`; `s(F)F'` has a primitive).
   The second is `2πi(R(z_0)-R(0))=2πiR(z_0)`. So `R(z_0)=0` for all `z_0`: `A(F)=P(F)(zF')²`.
4. *No interior points.* Suppose `w_1∈int O`, `w_1∉E`. Choose `δ` with `closedBall w_1 δ⊆int O∖E`, `K_1=O∖ball w_1 δ`. `K_1` is a continuum: if `K_1=X⊔Y` (closed), the circle `|w-w_1|=δ` is in one of them, `X`, and `O=(X∪ball)⊔Y`, both closed, contradicts the connectedness of `O`. `E⊆K_1`. `filledHull K_1=O`:
   `ℂ∖K_1=ball⊔(ℂ∖O)`, two disjoint open connected sets, the second unbounded. Apply M10 to `K_1` (same `F`) with `ρ=A/(w-w_1)`: `0=∮(P∘F)F'/(F-w_1)dz=-2πiP(w_1)`. So `P` vanishes on the infinite set `int O∖E`, a contradiction.
5. `K=O`: `frontier O⊆K⊆O` (M07) and `O=frontier O`.
In 4 the hypothesis `hmin` for `K_1` is the same as for `K`: it speaks of all the continua that contain `E`.
