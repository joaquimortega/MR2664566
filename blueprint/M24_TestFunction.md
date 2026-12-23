# M24 Lemma 5.2 (`Applications/TestFunction.lean`)
**`dirichletEigenvalue_mul_le_of_radial`.** `u(w)=G(|F^{-1}(w)|²)` on `D`, `0` outside: smooth, support in `F({|z|²≤r})`, compact in `D`; `u≠0`. `v=u∘F=G(|z|²)`, `|∇v|=2|z||G'(|z|²)|`. Conformal invariance (M22): `∫|∇u|²=∫(2|z|G')²`, `∫u²=∫G²|F'|²`. So `λ_D ≤` their quotient; multiply (`∫u²` is positive and finite).
**`lintegral_radial_mul_deriv_sq`.** Polar coordinates (`setLIntegral_ball_eq_lintegral_circleMap` in the toolkit); `F'(z)=∑na_nz^{n-1}`, for `r<1` `(2π)^{-1}∫|F'(re^{iθ})|²dθ=∑n²|a_n|²r^{2n-2}` (Parseval, absolutely convergent), and Tonelli. The term `n=0` is `0`.
**In `Main`** (`dirichletEigenvalue_mul_le`). `H(s)=J₀(j₀√s)`, smooth, `H>0` on `[0,1)`, `H(1)=0`. For `0<ε<1` let `χ_ε(y)=∫_0^yη(s/ε-1)ds`, `η=Real.smoothTransition`: smooth, `χ_ε=0` for `y≤ε`, `0≤χ_ε'≤1`, `y-2ε≤χ_ε(y)≤y` for `y≥0`. `G_ε=χ_ε∘H` on `s<1`, `0` for `s≥1`; it is zero near `1`, so smooth. `|G_ε'|≤|H'|`. So
`λ∫G_ε(|z|²)²|F'|² ≤ ∫(2|z|H'(|z|²))²=2π∫_0^1j₀²J₀'(j₀r)²r dr=2πj₀²∫_0^1J₀(j₀r)²r dr` (M23). Let `ε=1/(k+2)→0`: `G_ε(s)²` increases to `H(s)²` (or Fatou): `λ∫J₀(j₀|z|)²|F'|² ≤ 2πj₀²∫J₀(j₀r)²r dr`. Insert the series and divide by `2π∫J₀(j₀r)²r dr>0`.
The paper states the inequality with the infimum over all conformal maps `F` of the disc onto `D`; this is the inequality for each `F`.

## Implementation notes

* `dirichletEigenvalue_mul_le_of_radial` is split into `exists_testFunction_of_radial` and `lintegral_fderiv_sq_of_radial`.
* The inequality with `J₀` is proved in `Final/Applications.lean`: `exists_radial_approx` gives the smooth functions (with `ε = 1/(k+4)`), and `dirichletEigenvalue_mul_lintegral_le` passes to the limit with Fatou's lemma.
