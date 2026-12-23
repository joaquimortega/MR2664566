# M23 The function `J₀` (`Applications/Bessel.lean`)
`J₀(x)=∑(-1)^k(k!)^{-2}(x/2)^{2k}`. Power series with infinite radius: `contDiff` (e.g. from an entire function, or `FormalMultilinearSeries`); it is `H(x²)`, `H(s)=∑(-1)^k(k!)^{-2}4^{-k}s^k` entire; this is `exists_besselJZero_eq` (M24 needs it).
**`besselJZero_ode`**: compare coefficients: `4sH''(s)+4H'(s)+H(s)=0`; with `h_k=(-1)^k(k!)^{-2}4^{-k}`, `4(k+1)k h_{k+1}+4(k+1)h_{k+1}+h_k=4(k+1)²h_{k+1}+h_k=0`. Then `J₀'=2xH'`, `J₀''=2H'+4x²H''`.
**`isLeast_besselZero_aux`**: `J₀(0)=1`, `J₀(3)<0`: with `u=9/4` the terms are `1,-2.25,1.265625,-0.31640625,0.04449…,-0.0040…`; alternating with decreasing moduli from `k=1` on; the partial sum up to `k=4` is `-0.2562…<0`, and the rest is negative. The set of positive zeros is not empty (intermediate value) and closed in `(0,∞)`, bounded away from `0`: `IsLeast` of `sInf`.
**`integral_deriv_besselJZero_sq`**: `y(r)=J₀(jr)`, `(ry')'=-j²ry`. `∫_0^1ry'²=[ryy']_0^1-∫y(ry')'=j²∫ry²`, as `y(1)=0`; `y'=jJ₀'(jr)`, `j>0`.

## Implementation notes

* `J₀` is treated as a power series in `s = x²` with coefficients bounded by `1/k!`; this class is closed under differentiation.
* `besselJZero_zero`, `besselJZero_pos` and `integral_besselJZero_sq_pos` are public here (they are used by `Final/Applications`).
