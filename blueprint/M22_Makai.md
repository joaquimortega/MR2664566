# M22 The theorem of Makai and Hayman (`Applications/Makai.lean`; Theorem 5.1)
The paper quotes it. Here `a=1/16`.
**`exists_conformal`.** `exists_bijOn_ball_differentiableOn_invFunOn` composed with a disc automorphism. **`ofReal_le_inradius`**: `ball_subset_image_of_mem` and the definition of `inradius` as a supremum.
**`lintegral_hardy_disc`.** `φ=√(1-|z|²)>0` in the disc. `∂_xφ=-x/φ`, `Δφ=-φ^{-1}-φ^{-3}`, i.e. `-Δφ/φ=φ^{-4}+φ^{-2}≥(1-|z|²)^{-2}`. The field `X=u²∇φ/φ` is `C¹` with compact support in the disc (extended by `0`), so `∫div X=0`: `0=∫(2u∇u·∇φ/φ+u²Δφ/φ-u²|∇φ|²/φ²) ≤ ∫(|∇u|²+u²Δφ/φ)`. So `∫u²(1-|z|²)^{-2}≤∫|∇u|²`.
Use real partial derivatives; the integral of a derivative of a `C¹` function with compact support is `0` (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). `‖fderiv ℝ u z‖²=(∂_xu)²+(∂_yu)²` for the operator norm (dual of the Euclidean norm); it is enough to have `≥`.
**`dirichletEigenvalue_ge`.** `D=ℂ`: `inradius=⊤`, trivial. Otherwise let `F` be a conformal map of the disc onto `D`. For a test function `u`, `v=u∘F` (zero outside the disc) is `C^∞`, `tsupport v=F^{-1}(tsupport u)` compact in the disc. `|∇v|=|F'||∇u∘F|`, so `∫|∇v|²=∫_D|∇u|²`. If `R=inradius D<∞`, `|F'(z)|≤4R/(1-|z|²)`:
`∫u²=∫v²|F'|² ≤ 16R²∫v²(1-|z|²)^{-2} ≤ 16R²∫|∇v|²=16R²∫|∇u|²`. `∫u²>0`. In `ℝ≥0∞`: `1/(16R²)≤∫|∇u|²/∫u²`. The conformal invariance is `lintegral_fderiv_comp_sq`, and `contDiff_indicator_comp` gives the test function (both are used in M24): in the ball the indicator is locally `u∘F` and `‖fderiv‖=‖F'‖‖(fderiv u)(F z)‖`; outside the closed ball it is locally `0`; the circle is null; then `TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul`, which also gives `∫u²=∫v²|F'|²`.

## Implementation notes

* The field of Hardy's inequality is written as `-u² (x, y) / (1 - |z|²)`, without the square root `φ`. The proof is split into `fderiv_hardy_field` (divergence), `integral_hardy_le` (integration and completion of squares) and `lintegral_hardy_disc`.
* New public lemmas: `ofReal_le_inradius_of_ball_subset`, `inradius_univ`, `lintegral_enorm_sq_ne_zero`, `lintegral_enorm_sq_ne_top`, `lintegral_enorm_sq_of_bijOn` (used also in M24).
* The final theorem is `dirichletEigenvalue_ge`.
* `exists_conformal` follows the document. Tau Ceti has `exists_bijOn_self_apply_eq_of_isSimplyConnected` (`RiemannMapping/Equivalence`), which would shorten it, but that module is not built in the package store.
