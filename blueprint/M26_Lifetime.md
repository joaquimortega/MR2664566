# M26 The inequality (5.2) (`Applications/Lifetime.lean`)
The paper quotes (5.2) with other constants. The proof here is new, and short. `R=inradius D<∞`, `F` conformal of the disc onto `D`, `w_0=F(0)`.
**`norm_sub_le_log`.** `|F'(z)|≤4R/(1-|z|²)` (M22). Integrate along the radius: `|F(z)-w_0|≤∫_0^{|z|}4R/(1-s²)ds=2R log((1+|z|)/(1-|z|))`.
**`tsum_coeff_sq_le`.** If `R=∞` it is trivial. (`R>0`.)
1. `∫_{disc}(1-|z|²)|F'|²=∑_nn²|a_n|²·2π∫_0^1(1-r²)r^{2n-1}dr=π∑_{n≥1}\frac{n}{n+1}|a_n|² ≥ \frac π2∑_{n≥1}|a_n|²` (`lintegral_radial_mul_deriv_sq`-type computation; do it here for the weight `1-|z|²`, or use M24's lemma with `g(r)=√(1-r²)`; then import it).
2. `(1-r²)≤4(1-r)/(1+r)` since `(1+r)²≤4`. By `norm_sub_le_log`, `(1-|z|)/(1+|z|)≤exp(-|F(z)-w_0|/(2R))`.
3. Change of variables: `∫_{disc}(1-|z|²)|F'|² ≤ ∫_D4e^{-|w-w_0|/(2R)}dw ≤ 4·2π(2R)²=32πR²`. So `∑_{n≥1}|a_n|²≤64R²`.
**In `Main`** (`lintegral_exitTime_le`, `b=32`; for `D=ℂ` the right side is `⊤`): for `z∈D` choose `F(0)=z` (M22), Lemma 5.3 and `½·64`.

## Implementation notes

* The weighted integral is computed with `lintegral_radial_mul_deriv_sq` for `g r = √(1 - r²)`.
