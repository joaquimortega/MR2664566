# M06 The area theorem and Koebe's theorems (`Capacity/Koebe.lean`)
Quoted in the paper; not in the libraries.

**`norm_deriv_le_of_injOn`.** `F=c/z+h`, `h_1=h'(0)`. Subtract `h(0)`: `F=c/z+h_1z+O(z²)`.
* Let `T(u)=u+μ\bar u`, `μ=h_1ε²/\bar c` (real linear, `|det T|=|1-|μ|²|≤1`, injective for small `ε`). For `|z|=ε`, `u=c/z` satisfies `z=ε²\bar u/\bar c`, so `F(z)=T(c/z)+O(ε²)` and `|T^{-1}F(z)| ≤ |c|/ε+Cε²`.
* `A=ℂ∖F({0<|z|<ε})` is compact (it is closed by the open mapping theorem, bounded as `F` maps a punctured neighbourhood of `0` onto one of `∞`). `frontier A⊆F({|z|=ε})`: a frontier point is a limit of `F(z_i)`, `|z_i|<ε`, `z_i→z`, `z≠0`, and if `|z|<ε` it would be in the open image.
  The maximum of `|T^{-1}w|` on `A` is attained on the frontier (on a ray). So `A⊆T(closedBall 0 (|c|/ε+Cε²))`, and `|A| ≤ π(|c|/ε+Cε²)²`.
* By injectivity `F({ε<|z|<1})⊆A`. Its area is `∫_{ε<|z|<1}|F'|²` (`TauCeti…Area`), and for each radius `ρ`, the mean of `|F'|²` on `|z|=ρ` is at least `|c|²ρ^{-4}+|h_1|²` (Bessel's inequality for the Fourier coefficients `-2` and `0` of `F'(ρe^{iθ})`: `-cρ^{-2}` and `h_1`). So
  `π|c|²(ε^{-2}-1)+π|h_1|²(1-ε²) ≤ π|c|²ε^{-2}+O(ε)`, and `ε→0` gives `|h_1| ≤ |c|`.

**`norm_iteratedDeriv_two_le`.** `f=f(0)+a_1z+a_2z²+…`, `a_1≠0` (`deriv_ne_zero_of_injOn`). `f(z)-f(0)=z g(z)`, `g≠0` in the disc; let `k` be a holomorphic square root of `g` in the disc; `φ(z)=z k(z²)`, `φ(z)²=f(z²)-f(0)`; `φ` is odd and injective: `φ(z)=φ(z')` ⇒ `z²=z'²`, and `z'=-z` gives `φ(z)=0`, `z=0`.
`1/φ=1/(z k(z²))=k(0)^{-1}/z-k'(0)k(0)^{-2}z+…`; the area theorem gives `|k'(0)| ≤ |k(0)|`. `k(0)²=a_1`, `2k(0)k'(0)=a_2`: `|a_2| ≤ 2|a_1|`; `f''(0)=2a_2`.

**`ball_subset_image`.** If `w∉f(D)`, `f_1=(f-f(0))/(1-(f-f(0))/(w-f(0)))` is holomorphic and injective with `a_1`, `a_2'=a_2+a_1²/(w-f(0))`. So `|a_1|²/|w-f(0)| ≤ 4|a_1|`.
**`ball_subset_image_of_mem`**: apply it to `f(( ζ+z)/(1+\bar zζ))`, derivative at `0`: `(1-|z|²)f'(z)`; the automorphism maps the disc onto itself.
**`norm_sub_le_growth`.** Bieberbach for the same function: `|(1-|z|²)f''(z)/f'(z)-2\bar z| ≤ 4`. Along `z=re^{iφ}`: `d/dr log|f'| = Re(e^{iφ}f''/f') ≤ (4+2r)/(1-r²)=d/dr log((1+r)/(1-r)³)`. So `|f'(re^{iφ})| ≤ |f'(0)|(1+r)/(1-r)³`, and integrating, `|f(z)-f(0)| ≤ |f'(0)| r/(1-r)²`.

## Implementation notes
* Area theorem: the inclusion `A⊆T(closedBall 0 M)` is not proved by the maximum of `‖T^{-1}w‖` on `A`. The exterior of the ellipse is connected, avoids the image of the circle of radius `ε` and meets the image of the punctured disc, so it lies in that image (`subset_image_punctured_ball`, `image_annulus_subset_shear`).
* The two Fourier coefficients of Bessel's inequality are computed with the mean value property only.
* Names: `tendsto_div_add_cobounded` (`c/z+h` tends to `∞` at `0`) and `isClosed_image_sdiff_zero` (images of punctured compact sets are closed) are public and also used in M07.
