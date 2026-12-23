# M17 Weldings are extremal (`Extremal/LengthArea.lean`)
Depends on M05, M07, M16, `TauCeti…Conformal/Area` (`lintegral_image_eq_lintegral_enorm_deriv_sq_mul`). `q` from M16, holomorphic on `ℂ∖F(leafPoints)⊇G(D*)`. `D_ε={ε<|z|<1}`.
1. `p(z)=z²q(G z)G'(z)²` is holomorphic in `D*`. As `w→∞`, `w=F(u)`, `u→0`, `w²q(w)=F(u)²/(uF'(u))²→1`; and `z²G'²/G²→1` as `z→0`. So `p→1`: `p` extends to the disc with `p(0)=1`, and for `r<1` the mean of `|p|` on `|z|=r` is at least `1`.
2. Areas. `∫_{D_ε}|p||z|^{-2}=∫_{D_ε}|q(G)||G'|²=∫_{G(D_ε)}|q|`. `omitted F` is null, so this is `∫_{F^{-1}(G(D_ε))}|q(F)||F'|²=∫_{F^{-1}(G(D_ε))}|u|^{-2}`.
3. For `0<κ<|c|/|d|` and small `ε`, `F({0<|u|<κε})⊆G({0<|z|<ε})`: for `F(u)=G(z)`, `|u||G(z)|/|c|→1`, `|z||G(z)|/|d|→1` as `u→0`, so `|z|/|u|→|d|/|c|<1/κ`; and `F(u)∈G(D*)` for small `u`. By injectivity of `G`, `F^{-1}(G(D_ε))⊆{κε≤|u|<1}`.
4. So `2πlog(1/ε) ≤ ∫_{D_ε}|p||z|^{-2} ≤ 2πlog(1/(κε))`, `κ≤1`. Hence `|c|/|d|≤1`. This is `norm_le`.
5. *Equality.* `|c|=|d|`: for every `κ<1`, and small `ε`, `∫_{D_ε}(|p|-1)|z|^{-2} ≤ 2πlog(1/κ)`. The inner integral over each circle is `≥0`, so for fixed `0<r_1<r_2<1`, `∫_{r_1<|z|<r_2}(|p|-1)|z|^{-2}≤0`, and the mean of `|p|` is `1=p(0)` for all `r` (continuity). `mean(|p|-Re p)=0` with `|p|≥Re p`: `|p|=Re p` in the disc, `p` is real, so constant: `p=1`.
6. Near `0` let `H=F^{-1}∘G`, holomorphic, `H(0)=0`, `H'(0)=c/d≠0`. `1=z²q(F(H))F'(H)²H'²=(zH'/H)²`. As `zH'/H→1`, `zH'=H`, `H(z)=λz`, `|λ|=|c/d|=1`. `G(z)=F(λz)` near `0`, so on `D*` (identity theorem).

## Implementation notes
* The data common to both theorems is `IsExteriorWelding.exists_density`. Step 1 is `tendsto_density`, step 2 `lintegral_meanNorm_eq_area` and `lintegral_area_le`, step 3 `eventually_exists_preimage_lt`.
* Step 3 is proved with preimages of single points: for small `u` the point `z` with `G z = F u` satisfies `κ|z|<|u|`.
* Step 5 is `integral_meanNorm_div_le`, `meanNorm_eq_two_pi`, `im_eq_zero_of_meanNorm`, `eq_one_of_area_le`; step 6 is `exists_transition` and `eventually_log_deriv_transition`.
* The integrals on annuli are lower integrals in polar coordinates (Tau Ceti's `circleLIntegral`).
