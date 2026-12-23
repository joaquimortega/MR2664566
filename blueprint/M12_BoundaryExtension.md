# M12 Extension to the circle (`Extremal/BoundaryExtension.lean`)
Depends on M11, M04 (projection argument).

`congr`: `omitted G=omitted F`, `deriv G=deriv F` on the open set `D*`.
**`exists_continuousOn`.** Let `b_1,…,b_l` be the roots of `P` (perhaps none), `M` a bound of `|F|` on `1/4≤|z|<1` (finite: near the circle by M07 `exists_forall_mem`, and compactness). Let `η>0`. On `T_η={1/4<|z|<1, |F(z)-b_i|≥η ∀i}`, `|P(F z)|≥η^{l}` (with multiplicities), so `|F'(z)|²=|A(F)/(P(F)z²)| ≤ C_η²`. Let `z,z'` with `1/2≤|z|,|z'|<1`, `|z-z'|<κ<1/8`; the segment `[z,z']` is in `1/4<|z|<1`.
The interval between `Re F(z)` and `Re F(z')` is in the image by `Re F` of the segment; the part of the segment in `T_η` has image of measure `≤C_ηκ` (`addHaar_image_le_lintegral_abs_det_fderiv` on the open set of parameters of the segment where `|F-b_i|>η` for all `i`), and the rest is in `⋃[Re b_i-η,Re b_i+η]`. So `|Re F(z)-Re F(z')| ≤ 2lη+C_ηκ`; the same for `Im`. So `F` is uniformly continuous on `1/2≤|z|<1`, and extends continuously to `1/2≤|z|≤1`
(`continuousOn_extendFrom` with `A=ball 0 1∖{0}`, `B=closedBall 0 1∖{0}`, `extendFrom_extends`; only the limit at each point of the circle is needed, by the Cauchy criterion). Put `G=F` in `D*`, the extension on the circle.
**`image_sphere`.** From M07 `IsExteriorMap.image_sphere`.

## Implementation notes
* `T_η` uses the condition `|F-b_i|>η`, and the points `z,z'` satisfy `1/4<|w|<1` on the whole segment with `κ≤1/16`.
* The projection argument is applied to the two real coordinates of `F` on the segment (`norm_sub_le_of_deriv_le_of_discs`); the limit at a point of the circle is `exists_tendsto_of_norm_eq_one`.
