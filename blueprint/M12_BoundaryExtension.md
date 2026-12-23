# M12 Extension to the circle (`Extremal/BoundaryExtension.lean`)
Depends on M11, M04 (projection argument).

`congr`: `omitted G=omitted F`, `deriv G=deriv F` on the open set `D*`.
**`exists_continuousOn`.** Let `b_1,…,b_l` be the roots of `P` (perhaps none), `M` a bound of `|F|` on `1/4≤|z|<1`. Let `η>0`. On `T_η={1/4<|z|<1, |F(z)-b_i|≥η ∀i}`, `|P(F z)|≥η^{l}` (with multiplicities), so `|F'(z)|²=|A(F)/(P(F)z²)| ≤ C_η²`. Let `z,z'` with `1/2≤|z|,|z'|<1`, `|z-z'|<κ<1/8`; the segment `[z,z']` is in `1/4<|z|<1`.
The interval between `Re F(z)` and `Re F(z')` is in the image by `Re F` of the segment; the part of the segment in `T_η` has image of measure `≤C_ηκ` (the restriction of `F` to `T_η∩[z,z']`: use `MeasureTheory.lintegral_abs_det_fderiv…`/`measure_image_le` for a function with bounded derivative on a measurable set, `addHaar_image_le_mul_of_det_lt`-type or
the elementary covering of an open subset of the segment by intervals, taking `|F-b_i|>η` open), and the rest is in `⋃[Re b_i-η,Re b_i+η]`. So `|Re F(z)-Re F(z')| ≤ 2lη+C_ηκ`; the same for `Im`. So `F` is uniformly continuous on `1/2≤|z|<1`, and extends continuously to `1/2≤|z|≤1`
(`IsDenseInducing.continuousOn_extend`, `UniformContinuousOn` extension). Put `G=F` in `D*`, the extension on the circle.
**`image_sphere`.** `F(ζ)`, `|ζ|=1`, is not in `F(D*)`: if `F(ζ)=F(z_0)`, the values of `F` near `ζ` are taken also near `z_0`, contradiction with injectivity. Conversely let `w∈O`. As `int O=∅`, `w=lim F(z_i)`, `z_i∈D*`; a subsequence converges to `z`, `z≠0`; `F(z)=w`, so `|z|=1`.
