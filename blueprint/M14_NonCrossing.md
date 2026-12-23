# M14 Two pairs do not cross (`Extremal/Crossing.lean`)
Library: `TauCeti.IsJordanCurve.not_isPreconnected_compl`. `x_1=cis θ_1`, `x_2=cis θ_2`, `y_1=cis φ_1`, `y_2=cis φ_2`, in this cyclic order. `p=F(x_1)=F(y_1)`, `p'=F(x_2)=F(y_2)`; both in `O=omitted F`. Suppose `p≠p'`. `O=F(circle)` by M07 `image_sphere`.
1. The closed chord `[x_1,y_1]` avoids `0`, and its open part is in the disc. `F` is continuous on it, injective on the open chord, with values in `F(D*)`, disjoint from `O∋p`; so `C=F([x_1,y_1])` is a Jordan curve: `t↦F(x_1+t(y_1-x_1))` on `[0,1]` with the ends identified gives a continuous injection of `AddCircle 1` (compact to Hausdorff: `Continuous.isClosedEmbedding`, homeomorphism onto the image), and `AddCircle ≃ₜ Circle`.
2. The disc without the chord is `D_1⊔D_2`, intersections of the disc with the open half planes of the line `x_1y_1` (convex, so connected; without `0` still connected: the first example of `scratch/rv3_e.lean` in the main folder is a compiled proof). `x_2` and `y_2` are in different open half planes, because of the cyclic order: the side of `cis θ` is the sign of `cos(θ-(θ_1+φ_1)/2)-cos((φ_1-θ_1)/2)`. `x_2∈closure D_1`, `y_2∈closure D_2`.
3. `W=F(D_1∖0)∪{p'}∪F(D_2∖0)` is connected: `p'` is in the closure of each `F(D_i∖0)` (continuity at `x_2`, `y_2`; use `IsConnected.subset_closure` for `F(D_i∖0)∪{p'}` and a common point). `W∩C=∅` (injectivity; `p'∈O`, `p'≠p`).
4. `W` is dense in `ℂ∖C`: `O` has no interior, so `F(D*)` is dense in the plane, and `F(D*)∖C⊆W`; `ℂ∖C` is open. So `W⊆ℂ∖C⊆closure W`, and `ℂ∖C` is connected (`IsPreconnected.subset_closure`). Contradiction with the Jordan curve theorem.

## Implementation notes
* The side of the chord is the private function `chordSide m δ z = Re(z·cis(-m)) - cos δ`, with `θ_1=m-δ`, `φ_1=m+δ`.
* The Jordan curve is obtained by `isJordanCurve_image_segment` (`AddCircle.liftIco`).
