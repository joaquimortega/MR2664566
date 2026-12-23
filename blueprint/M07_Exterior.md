# M07 Exterior maps (`Capacity/Exterior.lean`)
Library: `TauCeti.filledHull`, `riemannMapping`, `isSimplyConnected_of_filledHull_subset`, `IsSimplyConnected.filledHull_subset`, `isSimplyConnected_image_of_differentiableOn_of_injOn`. Notation `O=omitted F`, `D*`.

`differentiableOn`, `deriv_ne_zero`, `tendsto_zero`: from `F=c/z+h`. For `deriv_ne_zero`, `deriv_ne_zero_of_injOn` on the open set `D*`.
`isConnected_image`: image of the connected set `D*`. `O` is closed (`F(D*)` is open) and bounded: `1/F`, `0↦0`, is open at `0`, so `F(D*)` contains `{|w|>R}`.
**`isContinuum_omitted`.** *Nonempty*: if `F(D*)=ℂ`, `F^{-1}` (holomorphic, extended by `0` at `∞`) is a bounded entire function, so constant. *Nontrivial*: if `O={a}` apply the same to `w↦F^{-1}(a+1/w)`, bounded and holomorphic on `ℂ∖{0}`, with value `0` at `w=0`: again a bounded entire function, constant.
*Connected*: suppose `O=O_1⊔O_2`, nonempty compact, disjoint; `a∈O_1`. `D'={1/(w-a) | w∈F(D*)}∪{0}` is the image of the disc by the injective holomorphic map `f(z)=1/(F(z)-a)`, `f(0)=0`, so it is open and simply connected. `O_2'={1/(w-a) | w∈O_2}` is compact, and `ℂ∖D'=O_2'⊔O_1'`, with `O_1'={1/(w-a) | w∈O_1∖{a}}`
closed (in the plane: it is `ℂ∖D'` without `O_2'`, and `O_2'` is relatively open there because `O_1,O_2` are separated). Let `W` be a bounded open neighbourhood of `O_2'` with `closure W∩O_1'=∅`. `C=frontier W` is a compact subset of `D'`, and `O_2'⊆W⊆filledHull C` (`subset_filledHull_of_frontier_subset`). But `filledHull C⊆D'` by simple connectivity. Contradiction.
`filledHull_omitted`: the complement `F(D*)` is connected and unbounded (`filledHull_eq_self` or `mem_filledHull_iff`).

**`exists_forall_mem`.** `T=F(D*)∖U`. `closure F(D*)=F(D*)∪frontier O`, so `T=closure F(D*)∖U` is closed. The set `{z∈D* | F z∈T}∪{0}` is closed in `ℂ`: if `z_i→z`, `|z|=1`, `F(z_i)∈T`, then `F(z_i)` is bounded away from `∞` (`F` is injective and maps a neighbourhood of `0` onto one of `∞`), a subsequence converges to some
`w∈T⊆F(D*)`, `w=F(z')`, and `F^{-1}` is continuous, so `z_i→z'`, a contradiction. A compact subset of the open disc has `|z|≤r`, `0<r<1`.
**`exists_forall_lt_norm`.** `U=ℂ∖F({0<|z|≤r})`; it is open since `F({0<|z|≤r})` is closed (proper at `0`).

**`norm_le_of_omitted_subset`.** `F(D*)⊆G(D*)`; `φ=G^{-1}∘F`, `φ(0)=0`, is holomorphic in the disc (bounded near `0`, or use local inverses), maps it into itself, and `F=G∘φ` near `0` gives `φ'(0)=d/c`. Schwarz: `|d|≤|c|`. **`exists_rotation`**: both inequalities; equality in Schwarz's lemma: `φ(z)=uz`; `F(z)=G(uz)`, so `G(z)=F(u^{-1}z)`.

**`isContinuum_filledHull`, `frontier_filledHull_subset`.** The hull is `K` with the bounded components of `ℂ∖K`, each with frontier in `K`; it is compact, and connected as each component with its closure meets `K` (`isClosed_filledHull`, `frontier_filledHull_sdiff_subset`).
**`exists_isExteriorMap`.** `Ĥ=filledHull K`, `a≠b` in `K`. `D'={1/(w-a) | w∉Ĥ}∪{0}` is open and connected (image of the connected set `ℂ∖Ĥ`, which contains a punctured neighbourhood of `∞`), `1/(b-a)∉D'`. Simply connected, by `isSimplyConnected_of_filledHull_subset` (it asks `filledHull D'⊆D'`): let `x∈filledHull D'∖D'`. The component of `x` in the closed set `ℂ∖D'` is closed and bounded, so compact.
By `IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier` (`TauCeti.Topology.ConnectedComponents`) there is an open `V∋x` with compact closure and `frontier V⊆D'`. As `x≠0` and `x∉D'`, `x=1/(y-a)` with `y∈Ĥ∖{a}`. The set `Y={w∈Ĥ | w≠a, 1/(w-a)∈V}` contains `y` and not `a`, and it is open in `Ĥ`. It is closed in `Ĥ`:
let `w` be a limit of points of `Y`. Then `w≠a` because `V` is bounded; `1/(w-a)∈closure V`; `1/(w-a)∉D'` because `w∈Ĥ`; so `1/(w-a)∉frontier V`, and it is in `V`. This contradicts the connectedness of `Ĥ`. (Library: `TauCeti.isConnected_compl_filledHull`, `TauCeti.isBounded_filledHull`, `TauCeti.exists_isNormalizedRiemannMapOn`.)
The Riemann map `f` of the disc onto `D'`, `f(0)=0`, rotated so that `f'(0)>0`, gives `F=1/f+a`, `c=1/f'(0)`.
**`IsAdmissibleMap.isExteriorMap_inv`, `IsExteriorMap.isAdmissibleMap_inv`**: `f=f'(0)z(1+…)`, zero only at `0`; `1/f=c/z+holomorphic`. For the converse `0∈omitted F`, so `F≠0`; removable singularity at `0`. `1/a∈omitted F` ⇔ `a∉f(D)`, for `a≠0`.
**`IsExteriorMap.image_sphere`.** `O=omitted F`. `F(ζ)`, `|ζ|=1`, is not in `F(D*)`: if `F(ζ)=F(z_0)`, the values of `F` near `ζ` are taken also near `z_0`, contradiction with injectivity. Conversely let `w∈O`. As `int O=∅`, `w=lim F(z_i)`, `z_i∈D*`; a subsequence converges to `z`, `z≠0`; `F(z)=w`, so `|z|=1`.

## Implementation notes
* `exists_forall_mem`: no sequences. The compact set of the values outside `U` in a large disc is covered by the open sets `F({0<‖z‖<r})`.
* `exists_forall_lt_norm`, `image_sphere`: both use `isClosed_image_sdiff_zero` of M06.
* Names: `IsExteriorMap.exists_forall_mem_image` (punctured neighbourhoods of `0` are mapped onto neighbourhoods of `∞`) and `IsExteriorMap.exists_forall_norm_lt` (large values are only taken near `0`; used in M08 and M10) are public.
