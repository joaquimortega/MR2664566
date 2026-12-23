# M09 The two problems (`Capacity/Problems.lean`)
Depends on M06–M08, `TauCeti…Hurwitz`, `Montel.Basic`.

`IsAdmissibleMap.norm_deriv_le`: `a∉f(D)⊇ball 0 (|f'(0)|/4)`.
**`exists_subseq_tendsto`.** Growth theorem: `|f_k(z)| ≤ M|z|/(1-|z|)²`, locally bounded; Montel. Derivatives: Weierstrass (`TendstoLocallyUniformlyOn.deriv`).
**`isAdmissibleMap_of_tendsto`.** `g` is not constant. Injective: Hurwitz (`hurwitz_injOn`; the alternative is a constant limit). `a∉g(D)`: `f_k-a_k` has no zeros and tends locally uniformly to `g-a`, which is not identically zero, so it has no zeros. `g(0)=0`.
**`exists_isExtremalMap_aux`.** The set of `|f'(0)|` is bounded by `4|a|`, and contains a positive number (`f(z)=εz`, `ε<min|a|`). Take a maximizing sequence and the two previous results; the limit has `|g'(0)|=sup>0`.

**`isExtremalMap_iff_aux`.** `E'={0}∪E^{-1}` has at least two points. `F=1/f`, `O=omitted F⊇E'`, `logCapacity O=1/|f'(0)|` (M07, M08).
(⇒) Let `K⊇E'` be a continuum; it is nontrivial; `G` with `omitted G=filledHull K⊇E'`, residue `c`. `1/G` is admissible, with derivative `1/c`: `1/c ≤ |f'(0)|`, so `logCapacity O ≤ c=logCapacity K`.
(⇐) If `g` is admissible, `omitted(1/g)⊇E'` is a continuum, with capacity `1/|g'(0)|≥logCapacity O=1/|f'(0)|`.
**`exists_isExtremalContinuum`.** `E={a}`: `K={a}`, capacity `0`. Otherwise translate (`logCapacity_image_add`) to have `0∈E`, and `E=insert 0 (E_1^{-1})` with `E_1=(E∖{0})^{-1}`; use the two previous theorems.
**`exists_isExteriorMap`**: `K⊇E` is nontrivial; M07 and `logCapacity_filledHull`. **`isExtremalContinuum`**: for `K⊇E`, the exterior map `G` of `filledHull K` has `‖c‖≤‖d‖=logCapacity K`.

## Implementation notes
* The proofs follow the document.
* The paper (p. 153) calls Problem 2 an equivalent formulation of Problem 1 and uses the same letters for the points of both. Problem 2 for `E` is Problem 1 for `{0}∪E^{-1}`, so `n` points of Problem 2 give `n+1` points of Problem 1.
