# M21 Continuous dependence (`Extremal/Continuity.lean`; Remark 4.1)
**`eventually_logCapacity_cthickening_lt`.** Choose `p` with `(max_K|p|)^{1/n}<x`, then `M'` with `max_K|p|<M'`, `M'^{1/n}<x`. `{|p|<M'}` is an open neighbourhood of the compact `K`, so it contains `cthickening δ K` for small `δ` (`IsCompact.exists_cthickening_subset_open`).
**`tendsto_isExtremalMap_aux`.** `D_k=|f_k'(0)|`, `D=|f'(0)|>0`.
*Lower bound.* `O=omitted(1/f)`, a continuum with `0,1/a_j∈O`, capacity `1/D`. Let `x>1/D` and `δ` with `logCapacity(cthickening δ O)<x`. For large `k`, `|1/a_{k,j}-1/a_j|<δ` for all `j`, so the continuum `cthickening δ O` (compact; connected: union of closed balls with centres in `O`) contains `0,1/a_{k,j}`. The exterior map of its filled hull, inverted, is admissible for `{a_{k,j}}`, with derivative `>1/x`. So `D_k≥1/x`.
*Upper bound.* The `D_k` are bounded by `4|a_{k,0}|`. If `limsup D_k>D`, a subsequence of `f_k` converges to `g` with `|g'(0)|>D`, admissible for `{a_j}` (M09 `isAdmissibleMap_of_tendsto`), contradiction.
**In `Main`** (`tendsto_isExtremalMap`): every subsequence of `f_k` has a further subsequence that converges locally uniformly to some `g`, admissible, `|g'(0)|=D`, so extremal, and `g'(0)≥0`, so `g'(0)=f'(0)`; by uniqueness `g(z)=f(uz)`, `u=1`. So `f_k→f` (if not, there are a compact set, `ε`, and a subsequence at distance `≥ε`).

## Implementation notes
* The two inequalities are `eventually_lt_norm_deriv` and `eventually_norm_deriv_lt`.
