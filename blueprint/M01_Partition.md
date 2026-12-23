# M01 Partition (`Welding/Partition.lean`; Definition 2.2)
Notation: `α_i = cut i`, arcs `I_k=(α_k,α_{k+1})`, `k<2n`, `k'=pair k`, `s_k=α_k+α_{k'+1}`, `refl k θ = s_k-θ`. Depends on `Defs`.

* `cis`: it is `Circle.exp` in `ℂ`; `cis_eq_cis_iff` from `Complex.exp_eq_exp_iff_exists_int`.
* `pos`: if `n=0`, `cut_last` says `α_0=α_0+2π`.
* `refl_pair`: `s_{k'}=α_{k'}+α_{k+1}`; it is `s_k` by `length_eq` (`α_{k+1}-α_k=α_{k'+1}-α_{k'}`) and `pair_pair`. Then `refl_refl`, `refl_mem_arc` are linear arithmetic.
* `arc_subset`, `disjoint_arc`: `strictMono_cut`, with `cut_last`. `cut_succ_lt`: the partner has positive length and is another interval, so one interval is shorter than `2π`.
* `cis_refl_ne`: `θ∈I_k`, `refl k θ∈I_{k'}`, `k'≠k`; the arcs are disjoint and inside one turn, so `cis_injOn_Ico` applies.
* `exists_node_eq_cut`: `i<2n` is a node; for `i=2n` it is the node `0` (`cis_add_two_pi`). `node_injective`: `cis_injOn_Ico`.
* `exists_eq_node_or_mem_arc`: write `ζ=cis θ` with `θ∈[α_0,α_0+2π)` (`Complex.arg` and `toIcoMod`). Take the largest `k` with `α_k ≤ θ`; then `θ=α_k` or `θ∈I_k`.

**Odd functions.** Let `ψ` be odd, `J_k=∫_{I_k}ψ`. The substitution `θ↦s_k-θ` gives `J_{k'}=-J_k`; more generally, for `θ∈I_k`, `∫_{refl k θ}^{α_{k'+1}}ψ = -∫_{α_k}^θ ψ` and `∫_{α_{k'}}^{refl k θ}ψ=-∫_θ^{α_{k+1}}ψ`.
* `integral_eq_zero`: `∑_k J_k=0` by `Finset.sum_involution` with `pair` (no fixed points; terms cancel).
* `integral_refl`: replacing `(k,θ)` by `(k',refl k θ)` if necessary, `k<k'`. Then `∫_θ^{refl k θ}ψ=∫_θ^{α_{k+1}}ψ+∑_{k<j<k'}J_j+∫_{α_{k'}}^{refl k θ}ψ`. The first and last terms cancel. The set `{j | k<j<k'}` is mapped into itself by `pair`: this is the field `nested`. So the sum is zero by `sum_involution`.
  *This is the only place where nestedness is used in the construction of the welding.*
  For the integrals over unions of consecutive arcs use `intervalIntegral.sum_integral_adjacent_intervals`-type lemmas or induction.

**Leaves.** `leafPoints_nonempty`: take `k<k'` with `k'-k` minimal. If `k'>k+1`, `j=k+1` satisfies `k<j<k'`, so `k<j'<k'` by `nested`, and `{j,j'}` is a pair with a smaller distance. So `k'=k+1`, and `ζ=cis α_{k+1}` is a leaf.
`leafPoints_finite`: contained in the range of `cis ∘ cut`.
`exists_of_mem_leafPoints`: `ζ=cis α_{k+1}=cis α_{k'}`. For `0<t<α_{k+1}-α_k` put `θ=α_{k+1}-t∈I_k`. Then `refl k θ=α_k+α_{k'+1}-α_{k+1}+t=α_{k'}+t`, so `cis(refl k θ)=ζ cis t`. That `ζ` is a node: `exists_node_eq_cut`.

## Implementation notes

* `cis_refl_ne` comes after `arc_subset`, `disjoint_arc` and the new `eq_of_cis_eq` (points of the
  intervals determine the interval and the argument), from which it follows.
* Shared lemmas added for the later modules: `cis_arg`, `cis_toIocMod`, `eq_of_cis_eq`,
  `norm_node`.
