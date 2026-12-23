# M15 The partition (`Extremal/Extraction.lean`)
Depends on M01, M13, M14. `Z={ζ | |ζ|=1, F ζ∈E or P(F ζ)=0}`: finite (`finite_preimage`), not empty (`E⊆O=F(circle)`), `N=|Z|≥1`.
1. *Order.* Let `ζ_0∈Z`, `ζ_0=cis α_0`; the arguments in `[α_0,α_0+2π)` of the points of `Z`, in increasing order (`Finset.orderEmbOfFin`), are `α_0<…<α_{N-1}`; `α_N=α_0+2π`; open arcs `I_k`, `k<N`.
2. *Partner.* For `θ` with `cis θ∉Z` let `τ(cis θ)` be the point `cis φ` of `exists_partner`: the only other point with the same value. `τ(cis θ)∉Z`, `τ²=id`.
3. *`τ` is a reflection on each arc.* `cis θ·τ(cis θ)` is locally constant (`F(cis(θ+t))=F(cis(φ-t))`, and `cis(φ-t)≠cis(θ+t)` for small `t`, so `τ(cis(θ+t))=cis(φ-t)`), so constant on the connected `I_k`: `τ(cis θ)=σ_k/cis θ`, `|σ_k|=1`.
4. *Pairing.* `τ(cis I_k)` is connected and disjoint from `Z`, so it is contained in one `cis I_{k'}`; by `τ²=id` it is equal to it, and `k''=k`. `k'≠k`: a map `θ↦s-θ` (mod `2π`, `s` a lift) of `I_k` onto itself fixes the midpoint, but `τ(ζ)≠ζ`. Precisely: `θ↦cis^{-1}(σ_k/cis θ)∈I_{k'}` is continuous on `I_k`, so it is `s-θ` with a constant `s∈ℝ`; it maps `I_k` onto `I_{k'}`:
   `s=α_k+α_{k'+1}` and the lengths are equal.
5. *`N` is even*: `k↦k'` is an involution without fixed points (`Finset.sum_involution` for the constant `1` in `ZMod 2`: second example of `scratch/rv3_e.lean` in the main folder, compiled). `N=2n`; transport the data to `Fin (2n)` (do this at the beginning: get `n` with `2n=N` last by a general private lemma that builds a `NestedPartition` from `N` and `Even N`).
6. *Nested.* Let `j<k<j'`. `k'≠j,j'`. Suppose `k'>j'`. Choose `θ_1∈I_j` with `φ_1=refl θ_1∈I_{j'}`, `φ_1-θ_1≠π` (all but one point), `θ_2∈I_k`, `φ_2=refl θ_2∈I_{k'}`. Then `θ_1<θ_2<φ_1<φ_2<θ_1+2π`; the chord does not contain `0`. By M14 `F(cis θ_1)=F(cis θ_2)`, but the only points with the value `F(cis θ_1)` are `cis θ_1,cis φ_1`. If `k'<j`: apply M14 to
   `φ_2<θ_1<θ_2<φ_1` (first pair `(φ_2,θ_2)`, second pair `(θ_1,φ_1)`), choosing `θ_2` with `θ_2-φ_2≠π`.
7. *Welding*: `IsExteriorWelding`: glue by 4. The nodes are the points of `Z`. *Leaves*: by `exists_of_mem_leafPoints`, `F(ζcis t)=F(ζcis(-t))` for small `t`; M13 `localOrder_eq_one_of_even` and `localOrder_eq_one_iff`.

## Implementation notes
* The partner is used through `exists_reflection`: on each arc it is `θ↦s-θ` modulo `2π`. The image arc and the real constant `s` are found from the midpoint of the arc (`exists_reflected_arc`).
* Step 1 is split into `exists_strictMono_period` (a finite set of reals in one period) and `exists_cuts`.
* The nestedness is `nested_pairing`; no general lemma building a `NestedPartition` from `N` and `Even N` was needed (`even_of_involutive_of_ne`).
