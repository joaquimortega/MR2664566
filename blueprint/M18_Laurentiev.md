# M18 Laurentiev's theorem (`Extremal/Laurentiev.lean`; Theorem 1.1)
**`exists_isExteriorWelding`** (structure). `E` as a `Finset` of at least two points. M11: `K=omitted F`, `P`. M12: `G`, `IsGoluzinMap E P G c`. M15: partition, `IsExteriorWelding P G c`, nodes `⇔` value in `E` or root of `P`, leaves in `E`. For `a∈E`: `a∈O=G(circle)`, `a=G(ζ)`, `ζ` a node. For a node with value `v∉E`: `v` is a root of `P`, `localOrder v≥3`; all the points of the circle with value `v`
are nodes, and `node` is injective, so the number of indices `i` with `G(node i)=v` is `localOrder v` (`ncard_preimage`).
**`isExtremalContinuum`.** Let `K'⊇E` be a continuum; show `‖c‖=logCapacity(omitted F) ≤ logCapacity K'`. If `K'` is nontrivial let `G` be the exterior map of `filledHull K'⊇E⊇F(leafPoints)`: M17. If `K'={a}`, then `F(leafPoints)⊆{a}`; for every `ε>0` the segment `[a,a+ε]` is a nontrivial continuum of capacity `≤ε` (`p=X-a`), and M17 gives `‖c‖≤ε`, a contradiction. (So this case does not occur.)
**`unique`.** `E={a}`: capacity `0`, so `K` and `L` are trivial (`logCapacity_pos`), `={a}`. Otherwise `F,G` exterior maps with `omitted=filledHull`; the structure theorem gives `K=omitted F`, `L=omitted G`, `F` an exterior welding (after changing values on the circle) with leaves in `E⊆L=omitted G`; equal residues in modulus. M17 (equality): `G(z)=F(λz)`, `omitted G=omitted F`.

**`exists_isExteriorWelding` (from `f`).** `fb ζ≠0` on the circle: if `fb ζ=0=f(0)`, the values of `f` near `ζ` are taken near `0` too. Define `F(z)=(f z)^{-1}` in `D*`, and on the circle `0` if `fb ζ=∞`, `w^{-1}` if `fb ζ=w`. Continuity: `w↦w^{-1}` is a homeomorphism of `OnePoint ℂ` (or argue with `Filter.Tendsto` to `∞`: `OnePoint.tendsto_nhds_infty`, `Tendsto.inv_tendsto_…cobounded`).
**`exists_isWelding`.** `f(z)=(F z-b)^{-1}`, `f(0)=0`, `fb` accordingly; as before. `f'(0)=1/c`.
**`hasAnalyticArcs`, `compl_image`.** Replace `f` by `f-f(0)` (translation of `fb`; private lemma) and pass to `F=1/f`. `F` is glued (M05). Since a node has the value `0` for `F`, no point of an arc has it (`node_ne`), so `fb` is finite on the arcs, `γ(θ)=1/F(cis θ)`; `exists_analytic`, `eq_or_eq_refl`, `node_ne`. `compl_image`: `w∉f(D)`, `w≠0` ⇔ `1/w∈omitted F=F(circle)`; `omitted F` has no interior, so the same for `(f(D))ᶜ`,
which is closed, so equal to its frontier; `frontier Aᶜ=frontier A`.

## Implementation notes
* `logCapacity_le_of_norm_eval_le` bounds the capacity by one monic polynomial; it is used for the segment here and for thickenings in M21.
* Openness of images of univalent functions on the disc is `isOpen_image_of_injOn_ball`; continuity of the inversion into the Riemann sphere is `continuous_inv_onePoint`.
