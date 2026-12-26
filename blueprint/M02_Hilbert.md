# M02 The linear problem (`Welding/Hilbert.lean`; replaces Lemmas 3.1, 3.2 of the paper)
Depends on M01. **Why the change.** The paper gets the boundary correspondence from the Beurling–Ahlfors extension and the measurable Riemann mapping theorem, which are not in the libraries, and its Lemma 3.1 is not correct as stated. Here
the boundary values of the exterior map are obtained directly, by an orthogonal projection.

**Spaces.** `ℓ=ℓ²(ℤ,ℂ)` (`lp (fun _:ℤ ↦ ℂ) 2`), `L=L²(AddCircle (2π))` with the normalized Haar measure, `e_n=fourier n`, `fourierBasis`. `T:ℓ→L`, `Ta=∑_{n≠0}|n|^{-1/2}a_n e_n`, continuous (it is the diagonal contraction `a_n↦|n|^{-1/2}a_n`, `a_0↦0`, followed by the isometry of
`fourierBasis`). `J:ℓ→ℓ`, `(Ja)_n=sgn(n)a_n`; it is selfadjoint, and isometric on `{a_0=0}`.
Let `τ` be the map of the circle given by `refl k` on the arcs, the identity on the cut points. It is measurable, measure preserving, an involution. `N={a∈ℓ | a_0=0, Ta∘τ=Ta a.e.}` is a closed subspace (composition with `τ` is an isometry of `L`).

**Key lemma.** If `a_0=0` and `a⊥JN` then `a∈N`.
1. Let `w=Ta`, `v=w-w∘τ∈L`. `v∘τ=-v`. Choose a representative that is odd everywhere on the arcs (for example replace `v` by `(v-v∘τ)/2`, with `v` measurable on `ℝ`, periodic).
2. `φ(θ)=∫_{α_0}^θ v`. By M01 `∫_0^{2π}v=0`, so `φ` is continuous and `2π`-periodic, and `φ(refl k θ)=φ(θ)` on the arcs.
3. Fourier coefficients: `v̂_n=i n φ̂_n` (integration by parts for an absolutely continuous function; or Fubini: `∫_0^{2π}(∫_0^θ v)e^{-inθ}dθ`). There may be a lemma for `fourierCoeffOn` of a function with derivative (`fourierCoeffOn_of_hasDerivAt`), but it needs a derivative everywhere;
   Fubini avoids this. Alternatively prove the identity for `v` a trigonometric polynomial and pass to the limit in `L²`: `v↦φ` is continuous from `L²` to `C`.
4. `b_n=√|n| φ̂_n`: `∑|b_n|²=∑_{n≠0}|v̂_n|²/|n| <∞`, so `b∈ℓ`, `b_0=0`, `Tb=φ-φ̂_0` is even: `b∈N`.
5. `0=⟨Jb,a⟩=∑ sgn(n)√|n| φ̂_n \bar a_n=∑ n φ̂_n \bar{ŵ_n}` (since `a_n=√|n| ŵ_n`) `=-i∑ v̂_n \bar{ŵ_n}`, so `⟨v,w⟩_L=0`. As `τ` preserves the measure and `v∘τ=-v`, `⟨v,w∘τ⟩=⟨v∘τ,w⟩=-⟨v,w⟩=0`. So `‖v‖²=⟨v,w-w∘τ⟩=0` and `a∈N`.

**Conclusion.** `JN` is closed (isometric image of a closed subspace). Let `ε` be the unit vector of index `-1`. Its orthogonal decomposition is `ε=Jv+u`, `v∈N`, `u⊥JN`. `u_0=0` since `ε_0=0=(Jv)_0`. By the key lemma `u∈N`. Put `x=u-v∈N`. For `n<0`: `x_n=u_n-v_n=u_n+(Jv)_n=ε_n`.
So `w=Tx` is even, with coefficients `0` for `n≤-2`, `1` for `n=-1`, `0` for `n=0`, and `a_m=m^{-1/2}x_m` for `m≥1`, `a_0=0`; `∑ m|a_m|²=∑_{m≥1}|x_m|²<∞`.

**Translation to `HasBoundaryCoeff`**: `w:ℝ→ℂ` is the composition of a measurable representative with the quotient map (periodic); the coefficients are the integrals of `fourierCoeff` written on `[0,2π]` (`fourierCoeff_eq_intervalIntegral`). Do steps 1–5 on `AddCircle` or on `ℝ`, whichever is easier, but isolate the translation in private lemmas.
The hypothesis "even a.e. in each arc" of the statement is on `ℝ`: `w (refl k θ)=w θ` for a.e. `θ∈I_k`.

## Implementation notes

* The involution is first defined on the line (`tauLine`), where it preserves Lebesgue measure, and
  then transported to the circle `ℝ / 2πℤ`.
* The relation `v̂_k = i k Φ̂_k` between a function and its primitive is proved by Fubini's theorem
  (`integral_primitive_mul`): Mathlib's integration by parts needs a derivative off a countable
  set, or, for absolutely continuous functions, real values.
* The key lemma is in three parts: `exists_even_primitive`, `exists_mem_evenSpace` (the sequence of
  the primitive is in `N`) and `inner_signOp_eq` (`⟨J b, a⟩ = i ⟨v, T a⟩`).
* The quasiconformal weldings of the paper (Lemmas 3.1 and 3.2) are not used. Both are false for
  general quasisymmetric identifications (M29), and Lemma 3.2 also asks for more normalizations than
  can be imposed together.
