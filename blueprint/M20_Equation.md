# M20 Equations (4.1) and (4.3) (`Extremal/Equation.lean`)
`E'={0}∪E^{-1}`, `|E'|=n+1`, `n=|E|`, `deg P=n-1`. `F=1/f`, `zF'=-zf'/f²`. `P=X^jP_1`, `j=mult_0P`, `P_1=∏_{b'}(X-b')`, `b'≠0`; `B={1/b'}`, `|B|=n-1-j`.
`A(F)=F∏_a(1/f-1/a)=f^{-n-1}∏_a(a-f)/a=f^{-n-1}∏(f-a)/∏(-a)`. `P(F)=f^{-j}∏_b(1/f-1/b)=f^{-(n-1)}∏(f-b)/∏(-b)`. So `f^{-n-1}∏(f-a)/∏(-a)=f^{-(n-1)}∏(f-b)/∏(-b)·(zf')²f^{-4}`; multiply by `f^{n+1}∏(-b)`:
`(zf'/f)²∏(f-b)=C∏(f-a)`, `C=∏(-b)/∏(-a)`. Products over a `Multiset`: induction, `Multiset.prod_map_mul`, `Multiset.prod_map_div`. `card (insert 0 (E.image inv))=n+1`.
Equation (4.3): `z(t)=f(te^{iγ})`, `z'(t)=e^{iγ}f'(te^{iγ})`; multiply (4.1) by `f²`. At `t∈(0,1)`, `f≠0`.
**Count** (in `Main`, `IsExtremalMap.differentialEquation`). `fb` is the boundary function of the structure theorem, `F` the function of `IsWelding.exists_isExteriorWelding` (`=1/f` in `D*`, continuous on the closed disc without `0`; `IsGoluzinMap`, `omitted`, `deriv` transfer by `congr`). `fb ζ=∞ ⇔ F ζ=0`, `0∈E'`; by M13 the number of such points is `localOrder 0=j+1`, and `|B|=n-1-j`. Sum: `n`.
**`eqOn_of_differentialEquation`.** Let `S` be the analytic square root near `0` of `w↦∏(-b)∏(w-a)/(∏(-a)∏(w-b))`, `S(0)=1`. Near `0`, `zf'/f=S(f)`: the squares are equal and both sides are `1` at `0`. Let `Φ(w)=w exp(ψ(w))`, `ψ'(w)=(1/S(w)-1)/w`, `ψ(0)=0`: `wΦ'/Φ=1/S`. So `z(Φ∘f)'=Φ∘f`, `Φ(f(z))=κz`, `κ=f'(0)`. The same for `g`; `Φ` is injective near `0`, so `f=g` near `0`, and in the disc by the identity theorem.

## Implementation notes
* The function `zΦ'(f z)/Φ(f z)` is handled through `k z=Φ(f z)/z=dslope f 0 z·exp(ψ(f z))`, which is analytic at `0` and has derivative zero.
* Steps: `eventually_deriv_div_dslope_eq` (`zf'/f=S(f)`), `eventually_linearised`, `exists_sqrt_and_primitive`.
* The module imports `Extremal/LocalModel` (for `exists_analytic_sqrt`), not `Extremal/Laurentiev`.
