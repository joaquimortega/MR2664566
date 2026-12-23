# M20 Equations (4.1) and (4.3) (`Extremal/Equation.lean`)
`E'={0}∪E^{-1}`, `|E'|=n+1`, `n=|E|`, `deg P=n-1`. `F=1/f`, `zF'=-zf'/f²`. `P=X^jP_1`, `j=mult_0P`, `P_1=∏_{b'}(X-b')`, `b'≠0`; `B={1/b'}`, `|B|=n-1-j`.
`A(F)=F∏_a(1/f-1/a)=f^{-n-1}∏_a(a-f)/a=f^{-n-1}∏(f-a)/∏(-a)`. `P(F)=f^{-j}∏_b(1/f-1/b)=f^{-(n-1)}∏(f-b)/∏(-b)`. So `f^{-n-1}∏(f-a)/∏(-a)=f^{-(n-1)}∏(f-b)/∏(-b)·(zf')²f^{-4}`; multiply by `f^{n+1}∏(-b)`:
`(zf'/f)²∏(f-b)=C∏(f-a)`, `C=∏(-b)/∏(-a)`. Products over a `Multiset`: induction, `Multiset.prod_map_mul`, `Multiset.prod_map_div`. `card (insert 0 (E.image inv))=n+1`.
In `Main`: `b`'s at infinity (`j≥1`) are the correction of the count in the paper. If infinity is a free end, i.e. `F(ζ)=0` at a leaf of some welding of `f`, then `F` is even near `ζ` and M13 gives `localOrder 0=1`, so `j=0`.
Equation (4.3): `z(t)=f(te^{iγ})`, `z'(t)=e^{iγ}f'(te^{iγ})`; multiply (4.1) by `f²`. At `t∈(0,1)`, `f≠0`.
