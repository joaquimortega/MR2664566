# M10 The variation of the capacity (`Extremal/Variation.lean`)
Goluzin's method of variations, by an explicit comparison of harmonic functions. Depends on M07–M09. `Ω=F(D*)=ℂ∖filledHull K`, `Ψ=F^{-1}:Ω→D*`. `Φ(z)=ρ(F z)/(zF'(z))`.

0. *Setting.* By `exists_forall_mem` (`frontier(omitted F)⊆K⊆N`) there is `t_0<1` with `F(z)∈N` for `t_0<|z|<1`; `Φ` is holomorphic there. The integral of the statement is `∮Φ(z)dz/z=:2πi B`, the same for all circles `|z|=t∈(t_0,1)`. **Claim `B=0`**, i.e. `Re(εB)≤0` for all small complex `ε`, to first order.
   *Order of the constants*: `F,ρ` → `t_0>0` → `t_0<r'<t_1<r_0<r_1<t_2<t_3<r<1` → `δ,M` → `C` (steps 3 and 4, independent of `a`) → `λ=½(log r_0+log r_1)`, `L=log r_1-log r_0` → `a=4(C+1)/L` → `ε_0`.
1. *Splitting.* `p_+(z)=(2πi)^{-1}∮_{|ζ|=r}Φ(ζ)/(ζ-z)dζ` for `|z|<r`, `p_-(z)=-(2πi)^{-1}∮_{|ζ|=r'}Φ(ζ)/(ζ-z)dζ` for `|z|>r'`. `Φ=p_++p_-` on `r'<|z|<r`: `dslope Φ z` is holomorphic in `t_0<|ζ|<1` (`Complex.differentiableOn_dslope`), so its integrals on the two circles are equal
   (`Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable`, applied to `ζ·dslope Φ z ζ`), and `∮dζ/(ζ-z)` is `2πi` on `|ζ|=r` and `0` on `|ζ|=r'`. `p_+(0)=B`. For `|z|<1/r'` define `p_-^*(z)=z·conj((2πi)^{-1}∮_{|ζ|=r'}Φ(ζ)/(1-ζ\bar z)dζ)`: holomorphic, `p_-^*(0)=0`, `p_-^*=conj(p_-)` on `|z|=1`.
   `Φ` itself is only equal to `p_++p_-` for `|z|<r`; `s_1` below is used for `|z|≤t_3<r`, and `s_2` only uses `p_-,p_-^*`, holomorphic near `r_0≤|z|≤1`. (The Tau Ceti module `SeparationOfSingularities` is not compiled in the shared store.)
2. *The moved continuum.* `V_ε(w)=w+ερ(w)`, `K_ε=V_ε(K)`, a continuum containing `E` as `ρ=0` on `E`. So `‖c‖ ≤ logCapacity K_ε`. Since `c≠0`, `K_ε` is nontrivial; let `F_ε`, residue `c_ε`, `‖c_ε‖=logCapacity K_ε`, `Ω_ε=ℂ∖filledHull K_ε`, `Ψ_ε=F_ε^{-1}`, and `g_ε=-log|Ψ_ε|>0` on `Ω_ε`, harmonic.
   Choose a compact neighbourhood `N_1⊆N` of `K`, `{dist(w,K)≤3δ}⊆N_1`, `|ρ|,|ρ'|≤M` on it. For small `ε`, `V_ε` is injective on `N_2={dist(w,K)≤δ}`: `V_ε w=V_ε w'` ⇒ `|w-w'|≤2|ε|M<δ`, the segment is in `{dist≤2δ}`, so `|w-w'|=|ε||ρ(w)-ρ(w')|≤|ε|M|w-w'|`, `w=w'`.
3. *Radii.* Choose `t_0<t_1<t_2<1` such that `F(z)∈N_2` for `t_1≤|z|<1`; and let `t_2<t_3<1`. For small `ε`: `F({0<|z|≤t_3})⊆Ω_ε`, because this set is connected, unbounded, at positive distance from `K`, and `K_ε` is within `|ε|M` of `K`. For `t_1≤|z|≤t_2`, `V_ε(F z)=F(ζ)`, `ζ=ζ_ε(z)`, `|ζ|<t_3`, with
   `|ζ_ε(z)-z(1+εΦ(z))| ≤ C|ε|²` (Taylor's formula of order 2 for the holomorphic `Ψ` on a compact neighbourhood of `F({t_1≤|z|≤t_2})` in `Ω`; `Ψ'(F z)=1/F'(z)`).
   Also `V_ε(F z)∈Ω_ε` for `t_1≤|z|<1`: this set is the image of a connected set, it does not meet `K_ε` (`V_ε(F z)=V_ε(k)`, `k∈K` ⇒ `F z=k`, impossible), and it contains `F(ζ_ε(t_1))∈Ω_ε`.
4. *The two functions.* `s_1(z)=-log|z|+Re(εp_+(z))+Re(\bar εp_-^*(z))` on `0<|z|<r`; `s_2(z)=-log|z|-Re(εp_-(z))+Re(\bar εp_-^*(z))` on `r'<|z|<1/r'`; `s_2=0` on `|z|=1`. For `t_1≤|z|≤t_2`: `|s_1(ζ_ε(z))-s_2(z)| ≤ C|ε|²`, because `-log|ζ_ε|=-log|z|-Re(εΦ)+O(ε²)`,
   `Φ=p_++p_-`, and `p_+,p_-^*` are Lipschitz on compact sets. Add a slope: `s_2'(z)=s_2(z)+a|ε|²(log|z|-λ)`, `λ` and `a` are chosen in step 5.
5. *Maximum principle.* Let `t_1<r_0<r_1<t_2`, and take `λ=½(log r_0+log r_1)` in step 4, with `a` so large that, for small `ε`: `s_2'(z) ≤ s_1(ζ_ε(z))-|ε|²` for `|z|=r_0`, and `s_2'(z') ≥ s_1(ζ_ε(z'))+|ε|²` whenever `log|z'|-λ ≥ ¼(log r_1-log r_0)`, `|z'|≤t_2`.
   Also for small `ε`: `|ζ_ε(z)|<r_1` if `|z|=r_0`; and every `z` with `|z|=r_1` is `ζ_ε(z')` for some `z'`, `|z'-z|≤C|ε|` (solve `w'+ερ(w')=F z` by the contraction `w'↦F z-ερ(w')` in the closed ball around `F z` of radius `|ε|M`, and put `z'=Ψ(w')`), so that `log|z'|-λ ≥ ¼(log r_1-log r_0)`.
   `m_1=sup_{0<|z|≤r_1}(s_1(z)-g_ε(F z))`, `m_2=sup_{r_0≤|z|<1}(s_2'(z)-g_ε(V_ε(F z)))`.
   (i) `s_1-g_ε∘F=log|ψ(z)/z|+Re(εp_++\bar εp_-^*)`, `ψ=Ψ_ε∘F` holomorphic in `|z|<t_3`, `ψ(0)=0`, `ψ'(0)=c_ε/c`, without other zeros. It extends harmonically to `0`, with the value `log|c_ε/c|+Re(εB)`; so this number is `≤m_1`, and `m_1` is attained at some `|z|=r_1`.
   (ii) `s_2'-g_ε∘V_ε∘F` is harmonic in `t_1<|z|<1`, and its upper limit as `|z|→1` is at most `a|λ||ε|²`, since `s_2→0` and `g_ε>0`. So `m_2 ≤ max(a|λ||ε|², max_{|z|=r_0}(…))`; it is finite.
   (iii) With `z=ζ_ε(z')`, `|z|=r_1`: `m_1=s_1(ζ_ε z')-g_ε(V_ε(F z')) ≤ s_2'(z')-|ε|²-g_ε(V_ε(F z')) ≤ m_2-|ε|²`.
   (iv) For `|z|=r_0`: `s_2'(z)-g_ε(V_ε(F z)) ≤ s_1(ζ_ε z)-|ε|²-g_ε(F(ζ_ε z)) ≤ m_1-|ε|²≤m_2-2|ε|²`. So the maximum in (ii) is the first term: `m_2≤a|λ||ε|²`, and `m_1≤a|λ||ε|²`.
6. *End.* By (i), `log|c_ε/c|+Re(εB) ≤ C'|ε|²`, `C'=a|λ|`; and `|c_ε|≥|c|`, so `Re(εB)≤C'|ε|²` for all small complex `ε`. Take `ε=η\bar B`, `η→0^+`: `|B|²≤0`.

Maximum principle: `TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd` (`TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison`), `TauCeti.le_of_laplacian_nonneg_le_frontier` (`….WeakMaximumPrinciple`), with `AnalyticAt.harmonicAt_log_norm`: (i) on `closedBall 0 r_1`, (ii) on `r_0≤|z|≤s`, `s→1`, including the term `a|ε|²log|z|`.
Split the file in: Laurent splitting; geometry of `V_ε` (steps 2, 3); the comparison (4, 5) as a lemma about abstract functions; the end.

## Implementation notes
* Step 1: the integrals of `dslope Φ z` on the two circles are compared by `circleIntegral_eq_of_differentiableOn_annulus`.
* Step 5: no suprema `m_1`, `m_2` and no function `g_ε` with a boundary limit superior. With `χ=Ψ_ε∘V_ε∘F`, the maximum of `s_1-g_ε∘F` on `closedBall 0 r_1` and the maximum of `s_2'-g_ε∘V_ε∘F` on the circle of radius `r_0` suffice (`variation_comparison`, `le_of_harmonicAt_annulus`).
* The set `E` need not be finite. For `E=∅` the hypothesis on the minimality cannot hold.
* Names of the steps: `exists_eventually_moved_points` (steps 3, 4), `exists_moved_functions` (steps 2, 3), `exists_inner_point` and `exists_outer_point` (the two inequalities of step 5), `re_mul_le_of_moved_points` (steps 5, 6).
