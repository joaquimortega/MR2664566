# M25 Lemma 5.3 (`Applications/BrownianStopping.lean`, `Applications/ExitTime.lean`)
Source to vendor, with attribution: `../MR2297888/UnavoidableBalls/BrownianIncrements.lean`, `Brownian.lean` (finished project, Apache-2.0, same author): grids, `exists_stopping` for bounded harmonic functions. Copy only what is needed to `Applications/BrownianStopping.lean`, namespace `PolyaTchebotarev`, for `ℂ` (or transfer through `ℂ ≃ EuclideanSpace ℝ (Fin 2)`).
**Stopping.** `K=Dᶜ` closed. `exists_stopping` gives for each `t` a random time `S_t≤t`, the first exit from `D`, or `t`, with `E f(z+B_{S_t})=f(z)` for bounded continuous `f`, harmonic on `D`. We need two more facts.
(a) *`E|B_{S_t}|²=2E S_t`.* Repeat the proof with `f=χ·|w|²`, `χ` a cut-off equal to `1` on the `1`-neighbourhood of `closure D`. The only place where harmonicity is used is the increment estimate `|E f(y+B_δ)-f(y)|≤Cδ²η^{-4}` for `y` at distance `≥η` from `K`; here it is `|E f(y+B_δ)-f(y)-2δ|≤C'δ²η^{-4}`: `E|y+B_δ|²=|y|²+2δ`, and `f` differs from `|w|²` only at distance `≥η` from `y`; Gaussian tails.
Summation over the grid gives `E f(z+B_T)-f(z)-2E T→0` for the grid times `T`, and the passage to the limit is the same (`T≤t` bounded). *Recommended*: generalize the vendored proof to a function with `E`-increment `f(y)+λδ+O(δ²)`; the harmonic case is `λ=0`.
`S_t∈D∪frontier D` a.s., so `f(z+B_{S_t})=|z+B_{S_t}|²`; subtract the linear harmonic part to get `E|B_{S_t}|²=2E S_t`.
(b) *`t→∞`.* `S_t` is increasing in `t`, with limit `exitTime B z D` a.s.; `2E S_t≤diam(D)²`, so the exit time has finite mean and is finite a.s., `S_t=exitTime` for `t` large (depending on `ω`). Dominated convergence.
**`exists_stopping`** (file `BrownianStopping`) is the result of (a) for a fixed `t`: `S=min(exit time, t)` a.s. The vendored lemma chooses `S` after `f`; this is harmless because `S` is a.s. equal to `min(exit, t)` for every `f`.
**`aemeasurable_exitTime`**: the vendored lemma with `f=0`, `K=Dᶜ` (no boundedness is needed) gives `S_n` a.e. measurable with `S_n=min(exit, n)` a.s.; the exit time is `⨆_nS_n` a.s. (If `z∉D` it is `0` a.s.)
*Possible shorter way for the second moment*: Tau Ceti has the martingale `W²-t` (`IsFilteredPreBrownianReal.martingale_sq_sub`) and optional stopping (`Martingale.integral_stoppedProcess_eq_zero_of_ae_continuous`; `BrownianMotion/IntervalExit.lean` is a model). It needs that each coordinate is a Brownian motion for the joint filtration. The implementer decides.
**`exists_exitPoint`.** `X=z+B` at the exit time (a.e. limit of `z+B_{S_k}`, so a.e. measurable), in `frontier D` by continuity of paths. For `f` harmonic on `U⊇closure D`: multiply by a cut-off equal to `1` near `closure D` (compact) to have a bounded continuous function on the plane, harmonic near `closure D`; `exists_stopping` needs harmonicity on `D` only.
**`lintegral_exitTime_iUnion`.** For a continuous path with `z+B_0=z`: `T=sup_kexitTime(D_k)≤exitTime(⋃D_k)`. If `T<∞`, suppose `z+B_T∈D_m`. By monotonicity `z+B_{τ_k}∉D_k`, where the infimum is attained as `D_k` is open; `τ_k↑T`, so `z+B_{τ_k}∈D_m⊆D_k` for large `k≥m`, contradiction. So `z+B_T∉⋃D_k`. Monotone convergence; `aemeasurable_exitTime`.
**`lintegral_exitTime_ball`.** `D=F(ball 0 r)`, `U=F(ball 0 1)`, `closure D=F(closedBall 0 r)`, `frontier D=F({|z|=r})`. `Y=F^{-1}(X)`, `|Y|=r` a.s. For `k≥1` the real and imaginary parts of `(F^{-1})^k` are harmonic on `U`: `E Y^k=0`. With `a_n` the coefficients of `F`, `|F(Y)-a_0|²=∑_{n,l≥1}a_n\bar a_lY^n\bar Y^l`, absolutely and uniformly convergent; `\bar Y=r²/Y`: for `n>l`,
`Y^n\bar Y^l=r^{2l}Y^{n-l}` has mean `0`, and for `n<l` by conjugation. So `E|X-a_0|²=∑_{n≥1}|a_n|²r^{2n}`, and the exit time has mean `½` of it.
**`lintegral_exitTime_ball_eq_aux`.** `D=ball 0 R`, `|X|=R` a.s.; `E|X-z|²=R²-2Re(\bar zE X)+|z|²=R²-|z|²`, as `E X=z` (`f=Re,Im`).
**In `Main`** (`lintegral_exitTime`): `D=⋃_kF(ball 0 (1-1/(k+2)))`; the sup of the series is the series with `r=1` (monotone convergence).

## Implementation notes

* The grid argument is in `BrownianIncrements`, `BrownianGrid` and `BrownianStopping`, for functions with increments `f y + 2 λ δ + O(δ²)`; the main statement of the grid is `exists_stopping_drift`.
* For the second moment no cut-off near `closure D` and no Gaussian tail estimate is needed: `f = min (‖w‖²) R²` with `D ⊆ B(0, R)`, since the local identity is only used on discs inside `D`.
* The Tau Ceti martingale route was not used.
* `mem_closure_of_le_exitTime` and `lintegral_enorm_sq_eq_ofReal_integral` are in `BrownianStopping`.
* In `lintegral_exitTime_ball` the orthogonality is used for the partial sums (`integral_norm_sum_mul_pow_sq`), followed by dominated convergence, instead of a double series; `exists_preimage_exitPoint` gives `Y`.
