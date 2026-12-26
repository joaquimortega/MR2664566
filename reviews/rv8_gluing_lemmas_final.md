# Referee rv8: Lemmas 3.1 and 3.2, final statements and texts
Read at the tag `gluing-proved` (f21c260): `PolyaTchebotarevChallenge.lean` (definitions of `Gluing/Defs`, the four statements), `Gluing/{Defs,Counterexample}.lean`, `Main.lean`, `NOTEBOOK.md`, `README.md`, `formalization.yaml`, `blueprint/{README,M02_Hilbert,M29_Gluing,QUALITY_PASS}.md`, `comparator/`, the corrected paper (Sections 1-3), pp. 155-159 of the paper (text, and pp. 157-158 also as images), rv7.
The proofs were not reviewed and no Lean was run. Numerical tests: scripts not kept.

## Verdict
| part | result |
|---|---|
| `not_exists_gluing_of_isQuasisymmetricOn`, `not_exists_welding_of_isQuasisymmetricOn` | correct; they negate the printed lemmas |
| `existsUnique_arcWelding`, `existsUnique_discWelding` | true, not vacuous, complete, right normalizations |
| definitions of `Gluing/Defs.lean` | right; no superfluous field |
| texts | one false claim about the paper (F1); checks that are not true yet (F2); the rest minor |
| corrected paper, Section 3 | no wrong claim |

**No change of a statement or of a definition is needed.** F1 and F2 must be repaired before publication. F3-F12 are corrections of texts and docstrings.

## Findings
**F1 (major, NOTEBOOK item 5, false claim about the paper).** "*Misprints*: in Lemma 3.1 `T={I∪J}` should be `I∪J≠T`." The printed page 157 has `𝕋 ≠ {I ∪ J}`, which is right. `pdftotext` loses the slash of `≠` (also in "`a_1, a_2 = 0`", p. 159). The claim is new in this addition; it is not in `v1.0`. *Repair:* delete "in Lemma 3.1 `T={I∪J}` should be `I∪J≠T`;". The other three misprints of the sentence are really in the print (checked on the images).

**F2 (major, not true at the tag).** README "Checks" ("comparator accepts the 34 main theorems in one run (`last_run.log`)") and `formalization.yaml` (`status.scope`, "34 main theorems checked by lake comparator"): `comparator/last_run.log` is of 23 December and has 30 theorems; the four new ones are not in it. `blueprint/QUALITY_PASS.md` also describes only the old tree (30 theorems, 149 constants, 1581 constants with their axioms, modules M01-M28), and README refers to it and says "all the constants of the project were checked". *Repair:* after the quality pass run comparator, `AllAxioms`, `check_constants.sh`, `#lint`; replace the log and the numbers, and add the group M29 to `QUALITY_PASS.md`.

**F3 (minor, `formalization.yaml`).** "About 21300 lines in PolyaTchebotarev/ (49 files)": at the tag it is 31,373 lines in 64 files (and the quality pass is adding files). *Repair:* count again at the end.

**F4 (minor, `blueprint/M02_Hilbert.md`, last note, out of date).** "Lemma 3.1 is not correct as stated, and Lemma 3.2 asks for more normalizations than can be imposed together" suggests that Lemma 3.2 is wrong only in the normalization. *Repair:* "Both are false for general quasisymmetric identifications (M29), and Lemma 3.2 also asks for more normalizations than can be imposed together."

**F5 (minor, where the statements are).** README "Statements" ("The definitions are in `Defs.lean` and the statements in `Main.lean`"), `formalization.yaml` `alignment.note` and line 2 of `blueprint/README.md` omit `Gluing/Defs.lean` (definitions) and `Gluing/Counterexample.lean` (two of the main theorems). *Repair:* add both files in the three places, and in README one line on the representation: "Two adjacent arcs are given by the argument `α` of the common end point, their lengths `ℓ`, `m` and an increasing function `s`; `τ(e^{i(α+x)})=e^{i(α-s(x))}`."

**F6 (minor, M29 table and dependencies).** `ContinuityAux`, `HalfDisc`, `HalfCircleFold` are not in the table (nor are the files that the quality pass creates now). By the imports, `Dirichlet` depends on `Fold`, not on `LinearProblem`; `DiscWelding` on `HalfCircleFold` and `Rigidity`, not on `ArcWelding`; `MaximumPrinciple` and `Rigidity` use `Welding/Energy` (M04), and `Rigidity` uses `Welding/Crossing` (M03). *Repair:* correct the table at the end, and in `blueprint/README.md` write "M01, M03, M04, M14". There, "no other module uses it" should be "only `Main` (M28) uses it".

**F7 (minor, docstrings of the two negative theorems; F14(b) of rv7, not done).** (a) The printed lemmas do not say that `f` is continuous up to the circle, so a reader may think that the Lean statement negates less. Add: "Continuity up to the circle is no restriction: in the paper `γ` is a simple arc, so the boundary of the image is locally connected and `f` extends continuously (Carathéodory)." (b) Say which identification it is: "`s x = x²/π`, with `ℓ = 1` (Lemma 3.1) and `ℓ = π` (Lemma 3.2)."

**F8 (minor, NOTEBOOK item 5).** "it is quasisymmetric, and even the restriction of a quasisymmetric homeomorphism of the circle, `x↦x|x|/π`" follows "(proved in Lean: …)", but only the first half is in Lean; and the sign is missing, as the map reverses the orientation. The claim is true: `cis(α+x)↦cis(α-x|x|/π)`, `|x|≤π`, is a homeomorphism of the circle, the derivatives at `x=±π` agree, and the constant of the Beurling-Ahlfors condition is `2+√5≈4.24` (numerically). *Repair:* "it is quasisymmetric (in Lean), and it is even the restriction of the quasisymmetric homeomorphism `cis(α+x)↦cis(α-x|x|/π)`, `|x|≤π`, of the circle (by hand)."

**F9 (minor, NOTEBOOK item 5, removability).** "The uniqueness proof of the paper extends a homeomorphism of the sphere, conformal off `γ`" is right for Lemma 3.2; in Lemma 3.1 it is a homeomorphism of the disc. The general claim (not every arc is removable) is true: arcs of positive area are not. But as written the text suggests that the uniqueness is in doubt. *Repair:* "…extends a homeomorphism of the disc or of the sphere, conformal off `γ`, across `γ`: for this `γ` must be removable, which is not true for every arc. It is true for the arc constructed in the paper, the image of a segment by a quasiconformal map; this should be said."

**F10 (minor, README, "Errors found").** "in the induction of its proof the extension used in Lemma 3.1 is not quasisymmetric" is too strong: in the first step the identification is an isometry and the extension is piecewise linear. *Repair:* "in the induction of its proof the extension used in Lemma 3.1 is in general not quasisymmetric (from the second step on)".

**F11 (minor, docstrings of `Gluing/Defs.lean` and `Main.lean`; no change of code).**
(a) `IsQuasisymmetricOn`: the docstring says that `η` is a homeomorphism of `[0,∞)`; the code asks for continuous, strictly increasing, `η 0 = 0`, not for unbounded. It is equivalent (replace `η(t)` by `η(t)+t`), and `η(t)=t(t+2)` is unbounded. Say it.
(b) `IsArcIdentification`: the docstring does not mention `add_le`. Add "with `ℓ + m ≤ 2π`: the arcs do not overlap".
(c) `existsUnique_arcWelding`: the paper does not say which common point goes to infinity. Add: "The other choice gives another map; it is this theorem for the arcs seen from `cis (α + ℓ)`, with `m`, `ℓ` and `y ↦ ℓ - s⁻¹(m - y)`."
(d) `IsDiscWelding.norm_eq`: say that it stands for "`f` maps the disc onto `𝔻∖γ` with `γ=f(I)`" (§1), and that without it the uniqueness is false.
(e) `existsUnique_discWelding`: say that this class is smaller than the one of the induction of the paper (the outer ends), as in NOTEBOOK.

**F12 (minor, incomplete descriptions).** NOTEBOOK "Changes in the proofs" describes the proof for an involution of the whole circle, that is Lemma 3.2; for Lemma 3.1 add "(for Lemma 3.1 after a conformal map of a half disc onto the disc and a reflection)". README "Proofs" names the two lemmas but says nothing of their proof: add "the corrected lemmas use a linear problem in `H^{1/2}`, a maximum principle and a length-area argument". `fidelity.divergences` of the yaml does not mention the two lemmas: add "Lemmas 3.1 and 3.2 are proved for bi-Lipschitz identifications; in Lemma 3.2 `f'(0)>0` is replaced by the choice of the point that is sent to infinity."

**F13 (remark, outside this folder).** `serious_mistakes/serious_mistakes.tex`, l. 140, and the README of `v1.0` say "the case that fails appears in the induction that proves Theorem 2.3". That is not correct: the lemma fails for `x²` at the *common* point, and this never occurs in the induction (§2); what appears is `x²` at the *outer* ends, where the lemma is true and only the extension used in its proof fails. The new README is right. *Repair for the owner's file:* "…is not correct for general quasisymmetric identifications (the counterexample is proved in Lean), and in the induction that proves Theorem 2.3 the extension used in its proof is in general not quasisymmetric."

## 1. The statements
*Negations.* The witness is `s(x)=x²/π`, `ℓ=1`, `m=1/π` and `ℓ=m=π`. The statements hold for every `α` and ask less of `f` than the paper (nothing on `γ`, `f'(0)`, the image, or, in the first one, `f(0)`), so they negate also every variant with other normalizations. Readings of "quasisymmetric" that are covered: the condition with `η`, the Beurling-Ahlfors condition, the restriction of a quasisymmetric homeomorphism of the circle (by hand, F8); arguments and chords are comparable, as the arcs have length at most `π`. The only reading not covered is that the involution `τ∪τ⁻¹` is quasisymmetric; for it the lemmas are true (up to the normalizations), and NOTEBOOK says so.
*Junk values, numerals, binders.* None found: `f` is evaluated only in the closed disc, `s` on `[0,ℓ]`; `1` is in `ℂ` in `map_start` and `map_end`, in `ℝ` in `norm_eq`; `m>0` follows from `StrictMonoOn`, `map_zero`, `map_length`; `L` is one constant for both inequalities and is `≥1` if `A` has two points. The definitions of the challenge file are those of the sources.
*Fields.* Each one is needed for the uniqueness or ties the data. `IsDiscWelding`: without `norm_eq` one may glue longer arcs; without `injOn`, `f²` is another solution; without `map_end` a rotation. `IsArcWelding`: `map_start` fixes the scale, `map_end` the pole, `eq_coe` ties `fb` to `f`. (`norm_eq` at the two ends follows from `map_end` and `glue`: natural, harmless.)
*Truth.* Let `h=g∘f⁻¹` for another solution `g`. It extends continuously across `γ` by `glue`, and holomorphically, since `γ` is a quasiconformal arc (the involution is bi-Lipschitz). Disc: `|h|=1` on the circle, so `h` is a finite Blaschke product, of degree 1 by `injOn`; `h(0)=0`, `h(1)=1` give `h=id`. Sphere: `h` is a Möbius map that fixes `0`, `1`, `∞`. So `f(𝔻)⊂𝔻` is a consequence and need not be asked.
*Completeness.* Simple arc: `injOn_arc` and continuity. End points: `x=ℓ` gives `1` (disc); `x=0`, `x=ℓ` give `1`, `∞` (sphere). `γ∖{1}⊂𝔻`: `‖f‖<1` on `Ico 0 ℓ`. Image: exactly the complement of `γ`. Uniqueness of `γ`: it is determined by `f`. Conversely a map as in the paper with `γ=f(I)` satisfies `IsDiscWelding`: `f(I∪J)=γ` covers each point of `γ` as often as possible (twice, the tip once), so the rest of the circle goes to the circle; and the tip is `f(p)`, because `cis(α+ℓ)≠cis(α-m)` have the same image.
*Examples.* `s=id`, `ℓ=m=π`, `α=0`: `f=4z/(1+z)²`. `s=id`, `ℓ=m=π/2`: `f+1/f=2(z+1/z)+2`, `γ=[3-2√2,1]`.
*Numerically* (least squares for `F=1/z+h`; the fold of the half disc for Lemma 3.1):

| data | glue error | other checks |
|---|---|---|
| arcs, `s=id` | 2e-15 | `f(1/2)=0.8889=4z/(1+z)²` |
| arcs, `s` piecewise linear, two cases, `α≠0` | 2e-4, 3e-4 | `γ` without self-intersections; `f` injective (argument principle); smallest singular value of the homogeneous problem about 0.08, so uniqueness |
| disc, `s=id` | 1e-14 | `f(p)=0.17157=3-2√2`, `‖f‖=1` on the rest of the circle |
| disc, `ℓ=1.9`, `m=1.2`, `s` piecewise linear, `α=0.4` | 2e-4 | `‖f‖=1` on the rest up to 1e-15 and monotone argument there, `‖f‖<1` in the disc and on the open arc, both ends at `1`, `γ` simple |

## 2. The texts: claims that were checked and are true
* **`log log 1/|ζ|`.** With `ζ` scaled by `c`, it jumps by exactly `log 2` across `x~cx²`, and its Dirichlet integral near the point is finite. Every curve around the glued end has length at least `log 2` in the metric `|∇u|`, so the end is an annulus of finite modulus: a disc and not a point.
* **The class of the proof of the paper.** `T` is quasisymmetric on `I∪J` if and only if `σ=τ∪τ⁻¹` is: at `p`, `s(t)≤M s⁻¹(t)` and `s⁻¹(t)≤M s(t)` give `t/M≤s(t)≤Mt`; on `J`, `T` is `σ` up to a linear map. A quasisymmetric map of an arc extends to the circle, but not linearly in general.
* **The induction.** *Common point:* all the other arcs at the vertex are already glued. If the vertex has `k` corners, both sides behave as `t^{1/k}` with the same conformal coordinate, so `s` is analytic at `0` with `s'(0)=1`. The counterexample never occurs. *Outer ends:* star with three arms, first step explicit, `f+1/f=(4/3)(z+1/z)+2/3`: the end `π/3` goes as `1.52 t^{1/2}`, the end `π` as `1.155 t`. So in the second step `s(ℓ₂-u)≈m₂-cu²`, and the linear extension is not quasisymmetric at the end of `J₂`. *Last step:* both common points are as the first case, so `s` is bi-Lipschitz and `existsUnique_arcWelding` applies.
* **Normalization.** `f(0)=0`, end at `1` and `f'(0)>0` cannot be required together; and `f(I)⊂γ` alone does not give uniqueness (two extensions of `τ` give two different maps).
* **M29, part A and B8.** The formulas were derived again: `|∇φ_δ|²` integral `≤4π/log(1+1/δ)`, the telescoping identity, `L(1)=cis(α-m)`, `L(-1)=cis(α+ℓ)`, the identity of `HalfDisc` with `-8T·Im ζ·(1-|ζ|²)`, the algebra of `(F-F(z₀))G=αF+β`, the bi-Lipschitz bound of `t̃`. Correct.
* `comparator/README.md`, the list of 34 theorems in `config.json`, the table of README, "Not formalized" (README, yaml, blueprint) agree with the code.

## 3. The corrected paper
Section 3 does not use the lemmas and has no quasisymmetric map; `[BA56]` is not cited. The step "gluing a pair of adjacent intervals gives again a closed disk" is topological and holds for every homeomorphism, so the counterexample does not touch it. The conformal structure at the vertices is given by the explicit coordinate `e^{-2πij/m}w_j^{2/m}`; the matching `w_j=-it`, `w_{j+1}=it` was checked. Uniqueness is only across analytic arcs and finitely many points: correct. The sentence of Section 1 ("our approach will not yield an explicit formula") was already adapted. **No change needed.**
