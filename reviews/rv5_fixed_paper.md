# Referee rv5: the corrected paper (`fixed/`) and NOTEBOOK.md
Read: `fixed/polya_tchebotarev_fixed.tex` (all), `corrections.py`, `make_base.py`, `make_fixed.py`, `CHANGES.md`, `NOTEBOOK.md`, the printed PDF (text of all pages; images of pp. 154, 157, 158, 160, 161, 163, 164, 166-168), the images of all pages of the two corrected PDFs.
Method: derivation by hand. Checked by computer (scripts in `scratch/rv5/`): the word by word comparison of the print with the compiled `base.tex` (`cmp.py`); the gluing of the vertex charts for m=1,...,6 and the covered regions of Section 5.2 (`chk.py`). The Lean proofs were not checked here.

## Verdict
Accept after finding 1. No blockers. One major: a correction introduced an error (the caption of Figure 1). The new proof of Theorem 2.3 is correct. `base.tex` is the printed text.

## Findings

### Major
1. **Caption of Figure 1 (correction 24).** The new caption is in the wrong order. In the figure the left circle has the pairs in the order red, blue, red, blue, so they cross, and it is struck out with a large X. The right circle has pairs that do not cross, and a check mark. The caption says "Not crossing and crossing pairs". (In the print "nested" meant "correct" in the caption, and "not correct" in the item (2).) Replace the new text by
   ```latex
   \caption{Crossing and not crossing pairs}\label{twin}
   ```
   In the red version: `\caption{\DIFdel{Not nested and nested} \DIFadd{Crossing and not crossing} pairs}`.

### Minor: the corrections
2. **Proposition 5.4 (correction 18) is not necessary.** `f` maps the disc onto `D_{w_1,w_2,R}` and `f(0)=0`, so `0` is in the domain, and `w_1,w_2` are not in the domain. So `w_j≠0` is automatic. In Lean it is a hypothesis because the data are given in another form. By the policy of minimal changes, delete this correction. The text is again
   ```latex
   Then taking $z_{1}=w_{1}^{3}$ and $z_{2}=w_{2}^{3}$,
   ```
3. **Theorem 1.1 (2) (correction 4) is correct but longer than necessary.** That the free ends are among the `a_i` and infinity follows from the next sentence of the theorem. Only the definition of free end is used later (after (4.1)). Shorter:
   ```latex
   The points $a_{i}$ and $\{\infty\}$ are endpoints of arcs (if a point is the endpoint of only one arc we call it a free end of $\Gamma$).
   ```
4. **Section 3, numbering of the class.** The case `m=1` and the last index need the convention `ζ_{m+1}=ζ_1`. It is also useful to say why the class is one cycle. Replace "numbered cyclically in such a way that the involution relates `$\zeta_je^{it}$` with `$\zeta_{j+1}e^{-it}$` for small `$t>0$`" by
   ```latex
   numbered cyclically in such a way that the involution relates $\zeta_je^{it}$ with $\zeta_{j+1}e^{-it}$ for small $t>0$, where $\zeta_{m+1}=\zeta_1$ (this is possible, since the map $\zeta_j\mapsto\zeta_{j+1}$ is a permutation of the end points and it generates the relation)
   ```
5. **Section 3, the arcs.** In the chart of a vertex the image of an arc of `T` is a segment with an end point at `0`, not an arc of `T`. This gives the analyticity up to the end points, so it should be said. Also "the images ... is". Replace "and the images of each pair `$I_k,J_k$` is one arc `$\gamma_k$`, which is analytic since in the coordinates given above it is the image of an arc of `$\T$`." by
   ```latex
   and the image of each pair $I_k,J_k$ is one arc $\gamma_k$, which is analytic since in the coordinates given above it is an arc of $\T$ or, at the end points, a segment.
   ```
6. **Section 3, typography.** `$\Real w>0$` is printed "Rew > 0" (p. 6 of both PDFs), because `\Real` is only a text. Replace "which takes values in the half plane `$\Real w>0$`, and is imaginary in the boundary" by
   ```latex
   which takes values in the half plane $\Real(w)>0$, and is imaginary on the boundary
   ```
7. **Section 3, uniqueness.** The text gives the continuity of `h` at the regular points of `Γ`. The finite number of vertices is not mentioned. Replace "then `$h$` can be extended continuously to `$\C$`. It is analytic outside of a finite union of analytic arcs, so it is a conformal map" by
   ```latex
   then $h$ can be extended continuously to $\C$ (at the end points of the arcs too, since $f_\Pi$ and $g_\Pi$ identify the same end points of the intervals). It is analytic outside of a finite union of analytic arcs, so it is entire, and it is a conformal map
   ```
8. **Reference [BA56] is not cited any more.** Its only citation was in the proof of Lemma 3.1. Delete the item `\bibitem[BA56]{BeurAhl56}` (in the red version strike it out).
9. **p. 3, "it will be constructive".** The new proof uses the uniformization theorem and is not constructive. The numerical algorithm is not affected. Replace "Our approach although it will not yield an ``explicit'' formula it will be constructive and it is possible to implement" by
   ```latex
   Although our approach will not yield an ``explicit'' formula it is possible to implement
   ```
10. **Red version, note of Section 3.** The reader should know that two lemmas disappeared, because a deleted text quotes "Lemma 3.1". Replace "[The passage of the original is replaced.]" by
    ```latex
    [The construction of the original, with Lemmas 3.1 and 3.2, is replaced.]
    ```

### Minor: errors and gaps that remain in the paper
11. **Remark 2.4, the points are not specified.** "For any `Π` we get a solution to Problem 2" does not say for which points. This is in item 5 of the notebook but not in the paper. Replace the sentence by
    ```latex
    Thus for any $\Pi$ we get a solution to Problem~\ref{Laur}, where the points $a_i$ are the free ends of $\Gamma$ in $\C$.
    ```
    There is at least one, because a tree has at least two leaves. They are not zero, because `0` is in `Ω`. In the same remark `$g:\Omega\to D$` should be `$g:\Omega\to \D$`.
12. **p. 153, the equivalence of the two problems.** The same letter `E` is used for different sets of points (notebook, item 7; not in the paper). After Problem 2 add
    ```latex
    With the change $z\mapsto 1/z$, Problem~\ref{Laur} for the points $a_{1},\ldots,a_{n}$ is Problem~\ref{cap} for the points $0,1/a_{1},\ldots,1/a_{n}$.
    ```
13. **Section 2, "a unique continuum".** For one graph there are many continua: the image of a solution by `z↦az+b` is a solution with the same graph (for the graph with one edge, all segments). The translation is normalized, `a` is not. Replace "for any graph there is associated a unique continuum" by
    ```latex
    for any graph there is associated a unique continuum (up to a rotation and a dilation)
    ```
14. **Section 4.1, collinear points.** The figure and the system suppose a vertex of order three. This is true exactly if `0,1/a_1,1/a_2` are not collinear, that is `a_1/a_2` is not real (notebook, item 7; not in the paper). Replace "and `$a_{1},a_{2}\neq 0$`" by
    ```latex
    and $a_{1},a_{2}\neq 0$, $a_1/a_2\notin\R$ (if $a_1/a_2$ is real the arcs are contained in a line)
    ```
15. **Theorem 5.1.** Without a sign the statement is trivial (`a=0`). Replace "There is a universal constant `$a$` such that" by "There is a universal constant `$a>0$` such that".
16. **Misprints of the print that remain.** Optional, one word each.
    | text | replacement |
    |---|---|
    | a ``nested partition'' which are defined there | which is defined there |
    | one of the vertex of the tree | one of the vertices of the tree |
    | there exist at least one pair | there exists at least one pair |
    | We used a the hybrid method | We used the hybrid method |
    | two type of configurations | two types of configurations |
    | a system of equation with | a system of equations with |
    | as a initial condition | as an initial condition |
    | for the application of the P\'olya-Tchebotar\"ov we only | for the application of the P\'olya-Tchebotar\"ov problem we only |
    | Many other gave | Many others gave |
    | in order to not to have | in order not to have |
    | we cant have | we can't have |

### Minor: NOTEBOOK.md
17. **"Changes in the proofs", the chart.** `(log(z/ζ))^{2/m}` has the wrong sign: `log(z/ζ)` is in the left half plane, where the principal branch is not continuous. The paper is right. Replace by `(log(ζ/z))^{2/m}` and add "times `e^{-2πij/m}` in the `j`-th sector".
18. **Item 9.** "`w_j≠0` is needed in Proposition 5.4" is not right for the paper (finding 2). Replace by: "In Proposition 5.4 `w_j≠0` holds because `0` is in the domain; in Lean it is a hypothesis."
19. **Item 7, last line.** The remark on p. 153 (the points of the two problems) belongs to item 1. Move it there.
20. **Item 5, Definition 2.2.** Add that the caption of Figure 1 uses "nested" with the opposite meaning (left: crossing pairs, not allowed).
21. **Simplifications, inequality (5.2).** `exp(-|F(z)-F(0)|/2R_D)` can be read in two ways. Write `exp(-|F(z)-F(0)|/(2R_D))`.
22. If findings 2, 11, 12 and 14 are accepted, run `build.sh` again so that `CHANGES.md` has the new list.

## Checked and right

**The new proof of Theorem 2.3.**
* *The relation.* The reflection of `I_k=[a,b]` onto `J_k=[c,d]` relates `a` with `d` and `b` with `c`. So each end point `ζ` has one successor (the image from the interval that begins at `ζ`), and this map is a permutation. The classes are its cycles.
* *The sphere.* Two pairs that do not cross: an innermost pair is adjacent. Gluing two adjacent arcs of a closed disc by a reflection that fixes the common point gives a closed disc if the arcs are not the whole circle. The other pairs do not cross and have equal lengths, so the induction works. With one pair the quotient is a sphere. This is the only place where "properly nested" is used, and it is necessary (crossing pairs give a surface of higher genus).
* *The chart at a regular point.* On the circle `e^{is}/z=e^{iθ}` at `z=e^{i(s-θ)}`, and `e^{is}/z` maps the inner side to the outer side. Correct.
* *The orientation at a vertex.* At `z=ζ_je^{it}`, `w_j=-it`. At `z=ζ_{j+1}e^{-it}`, `w_{j+1}=it`. Correct.
* *The exponent.* `w_j^{2/m}` has argument in `[-π/m,π/m]`; the factor `e^{-2πij/m}` puts the `m` sectors one after the other. The common values are `e^{-2πij/m}(-it)^{2/m}=e^{-2πi(j+1)/m}(it)^{2/m}=t^{2/m}e^{-iπ(2j+1)/m}`. The total angle is `2π`.
* *`m=1`.* The chart is `w^2`; both `±it` go to `-t^2`. Correct. `m=2`: the chart is `w`, a regular point.
* *Compatibility.* In the coordinate `u=e^{is}/z` one has `w_{j+1}=-log(ζ_j/u)`, so the two functions are analytic continuations of each other across the arc. The center is in no other chart.
* *Uniformization.* `S` is compact and simply connected, so it is the sphere. `D` is open in `S`, and `f_Π` maps it onto `C∖Γ`. In the chart of a vertex the arc is a segment, so the arcs are analytic up to the end points.
* *Uniqueness.* A continuous function on `C` that is analytic outside of a finite number of analytic arcs is entire. It is injective in an open dense set, so it is injective, so it is `az+b`. The class sent to infinity must be fixed: `z/(1-z)^2` and `z/(1+z)^2`.

**The reasons for the replacement (notebook, item 5).** For `τ(x)=-x^2` the metric `1/|w|` in the half strip `w=log z` has finite area at the end, and each loop has length at least `log 2`. So the modulus is finite and the end is a disc. `x^2` is quasisymmetric, so Lemma 3.1 is false as stated. After a welding the map is like `x^{1/2}` at the outer end points, so the new involution is like `x^2` there if the other end point is regular.

**The other corrections.**
* 1, 2, 5, 6, 7: right. With `g(z)~cz` both sides of the equation are `c^2z^2` at infinity, and `cap K=|c|`, so `|c|` is minimal. The order of `Q` at `b` is `m-2`. If `b=a_k` the factor appears `m-1` times (notebook, item 3).
* 12: right. From Theorem 1.2 for `0,1/a_i`, `(zf'/f)^2=∏(1-f/a_i)/∏(1-f/b_j)`; this is (4.1) with the printed `C`, and `1/b_j=0` gives no factor.
* 13, 14, 15, 27, 30: right. First configuration: 7 unknowns and 7 real equations. Second: 8 and 8. The arc between `b_1` and `a_3` is `(β^1_2,α_3)`, so the fourth equation has `β^1_2`.
* 16, 17, 28: right. 19: right (Figure 12).
* 20: right. If `x<1`, the point is at distance at most one from `1` or from `2e^{iπ/3}` (with equality at `0`). The other points near the half line are a small triangle next to `P_1`. They are in `D_{w_1}` if the angle of `w_1-P_1` is between `-30` and `88` degrees; for the three values of `x` of Section 5.3 it is between `-9` and `-5`.
* 21, 29: right. 22, 23, 25, 26: right. 8, 10, 11: right.

**The rest of the paper.** Lemmas 5.2 and 5.3 (verified for the disc and by the computation of the integrals), (5.3), (5.4), Proposition 5.4 (`ψ=2-u-1/u`, `φ(z)~R^3/(|Δ||z|)` at `0`, `|G'(0)|=|Δ|cap(E)/R^3`), `|P_1-2e^{iπ/3}|=1`. The numerical bounds were not computed again.

**`base.tex` and the print.** All differences found by the comparison are of format (running heads, page numbers, position of the figures, "Email address") or of the extraction of formulas. These were compared in the images. No difference in the statements or in the displayed formulas.

**Cross references.** No reference to Lemmas 3.1 or 3.2 is left in the clean version. The other numbers are those of the print, because these lemmas were the only numbered items of Section 3. No undefined references.

**Layout.** 17 pages each. No overfull boxes. The only defect found is "Rew" (finding 6).

**NOTEBOOK.md.** The other items are right. The estimate `(1-|z|)/(1+|z|)≤exp(-|F(z)-F(0)|/(2R_D))` was derived again, and with one integral it gives a constant smaller than 32.
