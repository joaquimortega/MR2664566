# Quality pass (criteria of Tau Ceti)

Final pass (2026-12-23) on the finished formalization, with the criteria of [`GUIDE_quality.md`](GUIDE_quality.md). Five groups of files: welding (M01–M05), capacity and variation (M06–M10), Goluzin's theorem and the extraction of the partition (M11–M15, M19, M20), Laurentiev's theorem and the final files (M16–M18, M21, M28), applications (M22–M27). Details are in the "Implementation notes" of the documents M01–M28.

## Mechanical checks on the final tree
* `scripts/lbuild PolyaTchebotarev PolyaTchebotarevSolution`: success, no warnings; `PolyaTchebotarevChallenge` has the 30 intended `sorry`s.
* `#lint in PolyaTchebotarev` (14 linters): 922 declarations and 659 generated ones, no error.
* Axioms of all the 1581 constants of the project modules: `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_constants.sh`: 149 constants and 30 main theorems of the challenge file, 0 different from the project.
* `python3 scripts/check_statements.py proved .`: of the main theorems only four differ from the tag `proved`, all after the review rv6 (`logCapacity_eq_conformalRadius`, `IsExtremalMap.differentialEquation`, `makai`, and `lintegral_exitTime_le`, which replaces `exists_lintegral_exitTime_le`). The other differences are auxiliary lemmas that were shared, moved, made public or private, or replaced by library lemmas.
* `NatBinders` on the comparator list: only numbers of intervals and points, indices and degrees.
* No `sorry`, `axiom`, `native_decide`, `nolint`, `maxHeartbeats` or `set_option` in `PolyaTchebotarev/`.

## Q1–Q6
* **Q1, library duplicates: changed.** Private lemmas were replaced by results of Mathlib and Tau Ceti: arcs of crosscuts, analytic square roots, local inverses, integrals over circles, open images of univalent maps, products of linear factors. The search was by name and keyword, with `exact?` only for some statements. Known duplicates that stay, because the Tau Ceti modules are not compiled in the shared package store: `isJordanCurve_image_segment` (close to `TauCeti.isJordanCurve_image_Icc`), a one-line lemma on products in `Extremal/Equation.lean`, and `exists_conformal` in `Applications` (close to `TauCeti.exists_bijOn_self_apply_eq_of_isSimplyConnected`).
* **Q2, project duplicates: changed.** Repeated arguments are now shared lemmas (`cis_arg`, `IsWelding.sub_const`, `exists_analytic_sqrt`, `logCapacity_le_of_norm_eval_le`, `omitted_congr`, the energy and inradius lemmas of the applications). `eq_of_cis_eq` in `Extremal/Extraction.lean` is close to `NestedPartition.eq_of_cis_eq`; it is for a subdivision that is not yet a partition.
* **Q3, hypotheses and imports: changed.** Unused arguments removed (`#lint`). Imports were not minimized systematically.
* **Q4, proofs: changed.** The long proofs were split into named steps. Six proofs of the applications have between 82 and 90 lines.
* **Q5, names and doc comments: changed.** The public declarations have doc comments, and the module comments describe the mathematics.
* **Q6, blueprint: changed.** The proof documents have implementation notes where the code differs from the plan.

## Addition of 26 December 2026 (Lemmas 3.1 and 3.2, M29)
Twenty-one new files in `PolyaTchebotarev/Gluing/` (about 9400 lines; 70 files and 30800 lines in all). The same checks on the final tree:
* `scripts/lbuild PolyaTchebotarev PolyaTchebotarevChallenge PolyaTchebotarevSolution`: success, no warnings; the challenge file has the 34 intended `sorry`s.
* `#lint in PolyaTchebotarev` (14 linters): 1463 declarations plus the generated ones, no error. No `sorry`, `axiom`, `native_decide`, `nolint` or `set_option`. No declaration above 100 lines.
* `scripts/check_constants.sh`: 194 constants and 34 main theorems, 0 different. Axioms of all the constants of the project: `propext`, `Classical.choice`, `Quot.sound` only (2433 constants in 71 modules).
* `python3 scripts/check_statements.py gluing-proved .`: no public statement changed in the quality pass. The 30 older main theorems and their definitions did not change. Outside `Gluing/` only some private lemmas became public (`Welding/Hilbert`, `Welding/Energy`, `Extremal/Laurentiev`).
* Duplicates: the modules were written by different agents, and the common parts are now in five shared modules (list in `M29_Gluing.md`). `Extremal/Laurentiev` still has its own argument for the continuity of the inverse in the sphere.
