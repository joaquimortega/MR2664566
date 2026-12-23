# Quality pass (criteria of Tau Ceti)

Final pass (2026-12-23) on the finished formalization, with the criteria of [`GUIDE_quality.md`](GUIDE_quality.md). Five groups of files: welding (M01–M05), capacity and variation (M06–M10), Goluzin's theorem and the extraction of the partition (M11–M15, M19, M20), Laurentiev's theorem and the final files (M16–M18, M21, M28), applications (M22–M27). Details are in the "Implementation notes" of the documents M01–M28.

## Mechanical checks on the final tree
@FINAL@

## Q1–Q6
* **Q1, library duplicates: changed.** Private lemmas were replaced by results of Mathlib and Tau Ceti: arcs of crosscuts, analytic square roots, local inverses, integrals over circles, open images of univalent maps, products of linear factors. The search was by name and keyword, with `exact?` only for some statements. Known duplicates that stay, because the Tau Ceti modules are not compiled in the shared package store: `isJordanCurve_image_segment` (close to `TauCeti.isJordanCurve_image_Icc`), a one-line lemma on products in `Extremal/Equation.lean`, and `exists_conformal` in `Applications` (close to `TauCeti.exists_bijOn_self_apply_eq_of_isSimplyConnected`).
* **Q2, project duplicates: changed.** Repeated arguments are now shared lemmas (`cis_arg`, `IsWelding.sub_const`, `exists_analytic_sqrt`, `logCapacity_le_of_norm_eval_le`, `omitted_congr`, the energy and inradius lemmas of the applications). `eq_of_cis_eq` in `Extremal/Extraction.lean` is close to `NestedPartition.eq_of_cis_eq`; it is for a subdivision that is not yet a partition.
* **Q3, hypotheses and imports: changed.** Unused arguments removed (`#lint`). Imports were not minimized systematically.
* **Q4, proofs: changed.** The long proofs were split into named steps. Six proofs of the applications have between 82 and 90 lines.
* **Q5, names and doc comments: changed.** The public declarations have doc comments, and the module comments describe the mathematics.
* **Q6, blueprint: changed.** The proof documents have implementation notes where the code differs from the plan.
