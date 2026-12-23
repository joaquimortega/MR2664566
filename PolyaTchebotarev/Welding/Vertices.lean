/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Welding.Crossing
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Continuity at the cut points

The solution of the linear problem extends continuously to the cut points: a length-area argument
with the short images of the circular arcs centred at the cut points.

See `blueprint/M04_Vertices.md`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal NNReal Polynomial

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- `F` has a simple pole at the origin, is continuous up to the circle and even with respect to the
involution of `P`. (An exterior welding before one knows that it is injective.) -/
structure IsGluedMap {n : ℕ} (P : NestedPartition n) (F : ℂ → ℂ) (c : ℂ) : Prop where
  hasSimplePole : HasSimplePole F c
  continuousOn : ContinuousOn F (closedBall 0 1 \ {0})
  glue : ∀ k, ∀ θ ∈ P.arc k, F (cis (P.refl k θ)) = F (cis θ)

/-- A compact set and its frontier have the same projection on the lines, here along a
direction `e` in which the coordinate `f` is constant. -/
private lemma image_subset_image_frontier {A : Set ℂ} (hA : IsCompact A) {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {e : ℂ} (hfe : ∀ (z : ℂ) (t : ℝ), f (z + t * e) = f z)
    (hge : ∀ (z : ℂ) (t : ℝ), g (z + t * e) = g z + t) : f '' A ⊆ f '' frontier A := by
  rintro _ ⟨x, hx, rfl⟩
  have hK : IsCompact (A ∩ {z | f z = f x}) := hA.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨m, ⟨hmA, hmx⟩, hmax⟩ := hK.exists_isMaxOn ⟨x, hx, rfl⟩ hg.continuousOn
  refine ⟨m, ⟨subset_closure hmA, fun hint ↦ ?_⟩, hmx⟩
  have hc : Tendsto (fun t : ℝ ↦ m + t * e) (𝓝[>] 0) (𝓝 m) := by
    have h : Continuous fun t : ℝ ↦ m + t * e := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htA, ht0⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hint)).and
    self_mem_nhdsWithin).exists
  have hmem : m + t * e ∈ A ∩ {z | f z = f x} := ⟨htA, (hfe m t).trans hmx⟩
  have h1 := isMaxOn_iff.1 hmax _ hmem
  rw [hge] at h1
  exact not_le.2 (show (0 : ℝ) < t from ht0) (by linarith)

private lemma image_re_subset_frontier {A : Set ℂ} (hA : IsCompact A) :
    re '' A ⊆ re '' frontier A :=
  image_subset_image_frontier hA continuous_re continuous_im (e := I)
    (fun z t ↦ by simp) (fun z t ↦ by simp)

private lemma image_im_subset_frontier {A : Set ℂ} (hA : IsCompact A) :
    im '' A ⊆ im '' frontier A :=
  image_subset_image_frontier hA continuous_im continuous_re (e := 1)
    (fun z t ↦ by simp) (fun z t ↦ by simp)

/-- A compact subset of the plane with finite frontier is finite. -/
lemma finite_of_finite_frontier {A : Set ℂ} (hA : IsCompact A) (h : (frontier A).Finite) :
    A.Finite := by
  have hinj : Function.Injective fun z : ℂ ↦ (z.re, z.im) := fun _ _ h ↦
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine (((h.image re).prod (h.image im)).preimage hinj.injOn).subset fun x hx ↦ ?_
  exact ⟨image_re_subset_frontier hA (mem_image_of_mem _ hx),
    image_im_subset_frontier hA (mem_image_of_mem _ hx)⟩

/-- **Projection lemma.** If the frontier of a compact set `A` is covered by finitely many sets `S
i` of diameter at most `d i`, every connected subset of `A` has diameter at most `2 ∑ d i`: each
line that meets `A` meets its frontier. -/
lemma dist_le_of_frontier_subset {A C : Set ℂ} (hA : IsCompact A) (hC : IsPreconnected C)
    (hCA : C ⊆ A) {ι : Type*} [Fintype ι] {S : ι → Set ℂ} {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hS : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, dist x y ≤ d i) (h : frontier A ⊆ ⋃ i, S i) {x y : ℂ}
    (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ 2 * ∑ i, d i := by
  have key : ∀ f : ℂ → ℝ, Continuous f → LipschitzWith 1 f → f '' A ⊆ f '' frontier A →
      |f x - f y| ≤ ∑ i, d i := by
    intro f hf hlip hfr
    have h1 : uIcc (f x) (f y) ⊆ ⋃ i, f '' S i := by
      refine ((hC.image f hf.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem f hx)
        (mem_image_of_mem f hy)).trans ((image_mono hCA).trans (hfr.trans ?_))
      rw [← image_iUnion]
      exact image_mono h
    have h2 : ∀ i, volume (f '' S i) ≤ ENNReal.ofReal (d i) := by
      intro i
      refine (Real.volume_le_diam _).trans (ediam_le ?_)
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((hlip.dist_le_mul u v).trans ?_)
      simpa using hS i u hu v hv
    have h3 := (measure_mono (μ := volume) h1).trans
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h2 i))
    rw [Real.volume_interval, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hd i),
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hd i), abs_sub_comm] at h3
    exact h3
  have hre := key re continuous_re (LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_re_le_norm (u - v)) (image_re_subset_frontier hA)
  have him := key im continuous_im (LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_im_le_norm (u - v)) (image_im_subset_frontier hA)
  have := norm_le_abs_re_add_abs_im (x - y)
  rw [dist_eq_norm]
  rw [sub_re, sub_im] at this
  linarith

/-- **Existence of the glued map.** -/
theorem exists_isGluedMap {n : ℕ} (P : NestedPartition n) : ∃ F, IsGluedMap P F 1 := by
  sorry


end PolyaTchebotarev
