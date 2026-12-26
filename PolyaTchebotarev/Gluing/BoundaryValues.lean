/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Extremal.Laurentiev

/-!
# Boundary values of univalent functions, in the plane and in the Riemann sphere

* `finPart`, `invPart`: a point of the sphere, and its inverse, as complex numbers;
* `not_tendsto_nhds_zero_of_injOn`: a univalent function on the disc with `f 0 = 0` stays away from
  `0` near the circle.
-/

open Complex Metric Set Filter
open scoped Real Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The finite part of a point of the sphere, `0` at infinity. -/
def finPart (x : OnePoint ℂ) : ℂ := x.elim 0 id

/-- The inverse of a point of the sphere, `0` at infinity (and at `0`). -/
def invPart (x : OnePoint ℂ) : ℂ := x.elim 0 (·⁻¹)

/-- `finPart` is continuous at the finite points. -/
lemma continuousAt_finPart {x : OnePoint ℂ} (hx : x ≠ OnePoint.infty) :
    ContinuousAt finPart x := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact OnePoint.continuousAt_coe.2 continuousAt_id

/-- `invPart` is continuous at the points other than `0`, `∞` included. -/
lemma continuousAt_invPart {x : OnePoint ℂ} (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousAt invPart x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    change Tendsto (fun w : ℂ ↦ w⁻¹) (coclosedCompact ℂ) (𝓝 0)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe w =>
    exact OnePoint.continuousAt_coe.2 (continuousAt_inv₀ fun h ↦ hx (by rw [h]))

/-- A univalent function on the disc with `f 0 = 0` does not tend to `0` at a point of the
circle. -/
lemma not_tendsto_nhds_zero_of_injOn {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0) {x : ℂ} (hx : ‖x‖ = 1) :
    ¬ Tendsto f (𝓝[ball (0 : ℂ) 1] x) (𝓝 0) := by
  intro h
  have hhalf : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hmem : f '' ball 0 (1 / 2) ∈ 𝓝 (0 : ℂ) :=
    (isOpen_image_of_injOn_ball hd hi isOpen_ball hhalf).mem_nhds
      ⟨0, mem_ball_self (by norm_num), h0⟩
  have hfar : ∀ᶠ y : ℂ in 𝓝 x, 1 / 2 < ‖y‖ :=
    continuous_norm.continuousAt.eventually_const_lt
      (show (1 / 2 : ℝ) < ‖x‖ by rw [hx]; norm_num)
  have : (𝓝[ball (0 : ℂ) 1] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hx]
  obtain ⟨y, ⟨⟨v, hv, hvy⟩, hy2⟩, hy⟩ := (((h.eventually hmem).and
    (nhdsWithin_le_nhds hfar)).and self_mem_nhdsWithin).exists
  rw [← hi (hhalf hv) hy hvy, ← not_le] at hy2
  exact hy2 (mem_ball_zero_iff.1 hv).le

end PolyaTchebotarev
