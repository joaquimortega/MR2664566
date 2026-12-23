/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PolyaTchebotarev.Final.Systems

/-!
# The systems of equations for six symmetric points

Section 4.2 of the paper: the equations satisfied by the welding map of the two symmetric
configurations of six points. Each equation is the identity `fb = fb ∘ τ` on a closed interval of
the partition, evaluated at an end or at the midpoint, and the symmetry of the map gives the real
and the conjugate values. See `blueprint/M28_Main.md`.

## Implementation notes

In the fourth equation of the second system the paper writes `β₃²` where it should have `β₂¹`.
-/

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology

@[expose] public noncomputable section

namespace PolyaTchebotarev

/-- The equations of the first symmetric configuration of six points. -/
lemma sixPoint_system_one_aux {P : NestedPartition 7} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb)
    (hpair : P.pair = ![13, 2, 1, 10, 5, 4, 7, 6, 9, 8, 3, 12, 11, 0])
    (h0 : P.cut 0 = 0) (hinf : fb 1 = OnePoint.infty) (hcut : ∀ i, P.cut i.rev = 2 * π - P.cut i)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    P.cut 7 = π ∧
      (∃ b₁ b₂ : ℝ, (∀ i ∈ ({1, 3, 11, 13} : Set (Fin 15)), fb (cis (P.cut i)) = (b₁ : ℂ)) ∧
        ∀ i ∈ ({4, 6, 8, 10} : Set (Fin 15)), fb (cis (P.cut i)) = (b₂ : ℂ)) ∧
      (∃ x : ℝ, fb (cis (P.cut 1 / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 2 + P.cut 1) / 2)) = fb (cis ((P.cut 2 + P.cut 3) / 2)) ∧
      (∃ x : ℝ, fb (cis ((P.cut 3 + P.cut 4) / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 5 + P.cut 4) / 2)) = fb (cis ((P.cut 5 + P.cut 6) / 2)) ∧
      (∃ x : ℝ, fb (cis ((P.cut 7 + P.cut 6) / 2)) = (x : ℂ)) := by
  have hm : StrictMono P.cut := P.strictMono_cut
  have hp : ∀ k j, ![13, 2, 1, 10, 5, 4, 7, 6, 9, 8, 3, 12, 11, 0] k = j → P.pair k = j :=
    fun k j e ↦ by rw [hpair]; exact e
  have l1 : P.cut 3 - P.cut 2 = P.cut 2 - P.cut 1 :=
    P.length_index 1 2 (hp _ _ rfl) 1 2 2 3 rfl rfl rfl rfl
  have l4 : P.cut 6 - P.cut 5 = P.cut 5 - P.cut 4 :=
    P.length_index 4 5 (hp _ _ rfl) 4 5 5 6 rfl rfl rfl rfl
  have h14 : P.cut 14 = P.cut 0 + 2 * π := P.cut_last
  have r1 : P.cut 13 = 2 * π - P.cut 1 := hcut 1
  have r3 : P.cut 11 = 2 * π - P.cut 3 := hcut 3
  have r4 : P.cut 10 = 2 * π - P.cut 4 := hcut 4
  have r6 : P.cut 8 = 2 * π - P.cut 6 := hcut 6
  have r7 : P.cut 7 = 2 * π - P.cut 7 := hcut 7
  have m01 : P.cut 0 < P.cut 1 := hm (by decide)
  have m12 : P.cut 1 < P.cut 2 := hm (by decide)
  have m34 : P.cut 3 < P.cut 4 := hm (by decide)
  have m45 : P.cut 4 < P.cut 5 := hm (by decide)
  have m67 : P.cut 6 < P.cut 7 := hm (by decide)
  have m89 : P.cut 8 < P.cut 9 := hm (by decide)
  have h7 : P.cut 7 = π := by linarith
  have fin : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) ≠ OnePoint.infty := fun θ hθ ↦
    h.ne_infty h0 hinf 0 rfl (by rw [hp 0 13 rfl]; rfl) hθ
  have g := h.glue_index
  have real : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) = fb (cis (2 * π - θ)) →
      ∃ x : ℝ, fb (cis θ) = (x : ℂ) := fun θ hθ ↦ h.exists_eq_real hsymm (fin θ hθ)
  have e13 : fb (cis (P.cut 1)) = fb (cis (P.cut 13)) :=
    g 0 13 (hp _ _ rfl) 0 1 14 rfl rfl rfl ⟨m01.le, le_rfl⟩ (by linarith)
  have e3 : fb (cis (P.cut 1)) = fb (cis (P.cut 3)) :=
    g 1 2 (hp _ _ rfl) 1 2 3 rfl rfl rfl ⟨le_rfl, m12.le⟩ rfl
  have e11 : fb (cis (P.cut 3)) = fb (cis (P.cut 11)) :=
    g 3 10 (hp _ _ rfl) 3 4 11 rfl rfl rfl ⟨le_rfl, m34.le⟩ rfl
  have e6 : fb (cis (P.cut 4)) = fb (cis (P.cut 6)) :=
    g 4 5 (hp _ _ rfl) 4 5 6 rfl rfl rfl ⟨le_rfl, m45.le⟩ rfl
  have e8 : fb (cis (P.cut 6)) = fb (cis (P.cut 8)) :=
    g 6 7 (hp _ _ rfl) 6 7 8 rfl rfl rfl ⟨le_rfl, m67.le⟩ rfl
  have e10 : fb (cis (P.cut 8)) = fb (cis (P.cut 10)) :=
    g 8 9 (hp _ _ rfl) 8 9 10 rfl rfl rfl ⟨le_rfl, m89.le⟩ rfl
  obtain ⟨b₁, hb₁⟩ := real (P.cut 1) ⟨by linarith, by linarith⟩ (by rw [← r1]; exact e13)
  obtain ⟨b₂, hb₂⟩ := real (P.cut 4) ⟨by linarith, by linarith⟩
    (by rw [← r4]; exact (e6.trans e8).trans e10)
  refine ⟨h7, ⟨b₁, b₂, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl | rfl | rfl | rfl)
    exacts [hb₁, e3.symm.trans hb₁, (e3.trans e11).symm.trans hb₁, e13.symm.trans hb₁]
  · rintro i (rfl | rfl | rfl | rfl)
    exacts [hb₂, e6.symm.trans hb₂, (e6.trans e8).symm.trans hb₂,
      ((e6.trans e8).trans e10).symm.trans hb₂]
  · exact real _ ⟨by linarith, by linarith⟩
      (g 0 13 (hp _ _ rfl) 0 1 14 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 1 2 (hp _ _ rfl) 1 2 3 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact real _ ⟨by linarith, by linarith⟩
      (g 3 10 (hp _ _ rfl) 3 4 11 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 4 5 (hp _ _ rfl) 4 5 6 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact real _ ⟨by linarith, by linarith⟩
      (g 6 7 (hp _ _ rfl) 6 7 8 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))

/-- The equations of the second symmetric configuration of six points. -/
lemma sixPoint_system_two_aux {P : NestedPartition 8} {f : ℂ → ℂ} {fb : ℂ → OnePoint ℂ}
    (h : IsWelding P f fb)
    (hpair : P.pair = ![15, 6, 3, 2, 5, 4, 1, 8, 7, 14, 11, 10, 13, 12, 9, 0])
    (h0 : P.cut 0 = 0) (hinf : fb 1 = OnePoint.infty) (hcut : ∀ i, P.cut i.rev = 2 * π - P.cut i)
    (hsymm : ∀ z ∈ ball (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) :
    P.cut 8 = π ∧ P.cut 7 = P.cut 6 + (P.cut 2 - P.cut 1) ∧
      (∃ (b₁ : ℝ) (b₂ : ℂ),
        (∀ i ∈ ({1, 7, 9, 15} : Set (Fin 17)), fb (cis (P.cut i)) = (b₁ : ℂ)) ∧
        (∀ i ∈ ({2, 4, 6} : Set (Fin 17)), fb (cis (P.cut i)) = b₂) ∧
        ∀ i ∈ ({10, 12, 14} : Set (Fin 17)), fb (cis (P.cut i)) = (starRingEnd ℂ b₂ : ℂ)) ∧
      (∃ x : ℝ, fb (cis (P.cut 1 / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 3 + P.cut 2) / 2)) = fb (cis ((P.cut 3 + P.cut 4) / 2)) ∧
      fb (cis ((P.cut 5 + P.cut 4) / 2)) = fb (cis ((P.cut 5 + P.cut 6) / 2)) ∧
      (∃ x : ℝ, fb (cis ((P.cut 8 + P.cut 7) / 2)) = (x : ℂ)) ∧
      fb (cis ((P.cut 1 + P.cut 2) / 2)) = fb (cis ((P.cut 6 + P.cut 7) / 2)) := by
  have hm : StrictMono P.cut := P.strictMono_cut
  have hp : ∀ k j, ![15, 6, 3, 2, 5, 4, 1, 8, 7, 14, 11, 10, 13, 12, 9, 0] k = j →
      P.pair k = j := fun k j e ↦ by rw [hpair]; exact e
  have l1 : P.cut 7 - P.cut 6 = P.cut 2 - P.cut 1 :=
    P.length_index 1 6 (hp _ _ rfl) 1 2 6 7 rfl rfl rfl rfl
  have l2 : P.cut 4 - P.cut 3 = P.cut 3 - P.cut 2 :=
    P.length_index 2 3 (hp _ _ rfl) 2 3 3 4 rfl rfl rfl rfl
  have l4 : P.cut 6 - P.cut 5 = P.cut 5 - P.cut 4 :=
    P.length_index 4 5 (hp _ _ rfl) 4 5 5 6 rfl rfl rfl rfl
  have h16 : P.cut 16 = P.cut 0 + 2 * π := P.cut_last
  have r1 : P.cut 15 = 2 * π - P.cut 1 := hcut 1
  have r2 : P.cut 14 = 2 * π - P.cut 2 := hcut 2
  have r4 : P.cut 12 = 2 * π - P.cut 4 := hcut 4
  have r6 : P.cut 10 = 2 * π - P.cut 6 := hcut 6
  have r7 : P.cut 9 = 2 * π - P.cut 7 := hcut 7
  have r8 : P.cut 8 = 2 * π - P.cut 8 := hcut 8
  have m01 : P.cut 0 < P.cut 1 := hm (by decide)
  have m12 : P.cut 1 < P.cut 2 := hm (by decide)
  have m23 : P.cut 2 < P.cut 3 := hm (by decide)
  have m45 : P.cut 4 < P.cut 5 := hm (by decide)
  have m78 : P.cut 7 < P.cut 8 := hm (by decide)
  have h8 : P.cut 8 = π := by linarith
  have fin : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) ≠ OnePoint.infty := fun θ hθ ↦
    h.ne_infty h0 hinf 0 rfl (by rw [hp 0 15 rfl]; rfl) hθ
  have g := h.glue_index
  have real : ∀ θ ∈ Ioo 0 (2 * π), fb (cis θ) = fb (cis (2 * π - θ)) →
      ∃ x : ℝ, fb (cis θ) = (x : ℂ) := fun θ hθ ↦ h.exists_eq_real hsymm (fin θ hθ)
  have e15 : fb (cis (P.cut 1)) = fb (cis (P.cut 15)) :=
    g 0 15 (hp _ _ rfl) 0 1 16 rfl rfl rfl ⟨m01.le, le_rfl⟩ (by linarith)
  have e7 : fb (cis (P.cut 1)) = fb (cis (P.cut 7)) :=
    g 1 6 (hp _ _ rfl) 1 2 7 rfl rfl rfl ⟨le_rfl, m12.le⟩ rfl
  have e9 : fb (cis (P.cut 7)) = fb (cis (P.cut 9)) :=
    g 7 8 (hp _ _ rfl) 7 8 9 rfl rfl rfl ⟨le_rfl, m78.le⟩ rfl
  have e6 : fb (cis (P.cut 2)) = fb (cis (P.cut 6)) :=
    g 1 6 (hp _ _ rfl) 1 2 7 rfl rfl rfl ⟨m12.le, le_rfl⟩ (by linarith)
  have e4 : fb (cis (P.cut 2)) = fb (cis (P.cut 4)) :=
    g 2 3 (hp _ _ rfl) 2 3 4 rfl rfl rfl ⟨le_rfl, m23.le⟩ rfl
  obtain ⟨b₁, hb₁⟩ := real (P.cut 1) ⟨by linarith, by linarith⟩ (by rw [← r1]; exact e15)
  obtain ⟨b₂, hb₂⟩ := OnePoint.ne_infty_iff_exists.1
    (fin (P.cut 2) ⟨by linarith, by linarith⟩)
  have conj : ∀ {θ φ : ℝ}, φ = 2 * π - θ → fb (cis θ) = (b₂ : OnePoint ℂ) →
      fb (cis φ) = ((starRingEnd ℂ b₂ : ℂ) : OnePoint ℂ) := fun hφ hθ ↦ by
    rw [h.apply_cis_of_add hsymm hφ, hθ, OnePoint.map_some]
  refine ⟨h8, by linarith, ⟨b₁, b₂, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl | rfl | rfl | rfl)
    exacts [hb₁, e7.symm.trans hb₁, (e7.trans e9).symm.trans hb₁, e15.symm.trans hb₁]
  · rintro i (rfl | rfl | rfl)
    exacts [hb₂.symm, e4.symm.trans hb₂.symm, e6.symm.trans hb₂.symm]
  · rintro i (rfl | rfl | rfl)
    exacts [conj r6 (e6.symm.trans hb₂.symm), conj r4 (e4.symm.trans hb₂.symm),
      conj r2 hb₂.symm]
  · exact real _ ⟨by linarith, by linarith⟩
      (g 0 15 (hp _ _ rfl) 0 1 16 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 2 3 (hp _ _ rfl) 2 3 4 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact g 4 5 (hp _ _ rfl) 4 5 6 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)
  · exact real _ ⟨by linarith, by linarith⟩
      (g 7 8 (hp _ _ rfl) 7 8 9 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith))
  · exact g 1 6 (hp _ _ rfl) 1 2 7 rfl rfl rfl ⟨by linarith, by linarith⟩ (by linarith)

end PolyaTchebotarev
