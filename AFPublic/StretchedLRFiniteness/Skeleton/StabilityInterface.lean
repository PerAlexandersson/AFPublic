/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction
import Mathlib.Tactic

/-! # The paper and shared stability interfaces on nonzero dimensions -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
theorem isStable_iff_isDimensionStable {a : Q → ℕ} (ha0 : a ≠ 0)
    (θ : Q → ℤ) (A : CoordRep ℂ Q a) : IsStable θ A ↔ IsDimensionStable θ A := by
  classical
  constructor
  · intro h
    refine ⟨ha0, h.1, ?_⟩
    intro d hd0 hda hd
    obtain ⟨K, hK⟩ := hd
    have hne : ∃ v, K.carrier v ≠ ⊥ := by
      by_contra hn
      push Not at hn
      apply hd0
      funext v
      rw [← hK v, hn v]
      simp
    have hproper : ∃ v, K.carrier v ≠ ⊤ := by
      by_contra hn
      push Not at hn
      apply hda
      funext v
      rw [← hK v, hn v]
      simp
    simpa only [hK] using h.2 K hne hproper
  · intro h
    refine ⟨h.2.1, ?_⟩
    intro K hne hproper
    let d := fun v ↦ Module.finrank ℂ (K.carrier v)
    have hd0 : d ≠ 0 := by
      intro hz
      obtain ⟨v, hv⟩ := hne
      apply hv
      exact Submodule.finrank_eq_zero.mp (congrFun hz v)
    have hda : d ≠ a := by
      intro hz
      obtain ⟨v, hv⟩ := hproper
      apply hv
      apply Submodule.eq_top_of_finrank_eq
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using congrFun hz v
    exact h.2.2 d hd0 hda ⟨K, fun _ ↦ rfl⟩

theorem eulerWeightLeft_eq_coordLeftEulerWeight (a : Q → ℕ) :
    eulerWeightLeft a = coordLeftEulerWeight a := by
  classical
  funext v
  exact (coordLeftEulerWeight_eq_eulerForm a v).symm

theorem pair_isStableNegative_iff_shared (p : Pair) :
    p.IsStableNegative ↔ StableNegativePair ℂ p.source p.target := by
  have hw : eulerWeightLeft p.source = coordLeftEulerWeight p.source :=
    eulerWeightLeft_eq_coordLeftEulerWeight p.source
  have hs0 (h : 1 < srcDeg p.source) : p.source ≠ 0 := by
    intro hz
    simp [hz, srcDeg, eulerForm] at h
  have ht0 (h : 1 < srcDeg p.target) : p.target ≠ 0 := by
    intro hz
    simp [hz, srcDeg, eulerForm] at h
  constructor
  · rintro ⟨hp, hs, ht, hsn, htn⟩
    refine ⟨hp.1, hp.2, hs.mono (fun _ hx ↦
      (isStable_iff_isDimensionStable (hs0 hsn) _ _).mp hx), ?_, hsn, htn⟩
    rw [← hw]
    exact ht.mono fun _ hx ↦ (isStable_iff_isDimensionStable (ht0 htn) _ _).mp hx
  · rintro ⟨he, hH, hs, ht, hsn, htn⟩
    refine ⟨⟨he, hH⟩, hs.mono (fun _ hx ↦
      (isStable_iff_isDimensionStable (hs0 hsn) _ _).mpr hx), ?_, hsn, htn⟩
    rw [hw]
    exact ht.mono fun _ hx ↦ (isStable_iff_isDimensionStable (ht0 htn) _ _).mpr hx

end StretchedLRFiniteness.Skeleton
