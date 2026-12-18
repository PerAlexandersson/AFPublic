/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MarkedCover
public import AFPublic.Shared.RingTheory.Branch.CurveSystem
import AFPublic.Shared.RingTheory.Branch.CombineSystems
import AFPublic.Shared.RingTheory.CurveInterpolation.MovingInterpolation
import AFPublic.Shared.RingTheory.Branch.SimultaneousCover
import AFPublic.Shared.RingTheory.Branch.MixedCorrections
import AFPublic.Shared.RingTheory.Branch.EmptyTest
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Reduction of the rank bound to interpolation on one marked curve -/

public section

namespace StretchedLRFiniteness.Skeleton

open CechCube MvPolynomial

/-- In the small-rank case of `local-theorem-1`, the marked curves share one
common smooth cover. It suffices to interpolate on the curves separately. -/
theorem marked_covers_of_curve_interpolation (h : CurveInterpolation) :
    MarkedHypersurfaceCovers := by
  intro σ _ f hf F _ _ φ hC hker hφ P S hS I _ w c _ hc D hD X₀ L _ hd ht
    n δ b hz he s _ Z _ hm _ _ hw d hdn basis
  cases isEmpty_or_nonempty P with
  | inl hp => exact empty_test _ _ d
  | inr hp =>
    have hX : X₀ ⊆ L := IntermediateField.subset_adjoin D X₀
    have htop : IntermediateField.adjoin ℂ (L : Set F) = ⊤ := by
      apply top_unique
      rw [← ht]
      exact IntermediateField.adjoin.mono _ _ _ hX
    obtain ⟨J, _, _, A, l, ft, sm, fr, hl, hM, ha⟩ :=
      simultaneous_cover f hf.ne_zero φ hC hker hφ S hS w c hc L hd htop hX δ b hz he
        (fun i : s ↦ i.val) Z hm
    let : NeZero n := ⟨(Nat.zero_le d |>.trans_lt hdn).ne'⟩
    refine curve_systems_cover _ _ A (fun j i ↦ -(δ i (w (l j)) / w (l j))) ha basis
      (fun a j ↦ -(Z a (w (l j)) / w (l j))) (fun i a ↦ b i a.val) ?_ ?_
    · exact fun j i ↦ velocity_expansion _ _ (fun a ↦ Z a (w (l j))) _ (hw i (l j))
    intro a R _ _ e
    obtain ⟨E, _, _, _, _, M, hgood⟩ := hM a
    exact h F E I w (Z a) M J A l hl hgood R n e

/-- The moving-sample proof of the small-rank case of `local-theorem-1`.
On each normalized curve sample the mark and generic moving points. -/
theorem marked_covers_of_moving_samples :
    MarkedHypersurfaceCovers := by
  intro σ _ f hf F _ _ φ hC hker hφ P S hS I _ w c _ hc D hD X₀ L _ hd ht
    n δ b hz he s _ Z _ hm _ _ hw d hdn basis
  cases isEmpty_or_nonempty P with
  | inl hp => exact empty_test _ _ d
  | inr hp =>
    have hX : X₀ ⊆ L := IntermediateField.subset_adjoin D X₀
    have htop : IntermediateField.adjoin ℂ (L : Set F) = ⊤ := by
      apply top_unique
      rw [← ht]
      exact IntermediateField.adjoin.mono _ _ _ hX
    obtain ⟨J, _, _, A, l, ft, sm, fr, hl, hM, ha⟩ :=
      simultaneous_marked_cover f hf.ne_zero φ hC hker hφ S hS w c hc L hd htop hX δ b hz he
        (fun i : s ↦ i.val) Z hm
    let : NeZero n := ⟨(Nat.zero_le d |>.trans_lt hdn).ne'⟩
    refine moving_systems_cover _ _ A (fun j i ↦ -(δ i (w (l j)) / w (l j))) ha basis
      (fun a j ↦ -(Z a (w (l j)) / w (l j))) (fun i a ↦ b i a.val) ?_ ?_
    · exact fun j i ↦ velocity_expansion _ _ (fun a ↦ Z a (w (l j))) _ (hw i (l j))
    intro a R _ _ e
    obtain ⟨E, _, _, _, _, M, hnorm, hgood⟩ := hM a
    exact moving_interpolation F E I w (Z a) M hnorm J A l hl hgood R n e

end StretchedLRFiniteness.Skeleton
