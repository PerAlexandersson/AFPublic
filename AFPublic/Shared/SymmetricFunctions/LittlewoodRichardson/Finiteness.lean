/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveDefs
public import Mathlib.Data.PNat.Basic
import AFPublic.Shared.Combinatorics.LatticePoints.Compression
import AFPublic.Shared.Combinatorics.LatticePoints.CompressedFinite
import AFPublic.Shared.Combinatorics.LatticePoints.EhrhartDimension
import AFPublic.Shared.Combinatorics.LatticePoints.FixedNormals
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Stretch
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Moves
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveSpanning
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Finiteness of stretched Littlewood–Richardson coefficients

We compress an LR polytope along small integral moves to its actual dimension. Fixed-normal
finiteness then gives finitely many stretching functions with fixed positive value at `1`
and bounded dimension. Conversely, finitely many functions give a dimension bound because
the Ehrhart function determines the dimension.

## Main declarations

* `LittlewoodRichardson.finite_lrStretch_of_lrDim_le`
* `LittlewoodRichardson.exists_lrDim_le_of_finite_lrStretch`
* `LittlewoodRichardson.finite_lrStretch_iff_exists_lrDim_le`
* `LittlewoodRichardson.finite_lrStretch_of_lrDim_le_of_connected`
-/

public section

namespace LittlewoodRichardson

private theorem lrRank_bounds (lam μ ν : YoungDiagram) :
    lam.colLen 0 ≤ lrRank lam μ ν ∧ μ.colLen 0 ≤ lrRank lam μ ν ∧
      ν.colLen 0 ≤ lrRank lam μ ν :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem lrDim_eq_of_lrStretch_eq {lam μ ν lam' μ' ν' : YoungDiagram}
    (hpos : 0 < lrStretch lam μ ν 1) (hpos' : 0 < lrStretch lam' μ' ν' 1)
    (heq : ∀ n : ℕ, 1 ≤ n → lrStretch lam μ ν n = lrStretch lam' μ' ν' n) :
    lrDim lam μ ν = lrDim lam' μ' ν' := by
  obtain ⟨hlam, hμ, hν⟩ := lrRank_bounds lam μ ν
  obtain ⟨hlam', hμ', hν'⟩ := lrRank_bounds lam' μ' ν'
  obtain ⟨z, hz⟩ := nonempty_intPoints_lrPolytopeAt hlam hμ hν hpos
  obtain ⟨z', hz'⟩ := nonempty_intPoints_lrPolytopeAt hlam' hμ' hν' hpos'
  exact RationalPolytope.finrank_vectorSpan_eq_of_ehrhart_eq _ _ ⟨_, hz⟩ ⟨_, hz'⟩
    fun n hn => by
      rw [ehrhart_lrPolytopeAt hlam hμ hν hn, ehrhart_lrPolytopeAt hlam' hμ' hν' hn]
      exact heq n hn

/-- Fixed positive value at `1` and bounded dimension give finitely many stretching functions,
provided that LR moves span the direction spaces. -/
theorem finite_lrStretch_of_lrDim_le (hspan : SkewGT.LRMoveSpanning) {k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram, (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧
      f 1 = k ∧ lrDim lam μ ν ≤ d}.Finite := by
  let G (e : ℕ) : Set (ℕ+ → ℕ) :=
    {g | ∃ (T : Set ((Fin e → ℤ) × ℤ)) (S : Set (Fin e → ℤ)),
      LatticeCount.IsSmallSystem 2 T ∧ (∀ s ∈ S, ∀ i, |s i| ≤ 1) ∧
      LatticeCount.IsBoxBounded (LatticeCount.cutSet T) ∧
      (LatticeCount.modSet (LatticeCount.cutSet T) S 1).Finite ∧
      (g = fun N : ℕ+ => LatticeCount.modCount (LatticeCount.cutSet T) S N) ∧ g 1 ≤ k}
  have hG (e : ℕ) : (G e).Finite :=
    LatticeCount.finite_modCount_functions_of LatticeCount.finite_cutSets e 2 k
  refine ((Set.finite_Iic d).biUnion fun e _ => hG e).subset ?_
  rintro f ⟨lam, μ, ν, rfl, hvalue, hdim⟩
  refine Set.mem_iUnion.2 ⟨lrDim lam μ ν, Set.mem_iUnion.2 ⟨hdim, ?_⟩⟩
  obtain ⟨hlam, hμ, hν⟩ := lrRank_bounds lam μ ν
  have hpos : 0 < lrStretch lam μ ν 1 := by
    change lrStretch lam μ ν 1 = k at hvalue
    lia
  let P := lrPolytopeAt (lrRank lam μ ν) lam μ ν
  let C := {c : Fin (lrRank lam μ ν + 1) × Fin (lrRank lam μ ν) → ℤ |
    SkewGT.IsLRStep c ∧ (fun j => (c j : ℚ)) ∈ vectorSpan ℚ P.toSet}
  obtain ⟨z, hz⟩ := nonempty_intPoints_lrPolytopeAt hlam hμ hν hpos
  obtain ⟨T, S, hT, hS, hbox, hcount⟩ := P.exists_compression (L := 2)
    (d := lrDim lam μ ν) rfl hz C
    (fun c hc => hc.1.1)
    (fun c hc => SkewGT.abs_sum_A_mul_le_two hc.1 hc.2)
    (fun c hc => hc.2) (hspan _ lam μ ν hlam hμ hν)
  refine ⟨T, S, hT, hS, hbox, (hcount 1 le_rfl).1, ?_, ?_⟩
  · funext N
    exact (ehrhart_lrPolytopeAt hlam hμ hν N.pos).symm.trans (hcount N N.pos).2
  · exact hvalue.le

/-- Finitely many stretching functions with fixed positive value at `1` give a uniform
bound on the dimension, without a move-spanning assumption. -/
theorem exists_lrDim_le_of_finite_lrStretch {k : ℕ} (hk : 1 ≤ k)
    (hfin : {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k}.Finite) :
    ∃ D : ℕ, ∀ lam μ ν : YoungDiagram, lrStretch lam μ ν 1 = k → lrDim lam μ ν ≤ D := by
  classical
  let F : Set (ℕ+ → ℕ) := {f | ∃ lam μ ν : YoungDiagram,
    (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k}
  have hr : ∀ f : F, ∃ lam μ ν : YoungDiagram,
      (f.val = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f.val 1 = k := fun f => f.property
  choose a b c hf hkf using hr
  have : Finite F := hfin.to_subtype
  obtain ⟨D, hD⟩ := (Set.finite_range fun f : F => lrDim (a f) (b f) (c f)).bddAbove
  refine ⟨D, fun lam μ ν hvalue => ?_⟩
  let f : F := ⟨(fun n : ℕ+ => lrStretch lam μ ν n), lam, μ, ν, rfl, hvalue⟩
  have hpos : 0 < lrStretch lam μ ν 1 := by lia
  have hpos' : 0 < lrStretch (a f) (b f) (c f) 1 := by
    have hv := congrFun (hf f) 1
    have hv' := hkf f
    change lrStretch lam μ ν 1 = lrStretch (a f) (b f) (c f) 1 at hv
    lia
  have heq : lrDim lam μ ν = lrDim (a f) (b f) (c f) :=
    lrDim_eq_of_lrStretch_eq hpos hpos' fun n hn => congrFun (hf f) ⟨n, hn⟩
  rw [heq]
  exact hD (Set.mem_range_self f)

/-- Fixed positive value at `1`: finiteness is equivalent to bounded dimension, provided
that LR moves span the direction spaces. -/
theorem finite_lrStretch_iff_exists_lrDim_le (hspan : SkewGT.LRMoveSpanning) {k : ℕ}
    (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k}.Finite ↔
    ∃ D : ℕ, ∀ lam μ ν : YoungDiagram, lrStretch lam μ ν 1 = k → lrDim lam μ ν ≤ D := by
  constructor
  · exact exists_lrDim_le_of_finite_lrStretch hk
  · rintro ⟨D, hD⟩
    refine (finite_lrStretch_of_lrDim_le hspan hk D).subset ?_
    rintro f ⟨lam, μ, ν, rfl, hvalue⟩
    exact ⟨lam, μ, ν, rfl, hvalue, hD lam μ ν hvalue⟩

/-- The connectedness hypothesis supplies the move-spanning input to finiteness. -/
theorem finite_lrStretch_of_lrDim_le_of_connected (h : SkewGT.LRConnected) {k : ℕ}
    (hk : 1 ≤ k) (d : ℕ) : {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k ∧ lrDim lam μ ν ≤ d}.Finite :=
  finite_lrStretch_of_lrDim_le h.moveSpanning hk d

end LittlewoodRichardson

end
