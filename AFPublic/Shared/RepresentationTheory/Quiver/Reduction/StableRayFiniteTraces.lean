/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayWords
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayJets
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Finitely many word traces detect infinitesimal conjugation -/

public section

noncomputable section

namespace Matrix

open Module

variable {k n J : Type*} [Field k] [Fintype n] [DecidableEq n] [Finite J]

/-- A generating family admits a finite set of word traces whose simultaneous
first-order kernel consists of inner conjugations. -/
theorem exists_finset_words_detecting_inner (o : n) (X : J → Matrix n n k)
    (hX : Algebra.adjoin k (Set.range X) = ⊤) :
    ∃ S : Finset (List J), ∀ Y : J → Matrix n n (DualNumber k),
      (∀ j, (dualNumberEquiv (Y j)).fst = X j) →
      (∀ w ∈ S, (trace (w.map Y).prod).snd = 0) →
      ∃ H : Matrix n n k, ∀ j, (dualNumberEquiv (Y j)).snd = H * X j - X j * H := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let T : Set (Matrix n n k) := Set.range fun w : List J ↦ (w.map X).prod
  have ht : ⊤ ≤ Submodule.span k T := by
    rw [show Submodule.span k T = (Algebra.adjoin k (Set.range X)).toSubmodule from
      Algebra.span_words_eq_adjoin X, hX]
    rfl
  let I : Set (Matrix n n k) :=
    (linearIndepOn_empty k (id : Matrix n n k → Matrix n n k)).extend (Set.empty_subset T)
  let W : Basis I k (Matrix n n k) := Basis.ofSpan ht
  have : Finite I := Module.Finite.finite_basis W
  let : Fintype I := Fintype.ofFinite I
  have hw (i : I) : ∃ w : List J, (w.map X).prod = W i :=
    Basis.ofSpan_subset ht (Set.mem_range_self i)
  choose w hw using hw
  let S : Finset (List J) :=
    Finset.univ.image (fun ij : I × I ↦ w ij.1 ++ w ij.2) ∪
      Finset.univ.image (fun ijl : (I × I) × I ↦ (w ijl.1.1 ++ w ijl.1.2) ++ w ijl.2) ∪
      Finset.univ.image (fun ji : J × I ↦ ji.1 :: w ji.2)
  refine ⟨S, fun Y hY hS ↦ ?_⟩
  have hv (v : List J) : (dualNumberEquiv (v.map Y).prod).fst = (v.map X).prod := by
    induction v with
    | nil => simp only [List.map_nil, List.prod_nil, map_one, TrivSqZeroExt.fst_one]
    | cons j v ih => simp only [List.map_cons, List.prod_cons, map_mul,
        TrivSqZeroExt.fst_mul, hY, ih]
  have hW (i : I) : (dualNumberEquiv ((w i).map Y).prod).fst = W i := by
    rw [hv, hw]
  obtain ⟨H, hH⟩ := exists_inner_of_dual_trace_jets o W
    (fun i ↦ ((w i).map Y).prod) hW Y
    (fun i j ↦ by
      have hm : w i ++ w j ∈ S := by
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa only [List.map_append, List.prod_append] using hS _ hm)
    (fun i j l ↦ by
      have hm : (w i ++ w j) ++ w l ∈ S := by
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨((i, j), l), Finset.mem_univ _, rfl⟩
      simpa only [List.map_append, List.prod_append] using hS _ hm)
    (fun j i ↦ by
      have hm : j :: w i ∈ S := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩)
      simpa only [List.map_cons, List.prod_cons] using hS _ hm)
  exact ⟨H, fun j ↦ by simpa only [hY] using hH j⟩

end Matrix
