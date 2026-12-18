/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Cardinality

/-! # Cardinality of extensions of infinite constant fields -/

public section

open Cardinal

/-- A finite adjunction followed by an algebraic extension leaves the cardinality
of an infinite base field unchanged. -/
theorem IntermediateField.cardinal_eq_of_algebraic_adjoin {F k I : Type} [Field F] [Infinite F]
    [Field k] [Algebra F k] [Finite I] (x : I → k)
    (h : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range x)) k) :
    Cardinal.mk k = Cardinal.mk F := by
  let E := IntermediateField.adjoin F (Set.range x)
  let : Algebra.IsAlgebraic E k := h
  have hF : ℵ₀ ≤ #F := aleph0_le_mk F
  have hI : #(Set.range x) ≤ ℵ₀ := (mk_range_le (f := x)).trans (lt_aleph0_of_finite I).le
  have hE : #E ≤ #F :=
    (IntermediateField.cardinalMk_adjoin_le F _).trans
      (sup_le (sup_le le_rfl (hI.trans hF)) hF)
  exact le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max E k).trans (max_le hE hF))
    (mk_le_of_injective (algebraMap F k).injective)

/-- An algebraic closure has the same cardinality as its infinite base field. -/
theorem AlgebraicClosure.cardinal_eq_base (k : Type) [Field k] [Infinite k] :
    Cardinal.mk (AlgebraicClosure k) = Cardinal.mk k := by
  exact le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max k (AlgebraicClosure k)).trans_eq
      (max_eq_left (aleph0_le_mk k)))
    (mk_le_of_injective (algebraMap k (AlgebraicClosure k)).injective)
