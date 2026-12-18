/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import TauCeti.RingTheory.Derivation.Algebraic
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Generic coordinate differentials in characteristic zero -/

@[expose] public section

noncomputable section

namespace Derivation

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L]

/-- Evaluation on the coordinate functions, linear in the derivation. -/
def coordinateValues (f : ι → L) : Derivation k L L →ₗ[L] (ι → L) where
  toFun δ i := δ (f i)
  map_add' δ ε := by ext i; simp
  map_smul' c δ := by ext i; simp

/-- Generic coordinate differentials detect tangent derivations in characteristic zero. -/
theorem coordinateValues_injective [CharZero L] (f : ι → L)
    [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range f)) L] :
    Function.Injective (coordinateValues (k := k) f) := by
  intro δ ε h
  have heq : Set.EqOn δ ε (Set.range f) := by
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  have hvan : ∀ a ∈ Algebra.adjoin k (Set.range f), (δ - ε) a = 0 := by
    exact fun a ha ↦ sub_eq_zero.mpr (Derivation.eqOn_adjoin heq ha)
  have hz : δ - ε = 0 := Derivation.ext fun x ↦
    (δ - ε).apply_eq_zero_of_isAlgebraic hvan (Algebra.IsAlgebraic.isAlgebraic x)
  exact sub_eq_zero.mp hz

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A finite separable function-field extension is more than is needed: algebraicity
and characteristic zero already make coordinate evaluation injective at the generic point. -/
theorem coordinateValues_injective_of_algebraic_field [CharZero L] (f : ι → L)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range f)) L] :
    Function.Injective (coordinateValues (k := k) f) := by
  let A := Algebra.adjoin k (Set.range f)
  let F := IntermediateField.adjoin k (Set.range f)
  let : Algebra.IsAlgebraic A L := Algebra.IsAlgebraic.trans A F L
  exact coordinateValues_injective (k := k) f

end Derivation
