/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic

/-! # A parameter and its inverse on a function field -/

public section

namespace ParameterCurve

/-- A finite extension of a rational function field has a transcendental parameter
whose inverse is also transcendental. -/
theorem exists_parameter {k T : Type} [Field k] [Field T] [Algebra k T]
    [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T] :
    TauCeti.IsFunctionField k T ∧ ∃ x : T, Transcendental k x ∧ Transcendental k x⁻¹ := by
  let x := algebraMap (RatFunc k) T RatFunc.X
  have hx : Transcendental k x :=
    (transcendental_algebraMap_iff (R := k) (algebraMap (RatFunc k) T).injective).mpr
      RatFunc.transcendental_X
  exact ⟨(TauCeti.isFunctionField_iff_functionField (k := k) (F := T)).mpr inferInstance,
    x, hx, fun h ↦ hx (IsAlgebraic.inv_iff.mp h)⟩

end ParameterCurve
