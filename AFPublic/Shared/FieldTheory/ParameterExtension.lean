/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Rational parameters after extension of constants -/

public section

namespace ParameterCurve

/-- The parameter of a function field stays transcendental after a linearly disjoint extension
of constants, and the compositum stays finite over the new rational function field. -/
theorem extend_parameter {k T K E : Type} [Field k] [Field T] [Field K] [Field E]
    [Algebra k T] [Algebra k K] [Algebra k E] [Algebra T E] [Algebra K E]
    [IsScalarTower k T E] [IsScalarTower k K E]
    [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T]
    (hd : (IsScalarTower.toAlgHom k T E).fieldRange.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (Set.range (algebraMap T E)) = ⊤) :
    ∃ _ : Algebra (RatFunc K) E,
      IsScalarTower K (RatFunc K) E ∧ Module.Finite (RatFunc K) E ∧
        algebraMap (RatFunc K) E RatFunc.X =
          algebraMap T E (algebraMap (RatFunc k) T RatFunc.X) := by
  let x : T := algebraMap (RatFunc k) T RatFunc.X
  have hx : Transcendental k x :=
    (transcendental_algebraMap_iff (R := k) (algebraMap (RatFunc k) T).injective).mpr
      RatFunc.transcendental_X
  have hy : Transcendental K (algebraMap T E x) := hd.symm'.transcendental_algebraMap hx
  let : Algebra (RatFunc K) E := TauCeti.ratFuncAlgebraOfTranscendental hy
  let : IsScalarTower K (RatFunc K) E := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hy
  have hX : algebraMap (RatFunc K) E RatFunc.X = algebraMap T E x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hy
  have hc : TauCeti.constantCompositum T K E = ⊤ := by
    apply IntermediateField.toSubfield_inj.mp
    rw [TauCeti.constantCompositum_def, IntermediateField.adjoin_toSubfield, Set.union_comm]
    simpa only [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] using
      congrArg IntermediateField.toSubfield ht
  exact ⟨inferInstance, inferInstance,
    TauCeti.finiteDimensional_ratFunc_of_constantCompositum_eq_top (k := k) hc hX.symm, hX⟩

end ParameterCurve
