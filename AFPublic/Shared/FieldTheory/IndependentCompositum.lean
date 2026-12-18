/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.LinearDisjoint
import TauCeti.RingTheory.TensorProduct.FractionRing
import TauCeti.RingTheory.TensorProduct.IsDomain

/-! # A linearly disjoint compositum over algebraically closed constants -/

public section

open scoped TensorProduct

namespace ParameterCurve

/-- The fraction field of the tensor product contains linearly disjoint copies of the input
fields, and their images generate the fraction field. -/
theorem exists_compositum (k F T : Type) [Field k] [IsAlgClosed k] [Field F] [Field T]
    [Algebra k F] [Algebra k T] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra F E) (_ : Algebra T E)
      (_ : IsScalarTower k F E) (_ : IsScalarTower k T E),
      (IsScalarTower.toAlgHom k T E).fieldRange.LinearDisjoint F ∧
        IntermediateField.adjoin F (Set.range (algebraMap T E)) = ⊤ := by
  let B := F ⊗[k] T
  let : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let : IsScalarTower k T B := Algebra.TensorProduct.right_isScalarTower
  let E := FractionRing B
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_⟩
  · exact TauCeti.linearDisjoint_of_isFractionRing_tensorProduct
      (k := k) (F := F) (K := T) (Q := E)
  · exact TauCeti.adjoin_range_right_eq_top_of_isFractionRing_tensorProduct (k := k)

end ParameterCurve
