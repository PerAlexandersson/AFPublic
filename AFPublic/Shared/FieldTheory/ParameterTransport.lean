/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Transporting a rational function field action to an embedded copy -/

public section

namespace ParameterCurve

/-- The chosen rational parameter and finiteness persist in the field range of an embedding. -/
theorem transport_parameter {k T E : Type} [Field k] [Field T] [Field E] [Algebra k T]
    [Algebra k E] [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
    [Module.Finite (RatFunc k) T] (f : T →ₐ[k] E) :
    ∃ _ : Algebra (RatFunc k) f.fieldRange,
      IsScalarTower k (RatFunc k) f.fieldRange ∧ Module.Finite (RatFunc k) f.fieldRange ∧
        (algebraMap (RatFunc k) f.fieldRange RatFunc.X : E) =
          f (algebraMap (RatFunc k) T RatFunc.X) := by
  let e := f.equivFieldRange
  let ρ := e.toAlgHom.comp (IsScalarTower.toAlgHom k (RatFunc k) T)
  let : Algebra (RatFunc k) f.fieldRange := ρ.toRingHom.toAlgebra
  let e' : T ≃ₐ[RatFunc k] f.fieldRange := { e.toRingEquiv with commutes' := fun _ ↦ rfl }
  refine ⟨inferInstance, IsScalarTower.of_algHom ρ,
    Module.Finite.of_surjective e'.toLinearMap e'.surjective, ?_⟩
  change (e (algebraMap (RatFunc k) T RatFunc.X) : E) = _
  exact f.equivFieldRange_apply_coe _

end ParameterCurve
