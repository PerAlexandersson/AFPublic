/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # A parameter field containing specified algebraic elements -/

public section

namespace ParameterCurve

/-- A finite family algebraic over `k(t)` lies in an intermediate field finite over
the rational function field whose variable maps to `t`. -/
theorem exists_parameter_field {k K : Type} [Field k] [Field K] [Algebra k K]
    (S : Set K) (hS : S.Finite) (t : K) (ht : Transcendental k t)
    (ha : ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin k {t}) a) :
    ∃ T : IntermediateField k K, S ⊆ T ∧ ∃ _ : Algebra (RatFunc k) T,
      IsScalarTower k (RatFunc k) T ∧ Module.Finite (RatFunc k) T ∧
        (algebraMap (RatFunc k) T RatFunc.X : K) = t := by
  let P := IntermediateField.adjoin k {t}
  let B := IntermediateField.adjoin P S
  let T := B.restrictScalars k
  let : Finite S := hS.to_subtype
  let : Module.Finite P T := by
    change FiniteDimensional P B
    exact IntermediateField.finiteDimensional_adjoin fun a h ↦ (ha a h).isIntegral
  let e : RatFunc k ≃ₐ[k] P := RatFunc.algEquivOfTranscendental t ht
  let ρ := (IsScalarTower.toAlgHom k P T).comp e.toAlgHom
  let : Algebra (RatFunc k) T := ρ.toRingHom.toAlgebra
  refine ⟨T, IntermediateField.subset_adjoin P S, inferInstance, IsScalarTower.of_algHom ρ,
    ?_, ?_⟩
  · refine Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl T) ?_
    apply RingHom.ext
    intro z
    change algebraMap P T (e (e.symm z)) = algebraMap P T z
    rw [e.apply_symm_apply]
  · change ((e RatFunc.X : P) : K) = t
    exact RatFunc.algEquivOfTranscendental_X t ht

end ParameterCurve
