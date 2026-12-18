/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.CharP.Algebra
import AFPublic.Shared.RingTheory.Derivation.ChartBound
import AFPublic.Shared.RingTheory.Derivation.ParameterDirections
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.RingTheory.Derivation.Algebraic

/-! # Derivations on a parameter field inside a larger constant extension -/

public section

namespace ParameterCurve

/-- A derivation fixing the larger field of constants and differentiating the parameter
with value one preserves the original one-variable function field. -/
theorem constant_velocity {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E] [CharZero K]
    (T : IntermediateField K E) [Algebra (RatFunc K) T] [IsScalarTower K (RatFunc K) T]
    [Module.Finite (RatFunc K) T] (t : T) (ht : Transcendental K t)
    (δ : Derivation F E E) (hd : δ (t : E) = 1) : ∀ x ∈ T, δ x ∈ T := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have htE : Transcendental K (t : E) :=
    fun h ↦ ht ((isAlgebraic_algHom_iff T.val T.val.injective).mp h)
  obtain ⟨Y, hY, hYt, hYT⟩ := Derivation.parameter_tangent T t.property htE
  let D := δ.restrictScalars ℤ - Y
  have hD : D ∈ Derivation.relative K E := by
    refine (Derivation.relative K E).sub_mem ((Derivation.mem_relative _).mpr ?_) hY
    intro a
    change δ (algebraMap K E a) = 0
    rw [IsScalarTower.algebraMap_apply K F E, δ.map_algebraMap]
  have hDt : D (t : E) = 0 := by
    change δ (t : E) - Y (t : E) = 0
    rw [hd, hYt, sub_self]
  let J := IntermediateField.adjoin K ({t} : Set T)
  let C := J.map T.val
  have hC : C = IntermediateField.adjoin K ({T.val t} : Set E) := by
    change (IntermediateField.adjoin K ({t} : Set T)).map T.val = _
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  have hzero (z : E) (hz : z ∈ C) : D z = 0 := by
    apply Derivation.apply_eq_zero_of_mem_adjoin (x := fun _ : Unit ↦ (t : E)) hD (fun _ ↦ hDt)
    rw [Set.range_const]
    rw [hC] at hz
    exact hz
  have hT : TauCeti.IsFunctionField K T := (TauCeti.IsFunctionField.ratFunc K).finite_extension
  let : Module.Finite J T := hT.finiteDimensional_adjoin ht
  let g : J ≃+* C := (J.equivMap T.val).toRingEquiv
  have hg : (algebraMap C E).comp g.toRingHom = T.val.toRingHom.comp (algebraMap J T) :=
    RingHom.ext fun _ ↦ rfl
  intro x hx
  have hxalg : IsAlgebraic C x :=
    (IsAlgebraic.of_finite (R := J) (⟨x, hx⟩ : T)).ringHom_of_comp_eq
      g.toRingHom T.val.toRingHom g.injective hg
  have hDx : D x = 0 := D.apply_eq_zero_of_isAlgebraic
    (B := C.toSubalgebra.restrictScalars ℤ) hzero hxalg
  have he : δ x = Y x := sub_eq_zero.mp hDx
  rw [he]
  exact hYT x hx

end ParameterCurve
