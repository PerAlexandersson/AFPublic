/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Basic
import AFPublic.Shared.FieldTheory.FiniteConstants
import AFPublic.Shared.FieldTheory.MarkedEquivalence
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic

/-! # Choosing the embedding of a ground field with prescribed generic coordinates -/

public section

open MvPolynomial Cardinal

namespace IsAlgClosed

/-- Two independent finite tuples can be matched by an isomorphism of uncountable
algebraically closed fields of equal cardinality and characteristic zero. -/
theorem exists_equiv_of_independent {K L I : Type} [Field K] [Field L] [IsAlgClosed K]
    [IsAlgClosed L] [CharZero K] [CharZero L] [Finite I]
    (hK : ℵ₀ < #K) (hKL : #K = #L) {x : I → K} {y : I → L}
    (hx : AlgebraicIndependent ℚ x) (hy : AlgebraicIndependent ℚ y) :
    ∃ e : K ≃+* L, ∀ i, e (x i) = y i := by
  let R := MvPolynomial I ℚ
  let toCoeff (p : MvPolynomial I ℚ) : (I →₀ ℕ) →₀ ℚ :=
    ⟨p.support, p.coeff, fun _ ↦ mem_support_iff⟩
  let _ : Countable R := Function.Injective.countable (f := toCoeff) fun _ _ he ↦
    MvPolynomial.ext _ _ fun i ↦ DFunLike.congr_fun he i
  let _ : Algebra R K := (aeval (R := ℚ) x).toRingHom.toAlgebra
  let _ : Algebra R L := (aeval (R := ℚ) y).toRingHom.toAlgebra
  let _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraicIndependent_iff_injective_aeval.mp hx)
  let _ : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraicIndependent_iff_injective_aeval.mp hy)
  obtain ⟨e, he⟩ := exists_equiv_of_countable_base (R := R) hK hKL
  refine ⟨e, fun i ↦ ?_⟩
  have hi : e (aeval (R := ℚ) x (X i)) = aeval (R := ℚ) y (X i) := he (X i)
  rwa [aeval_X, aeval_X] at hi

/-- We can regard the large closed field as an algebraic closure of the ground
field, with the marked parameters sent to the prescribed tuple. -/
theorem exists_marked_closure {k C I : Type} [Field k] [CharZero k] [Field C] [CharZero C]
    [IsAlgClosed C] [Finite I] (hC : ℵ₀ < #C) (hk : #k = #C)
    {x : I → k} {y : I → C} (hx : AlgebraicIndependent ℚ x) (hy : AlgebraicIndependent ℚ y) :
    ∃ _ : Algebra k C, IsAlgClosure k C ∧ ∀ i, algebraMap k C (x i) = y i := by
  let K := AlgebraicClosure k
  have he : #K = #C := (AlgebraicClosure.cardinal_eq_base k).trans hk
  have hx' : AlgebraicIndependent ℚ (algebraMap k K ∘ x) :=
    hx.map' (f := IsScalarTower.toAlgHom ℚ k K) (algebraMap k K).injective
  obtain ⟨e, hem⟩ := exists_equiv_of_independent (he.symm ▸ hC) he hx' hy
  let _ : Algebra k C := (e.toRingHom.comp (algebraMap k K)).toAlgebra
  let f : K ≃ₐ[k] C := { e with commutes' := fun _ ↦ rfl }
  exact ⟨inferInstance, ⟨inferInstance, f.isAlgebraic⟩, hem⟩

end IsAlgClosed
