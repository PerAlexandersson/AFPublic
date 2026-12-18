/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Unramified.Dedekind
import AFPublic.Shared.RingTheory.DedekindTransport

/-! # Scalar extension of one-variable function fields -/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

private theorem isDedekindDomain_tensor_ratFunc (k K : Type) [Field k] [Field K]
    [Algebra k K] : IsDedekindDomain (RatFunc k ⊗[k] K) := by
  let P := Polynomial k
  let U := P ⊗[k] K
  let F := RatFunc k
  let B := F ⊗[P] U
  let e₀ : Polynomial K ≃+* U :=
    ((polyEquivTensor k K).trans (Algebra.TensorProduct.comm k K P)).toRingEquiv
  let : IsDedekindDomain U := e₀.dedekindDomain
  let M := Algebra.algebraMapSubmonoid U (nonZeroDivisors P)
  have hinj : Function.Injective (algebraMap P U) :=
    includeLeft_injective (S := P) (algebraMap k K).injective
  have hM : M ≤ nonZeroDivisors U := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦
      nonZeroDivisors.ne_zero hp (hinj (h.trans (map_zero _).symm))
  let : Algebra U B := rightAlgebra
  let : IsLocalization M B := IsLocalization.tensorRight F (nonZeroDivisors P)
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  let : IsDedekindDomain B := IsLocalization.isDedekindDomain U hM B
  exact (cancelBaseChange k P F F K).toRingEquiv.dedekindDomain

/-- A domain obtained by extending the constants of a characteristic-zero function field
finite over a rational function field is Dedekind. -/
theorem isDedekindDomain_of_functionField (k T K : Type) [Field k] [CharZero k] [Field T]
    [Algebra k T] [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
    [Module.Finite (RatFunc k) T] [Field K] [Algebra k K] [IsDomain (T ⊗[k] K)] :
    IsDedekindDomain (T ⊗[k] K) := by
  let F := RatFunc k
  let B := F ⊗[k] K
  let C := B ⊗[F] T
  let : IsDedekindDomain B := isDedekindDomain_tensor_ratFunc k K
  let : FormallyUnramified F T := FormallyUnramified.of_isSeparable F T
  let e : C ≃+* (T ⊗[k] K) :=
    ((Algebra.TensorProduct.comm F B T).trans (cancelBaseChange k F F T K)).toRingEquiv
  let : IsDomain C := e.isDomain_iff.mpr inferInstance
  let : IsDedekindDomain C := IsDedekindDomain.of_formallyUnramified B C
  exact e.dedekindDomain

end Algebra.TensorProduct
