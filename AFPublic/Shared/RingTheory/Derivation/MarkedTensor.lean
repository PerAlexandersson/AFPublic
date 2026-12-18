/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import AFPublic.Shared.RingTheory.Derivation.MixedKernel

import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Derivation.BaseChange

/-! # Evaluation and differentiation in the parameter tensor product -/

public section

open scoped TensorProduct

namespace ParameterCurve

/-- The parameter tensor product admits evaluation at the marked embedding and a derivation
extending the given tangent direction on the parameter field. -/
theorem marked_tensor {k K F : Type} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
    (T : IntermediateField k K) (Y : Derivation ℤ K K) (hy : Y ∈ Derivation.relative k K)
    (hT : ∀ a ∈ T, Y a ∈ T) :
    ∃ (r : (F ⊗[k] T) →ₐ[F] F) (D : Derivation F (F ⊗[k] T) (F ⊗[k] T)),
      ∀ a : T, r (1 ⊗ₜ[k] a) = algebraMap K F (a : K) ∧
        D (1 ⊗ₜ[k] a) = 1 ⊗ₜ[k] (⟨Y a, hT a a.property⟩ : T) := by
  let e : T →ₐ[k] F := (IsScalarTower.toAlgHom k K F).comp T.val
  let r : (F ⊗[k] T) →ₐ[F] F := Algebra.TensorProduct.productLeftAlgHom (AlgHom.id F F) e
  let δ : Derivation k T T :=
    { toLinearMap :=
        { toFun := fun a ↦ ⟨Y a, hT a a.property⟩
          map_add' := fun a b ↦ Subtype.ext (Y.map_add (a : K) (b : K))
          map_smul' := fun c a ↦ Subtype.ext (by
            change Y (↑(c • a : T)) = ↑(c • (⟨Y a, hT a a.property⟩ : T) : T)
            rw [IntermediateField.coe_smul, IntermediateField.coe_smul,
              Algebra.smul_def c (a : K), Algebra.smul_def c (Y a)]
            simpa only [smul_eq_mul, (Derivation.mem_relative Y).mp hy c, mul_zero, add_zero]
              using Y.leibniz (algebraMap k K c) (a : K)) }
      map_one_eq_zero' := Subtype.ext Y.map_one_eq_zero
      leibniz' := fun a b ↦ Subtype.ext (Y.leibniz (a : K) (b : K)) }
  refine ⟨r, δ.baseChange F, fun a ↦ ⟨?_, Derivation.baseChange_tmul δ (1 : F) a⟩⟩
  change (1 : F) * algebraMap K F (a : K) = algebraMap K F (a : K)
  exact one_mul _

end ParameterCurve
