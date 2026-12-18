/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.LinearDisjoint
public import AFPublic.Shared.RingTheory.Derivation.ChartModel

import Mathlib.RingTheory.TensorProduct.Maps
import AFPublic.Shared.RingTheory.Derivation.ChartTensor
import AFPublic.Shared.RingTheory.Derivation.CommutingSquareZeroJets

/-! # Extending curve jets to a chart over a larger coefficient field -/

public section

open scoped TensorProduct

namespace ParameterCurve

open Derivation.LineFrame

/-- A jet at a point of the constant curve extends to the enlarged chart by fixing
the coefficients in the larger field. -/
theorem chart_jet {K R E : Type} [Field K] [Field R] [Field E]
    [Algebra K R] [Algebra R E] [Algebra K E] [IsScalarTower K R E]
    (T : IntermediateField K E) (hd : T.LinearDisjoint R) (U : Subalgebra K E)
    (hu : U ≤ T.toSubalgebra) (p : U →ₐ[K] DualNumber K) :
    let C := chart (⊤ : Subalgebra K R) U.toSubring
    ∃ J : C →+* DualNumber R,
      (∀ (a : R) (z : C), (z : E) = algebraMap R E a → J z = ⟨a, 0⟩) ∧
      (∀ (u : U) (z : C), (z : E) = (u : E) →
        J z = ⟨algebraMap K R (p u).fst, algebraMap K R (p u).snd⟩) := by
  let L : Subalgebra K R := ⊤
  let C := chart L U.toSubring
  let : Algebra L C := chartAlgebra L U.toSubring
  obtain ⟨e, he⟩ := chart_tensor_tmul L U T hd hu
  let f : L →ₐ[K] DualNumber R := (TrivSqZeroExt.inlAlgHom K R R).comp L.val
  let g : U →ₐ[K] DualNumber R := (SquareZeroJet.coefficientMap (Algebra.ofId K R)).comp p
  let ψ := Algebra.TensorProduct.productMap f g
  refine ⟨ψ.toRingHom.comp e.symm.toRingEquiv.toRingHom, ?_, ?_⟩
  · intro a z hz
    let b : L := ⟨a, Algebra.mem_top⟩
    have hb : e (b ⊗ₜ[K] (1 : U)) = z := by
      apply Subtype.ext
      rw [he, U.coe_one, mul_one, hz]
    change ψ (e.symm z) = _
    rw [← hb, e.symm_apply_apply]
    exact Algebra.TensorProduct.productMap_left_apply f g b
  · intro u z hz
    have hb : e ((1 : L) ⊗ₜ[K] u) = z := by
      apply Subtype.ext
      rw [he, L.coe_one, map_one, one_mul, hz]
    change ψ (e.symm z) = _
    rw [← hb, e.symm_apply_apply]
    exact Algebra.TensorProduct.productMap_right_apply f g u

end ParameterCurve
