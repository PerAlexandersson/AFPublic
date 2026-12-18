/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartTensor

import Mathlib.RingTheory.TensorProduct.Maps

/-! # Evaluation of coefficients on a curve chart -/

public section

open scoped TensorProduct

namespace Derivation.LineFrame

/-- Evaluating the coefficient algebra induces an evaluation on the enlarged chart, which
acts on each finite expansion by evaluating its coefficients. -/
theorem chart_evaluation {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (L : Subalgebra k F)
    (U : Subalgebra k E) (T : IntermediateField k E) (hd : T.LinearDisjoint F)
    (hu : U ≤ T.toSubalgebra) (y : L →ₐ[k] k) :
    ∃ f : chart L U.toSubring →+* E,
      ∀ (I : Type) [Fintype I] (a : I → L) (v : I → U.toSubring) (z : chart L U.toSubring),
        (z : E) = (∑ i, algebraMap F E (a i : F) * (v i : E)) →
        f z = ∑ i, algebraMap k E (y (a i)) * (v i : E) := by
  let : Algebra L (chart L U.toSubring) := chartAlgebra L U.toSubring
  obtain ⟨e, he⟩ := chart_tensor_tmul L U T hd hu
  let ψ : (L ⊗[k] U) →ₐ[k] E :=
    Algebra.TensorProduct.productMap ((Algebra.ofId k E).comp y) U.val
  refine ⟨ψ.toRingHom.comp e.symm.toRingEquiv.toRingHom, ?_⟩
  intro I _ a v z hz
  let u (i : I) : U := ⟨(v i : E), (v i).property⟩
  let b : L ⊗[k] U := ∑ i, a i ⊗ₜ[k] u i
  have hb : e b = z := by
    apply Subtype.ext
    change (chart L U.toSubring).subtype (e b) = (z : E)
    unfold b
    rw [map_sum, map_sum, hz]
    exact Finset.sum_congr rfl fun i _ ↦ he (a i) (u i)
  have hez : e.symm z = b := by rw [← hb, e.symm_apply_apply]
  change ψ (e.symm z) = _
  rw [hez]
  unfold b
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    Algebra.TensorProduct.productMap_apply_tmul _ _ (a i) (u i)

end Derivation.LineFrame
