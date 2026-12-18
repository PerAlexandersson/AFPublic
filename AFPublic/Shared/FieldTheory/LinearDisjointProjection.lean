/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Extending linear functionals across linearly disjoint fields -/

public section

namespace IntermediateField.LinearDisjoint

open scoped TensorProduct

/-- Extend a linear map on the smaller field to a map linear over the new scalars. -/
theorem extend_linearMap {k F E V : Type} [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] {T : IntermediateField k E}
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
    (hd : T.LinearDisjoint F) (q : E →ₗ[k] V) :
    ∃ p : E →ₗ[F] V, ∀ w ∈ T, p w = q w := by
  let v := T.val.toLinearMap
  let b := Module.Basis.ofVectorSpace k T
  have hi : Function.Injective (v.liftBaseChange F) :=
    (LinearMap.liftBaseChange_injective_iff v b).mpr (hd.linearIndependent_left b.linearIndependent)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨((q.comp v).liftBaseChange F).comp r, fun w hw ↦ ?_⟩
  let u : T := ⟨w, hw⟩
  have h := LinearMap.congr_fun hr ((1 : F) ⊗ₜ[k] u)
  rw [LinearMap.comp_apply, LinearMap.liftBaseChange_one_tmul, LinearMap.id_apply] at h
  change (q.comp v).liftBaseChange F (r (v u)) = _
  rw [h, LinearMap.liftBaseChange_one_tmul]
  rfl

/-- A functional on the ground-field vector space prescribes an extension-field functional
on a linearly disjoint field. -/
theorem extend_projection {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] {T : IntermediateField k E}
    (hd : T.LinearDisjoint F) (q : E →ₗ[k] k) :
    ∃ p : E →ₗ[F] F, ∀ w ∈ T, p w = algebraMap k F (q w) := by
  exact hd.extend_linearMap ((Algebra.linearMap k F).comp q)

end IntermediateField.LinearDisjoint
