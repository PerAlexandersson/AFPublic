/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.Normal.Basic

/-! # The automorphism action on field embeddings -/

public section

namespace IsGalois

variable (F L N : Type) [Field F] [Field L] [Field N] [Algebra F L] [Algebra F N]

/-- Automorphisms of the target permute field embeddings by postcomposition. -/
@[expose] def embeddingPerm : Gal(N/F) →* Equiv.Perm (L →ₐ[F] N) where
  toFun g :=
    { toFun := fun x ↦ g.toAlgHom.comp x
      invFun := fun x ↦ g.symm.toAlgHom.comp x
      left_inv := fun x ↦ AlgHom.ext fun a ↦ g.symm_apply_apply (x a)
      right_inv := fun x ↦ AlgHom.ext fun a ↦ g.apply_symm_apply (x a) }
  map_one' := Equiv.ext fun _ ↦ AlgHom.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ AlgHom.ext fun _ ↦ rfl

@[simp]
theorem embeddingPerm_apply (g : Gal(N/F)) (x : L →ₐ[F] N) :
    embeddingPerm F L N g x = g.toAlgHom.comp x := rfl

/-- Normality of the target makes the action on the embeddings transitive. -/
theorem embeddingPerm_transitive [Normal F N] (x y : L →ₐ[F] N) :
    ∃ g : Gal(N/F), embeddingPerm F L N g x = y := by
  let e := x.equivFieldRange.symm.trans y.equivFieldRange
  refine ⟨e.liftNormal N, AlgHom.ext fun a ↦ ?_⟩
  change e.liftNormal N (x a) = y a
  simpa only [e, IntermediateField.algebraMap_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, AlgHom.equivFieldRange_apply_coe] using
    e.liftNormal_commutes N (x.equivFieldRange a)

end IsGalois
