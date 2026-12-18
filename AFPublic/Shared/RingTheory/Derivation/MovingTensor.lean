/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The moving factor in a tensor product of fields -/

public section

open scoped TensorProduct

namespace ParameterCurve

private theorem product_injective {k A B S : Type} [Field k] [Field A] [Field B] [Field S]
    [Algebra k A] [Algebra k B] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    (g : B →ₐ[k] S) (h : g.fieldRange.LinearDisjoint A) :
    Function.Injective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A S) g) := by
  let f := IsScalarTower.toAlgHom k A S
  let p := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A S) g
  let e : (A ⊗[k] B) ≃ₐ[k] (f.range ⊗[k] g.range) := Algebra.TensorProduct.congr
    (AlgEquiv.ofInjective f f.injective) (AlgEquiv.ofInjective g g.injective)
  have hp : p.restrictScalars k = (f.range.mulMap g.range).comp e.toAlgHom := by
    refine Algebra.TensorProduct.ext' fun a b ↦ ?_
    change f a * g b = (f.range.mulMap g.range) (e (a ⊗ₜ[k] b))
    simp only [e, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      Subalgebra.mulMap_tmul, AlgEquiv.coe_toAlgHom, AlgEquiv.ofInjective_apply]
  change Function.Injective (p.restrictScalars k)
  rw [hp]
  exact (show g.range.LinearDisjoint f.range from h).symm.injective.comp e.injective

/-- The moving field embeds into the ambient compositum independently of the fixed field. -/
theorem moving_tensor {k K T C F E : Type} [Field k] [Field K] [Field T] [Field C] [Field F]
    [Field E] [Algebra k T] [Algebra k K] [Algebra k C] [Algebra K C] [Algebra T C]
    [IsScalarTower k T C] [IsScalarTower k K C] [Algebra K F] [Algebra k F]
    [IsScalarTower k K F] [Algebra K E] [Algebra C E] [Algebra F E]
    [IsScalarTower K C E] [IsScalarTower K F E]
    (hd : (IsScalarTower.toAlgHom k T C).fieldRange.LinearDisjoint K)
    (he : (IsScalarTower.toAlgHom K C E).fieldRange.LinearDisjoint F) :
    ∃ j : (F ⊗[k] T) →ₐ[F] E, Function.Injective j ∧
      ∀ t : T, j (1 ⊗ₜ[k] t) = algebraMap C E (algebraMap T C t) := by
  let p := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K C)
    (IsScalarTower.toAlgHom k T C)
  let q := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F E)
    (IsScalarTower.toAlgHom K C E)
  let m : (F ⊗[K] (K ⊗[k] T)) →ₐ[F] (F ⊗[K] C) := Algebra.TensorProduct.lTensor F p
  have hm : Function.Injective m :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) p.toLinearMap
      (product_injective _ hd)
  let e := (Algebra.TensorProduct.cancelBaseChange k K F F T).symm
  refine ⟨q.comp (m.comp e.toAlgHom), (product_injective _ he).comp (hm.comp e.injective), ?_⟩
  intro t
  change q (m (e (1 ⊗ₜ[k] t))) = _
  rw [show e ((1 : F) ⊗ₜ[k] t) = (1 : F) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] t) from
    Algebra.TensorProduct.cancelBaseChange_symm_tmul k K F F T 1 t]
  change algebraMap F E 1 * algebraMap C E (algebraMap K C 1 * algebraMap T C t) = _
  simp only [map_one, one_mul]

end ParameterCurve
