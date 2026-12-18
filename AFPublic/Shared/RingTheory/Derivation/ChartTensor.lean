/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import AFPublic.Shared.RingTheory.Derivation.ChartModel

import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Tensor products of linearly disjoint chart algebras -/

public section

open scoped TensorProduct

namespace Derivation.LineFrame

/-- Linear disjointness identifies a curve chart with the tensor product of its two
generating algebras. -/
theorem chart_tensor_tmul {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (L : Subalgebra k F)
    (U : Subalgebra k E) (T : IntermediateField k E) (hd : T.LinearDisjoint F)
    (hu : U ≤ T.toSubalgebra) :
    letI := chartAlgebra L U.toSubring
    ∃ e : (L ⊗[k] U) ≃ₐ[L] chart L U.toSubring,
      ∀ (a : L) (u : U), (e (a ⊗ₜ[k] u) : E) = algebraMap F E (a : F) * (u : E) := by
  let C := chart L U.toSubring
  let : Algebra L C := chartAlgebra L U.toSubring
  let g := IsScalarTower.toAlgHom k F E
  let f : L →ₐ[k] E := g.comp L.val
  let p : (L ⊗[k] U) →ₐ[k] E := Algebra.TensorProduct.productMap f U.val
  have hinj : Function.Injective p := by
    let b := Module.Basis.ofVectorSpace k U
    let i : U →ₗ[k] T := (Subalgebra.inclusion hu).toLinearMap
    have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext (congrArg (fun x : T ↦ (x : E)) h)
    have hb := hd.linearIndependent_left
      (b.linearIndependent.map' i (LinearMap.ker_eq_bot.mpr hi))
    have h : Function.Injective (U.val.toLinearMap.liftBaseChange L) :=
      (LinearMap.liftBaseChange_injective_iff U.val.toLinearMap b).mpr (hb.restrict_scalars' L)
    have he : p.toLinearMap = (U.val.toLinearMap.liftBaseChange L).restrictScalars k := by
      ext a u
      exact (Algebra.smul_def a (u : E)).symm
    change Function.Injective p.toLinearMap
    rwa [he]
  have hmem (x : L ⊗[k] U) : p x ∈ C := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      change algebraMap F E a.val * b.val ∈ C
      exact C.mul_mem (Subring.subset_closure (Or.inl ⟨a.val, a.property, rfl⟩))
        (Subring.subset_closure (Or.inr b.property))
    | add a b ha hb => rw [map_add]; exact C.add_mem ha hb
  have hleft (a : L) : p (a ⊗ₜ[k] (1 : U)) = algebraMap F E a.val :=
    Algebra.TensorProduct.productMap_left_apply f U.val a
  have hrange : C ≤ p.range.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, ha, rfl⟩ | hb)
    · exact ⟨(⟨a, ha⟩ : L) ⊗ₜ[k] (1 : U), hleft ⟨a, ha⟩⟩
    · exact ⟨(1 : L) ⊗ₜ[k] (⟨_, hb⟩ : U),
        Algebra.TensorProduct.productMap_right_apply f U.val ⟨_, hb⟩⟩
  let ψ : (L ⊗[k] U) →ₐ[L] C :=
    { toRingHom := p.toRingHom.codRestrict C hmem
      commutes' := fun a ↦ Subtype.ext (hleft a) }
  refine ⟨AlgEquiv.ofBijective ψ ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩, fun a u ↦ ?_⟩
  · exact hinj (congrArg Subtype.val h)
  · obtain ⟨x, hx⟩ := hrange z.property
    exact ⟨x, Subtype.ext hx⟩
  · change p (a ⊗ₜ[k] u) = _
    exact Algebra.TensorProduct.productMap_apply_tmul f U.val a u

/-- The tensor product of the coefficient algebra and the constant chart is the enlarged chart. -/
theorem chart_tensor {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (L : Subalgebra k F)
    (U : Subalgebra k E) (T : IntermediateField k E) (hd : T.LinearDisjoint F)
    (hu : U ≤ T.toSubalgebra) :
    letI := chartAlgebra L U.toSubring; Nonempty ((L ⊗[k] U) ≃ₐ[L] chart L U.toSubring) := by
  obtain ⟨e, _⟩ := chart_tensor_tmul L U T hd hu
  exact ⟨e⟩

end Derivation.LineFrame
