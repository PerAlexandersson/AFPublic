/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.DifferentialPlace

/-! # The place of a trivial field extension -/

public section

namespace DifferentialPlace

/-- A surjective field embedding has a differential place given by its inverse. -/
theorem of_surjective {L K : Type} [Field L] [Field K] [Algebra L K]
    (h : Function.Surjective (algebraMap L K)) : Nonempty (DifferentialPlace L K) := by
  let e : L ≃ₐ[L] K :=
    AlgEquiv.ofBijective (Algebra.ofId L K) ⟨(algebraMap L K).injective, h⟩
  let S : Subalgebra L K := ⊤
  refine ⟨⟨S, e.symm.toAlgHom.comp S.val, fun x ↦ Or.inl (Set.mem_univ x),
    fun _ _ ↦ Set.mem_univ _, ?_⟩⟩
  intro X
  let Y : Derivation ℤ K K :=
    { toLinearMap :=
        { toFun := fun a ↦ e (X (e.symm a))
          map_add' := fun _ _ ↦ by simp only [map_add]
          map_smul' := fun _ _ ↦ by simp only [map_zsmul, RingHom.id_apply] }
      map_one_eq_zero' := by
        change e (X (e.symm 1)) = 0
        simp only [map_one, X.map_one_eq_zero, map_zero]
      leibniz' := fun a b ↦ by
        change e (X (e.symm (a * b))) = a * e (X (e.symm b)) + b * e (X (e.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply] }
  refine ⟨Y, ?_, ?_⟩
  · intro a
    change e (X (e.symm (e a))) = e (X a)
    rw [AlgEquiv.symm_apply_apply]
  · intro a
    refine ⟨⟨Y a.val, Set.mem_univ _⟩, rfl, ?_⟩
    change e.symm (e (X (e.symm a.val))) = X (e.symm a.val)
    exact e.symm_apply_apply _

end DifferentialPlace
