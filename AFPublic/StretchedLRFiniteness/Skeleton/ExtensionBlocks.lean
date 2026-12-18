/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains

/-! # Blocks of the Hom differential for a source extension -/

public section

noncomputable section

namespace Quiver.RepSpace

open scoped Matrix

variable {k Q : Type} [Field k] [Quiver.{0} Q] [Fintype Q] {d e b : Q → ℕ}

private theorem extensionMatrix_mulVec_apply
    (ξ : ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k))
    (f : VIdx e b → k) (a : AIdx d b) :
    (extensionMatrix ξ *ᵥ f) a =
      -∑ j : Fin (e a.1.2.1),
        f ⟨a.1.2.1, a.2.1, j⟩ * LinearMap.toMatrix' (ξ a.1.1 a.1.2.1 a.1.2.2) j a.2.2 := by
  classical
  rw [extensionMatrix, LinearMap.toMatrix'_mulVec]
  change LinearMap.toMatrix' (-((vertexCoords e b k).symm f a.1.2.1).comp
    (ξ a.1.1 a.1.2.1 a.1.2.2)) a.2.1 a.2.2 = _
  simp only [map_neg, LinearMap.toMatrix'_comp, vertexCoords,
    LinearEquiv.symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.toMatrix'_toLin', Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The source extension has an off-diagonal block given by its extension cochain. -/
theorem exists_extension_blocks
    (U : CoordRep k Q d) (V : CoordRep k Q e) (B : CoordRep k Q b)
    (ξ : ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k)) :
    ∃ W : CoordRep k Q (d + e),
      (diffMatrix W B).submatrix (arrowSumLeftEquiv d e b).symm (vertexSumLeftEquiv d e b).symm =
        Matrix.fromBlocks (diffMatrix U B) (extensionMatrix ξ) 0 (diffMatrix V B) := by
  classical
  let W : CoordRep k Q (fun i ↦ d i + e i) := fun i j a ↦
    Matrix.toLin' (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (LinearMap.toMatrix' (U i j a)) 0
        (LinearMap.toMatrix' (ξ i j a)) (LinearMap.toMatrix' (V i j a))))
  refine ⟨W, ?_⟩
  change (diffMatrix (d := fun i ↦ d i + e i) W B).submatrix
    (arrowSumLeftEquiv d e b).symm (vertexSumLeftEquiv d e b).symm = _
  apply Matrix.toLin'.injective
  erw [Matrix.toLin'_submatrix]
  apply LinearMap.ext
  intro f
  funext a
  rcases a with (⟨⟨i, j, a⟩, r, s⟩ | ⟨⟨i, j, a⟩, r, s⟩) <;>
    simp only [diffMatrix, coordinateDifferential_eq, Matrix.toLin'_toMatrix',
      LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, Equiv.symm_symm,
      arrowSumLeftEquiv_symm_inl, arrowSumLeftEquiv_symm_inr] <;>
    simp only [matrixDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      W, LinearMap.toMatrix'_toLin'] <;>
    simp [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec, LinearMap.toMatrix'_mulVec,
      extensionMatrix_mulVec_apply, Fin.sum_univ_add, Function.comp_def, Matrix.reindex_apply,
      sub_add_eq_sub_sub, ← sub_eq_add_neg]

end Quiver.RepSpace
