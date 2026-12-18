/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleBlockCoordinates
import AFPublic.Shared.LinearAlgebra.Matrix.BlockRankNormalization
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLinearization

/-! # Split the actual full differential in the chosen source frames -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} (D : TestDecomposition p) {K : Type*} [Field K]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The arbitrary frozen full-source frames give exactly the direct sum of the tests. -/
theorem splitDifferential_block
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (B : CoordRep K p.quiver.Vertex p.target) :
    (LinearMap.toMatrix' (matrixDifferential p.source p.target K
      (fun i j a r s ↦ D.splitSourceEntry A ⟨⟨i, j, a⟩, r, s⟩)
      (fun i j a r s ↦ arrowCoords p.target p.target K B ⟨⟨i, j, a⟩, r, s⟩))).submatrix
        D.sourceArrowBlockIndex D.sourceVertexBlockIndex =
      Matrix.blockDiagonal' (fun j ↦ diffMatrix (A j) B) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_submatrix]
  apply LinearMap.ext
  intro f
  funext row
  rcases row with ⟨i, ⟨⟨v, w, a⟩, r, s⟩⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply,
    Matrix.toLin'_toMatrix', Matrix.toLin'_apply, Matrix.blockDiagonal'_mulVec_apply]
  rw [diffMatrix, coordinateDifferential_eq, LinearMap.toMatrix'_mulVec]
  simp only [sourceArrowBlockIndex, Equiv.coe_fn_mk, matrixDifferential,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.funLeft_apply]
  rw [← (D.sourceBlockIndex w).sum_comp (fun j ↦
    f (D.sourceVertexBlockIndex.symm ⟨w, r, j⟩) *
      D.splitSourceEntry A ⟨⟨v, w, a⟩, j, D.sourceBlockIndex v ⟨i, s⟩⟩)]
  simp only [Fintype.sum_sigma, D.splitSourceEntry_block]
  rw [Fintype.sum_eq_single i]
  · simp [sourceVertexBlockIndex_symm_apply, Matrix.blockDiagonal'_apply_eq, arrowCoords]
  · intro j hj
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hj, mul_zero, Finset.sum_const_zero]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Square indexing only changes the constant column enumeration, test by test. -/
theorem cycleSplitDifferential_block
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (B : CoordRep K p.quiver.Vertex p.target) :
    (D.cycleSplitDifferential A B).submatrix
        D.sourceArrowBlockIndex D.sourceColumnBlockIndex =
      Matrix.blockDiagonal' (fun j ↦ (diffMatrix (A j) B).submatrix id (D.test j).indexing) := by
  calc
    _ = (Matrix.blockDiagonal' (fun j ↦ diffMatrix (A j) B)).submatrix id
        (Equiv.sigmaCongrRight (fun j ↦ (D.test j).indexing)) := by
      rw [← D.splitDifferential_block A B]
      ext a b
      simp [cycleSplitDifferential, sourceColumnBlockIndex]
    _ = _ := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hij : i = j
      · subst j
        simp [Matrix.blockDiagonal'_apply_eq]
      · simp [Matrix.blockDiagonal'_apply_ne, hij]

end StretchedLRFiniteness.Skeleton.TestDecomposition
