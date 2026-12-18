/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleRelations
public import AFPublic.Shared.RepresentationTheory.Quiver.ExtensionDifferential
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
import Mathlib.Algebra.CharZero.Infinite

/-! # Coordinates of the actual extension cochain differential -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
  {d e b : Q → ℕ}

/-- Matrix of the contravariant extension differential in the existing coordinates. -/
def extensionMatrix (ξ : ArrowMaps k Q (fun i ↦ Fin (d i) → k)
    (fun i ↦ Fin (e i) → k)) : Matrix (AIdx d b) (VIdx e b) k := by
  classical
  exact LinearMap.toMatrix' (((arrowCoords d b k).toLinearMap.comp
    (extensionDifferential ξ)).comp (vertexCoords e b k).symm.toLinearMap)

open scoped Classical in
/-- Explicit entries, including the sign and reversed Hom direction. -/
theorem extensionMatrix_apply (ξ : ArrowMaps k Q (fun i ↦ Fin (d i) → k)
    (fun i ↦ Fin (e i) → k)) (a : AIdx d b) (c : VIdx e b) :
    extensionMatrix ξ a c = -∑ j : Fin (e a.1.2.1),
      (Pi.single c (1 : k) : VIdx e b → k) ⟨a.1.2.1, a.2.1, j⟩ *
        arrowCoords d e k ξ ⟨a.1, j, a.2.2⟩ := by
  classical
  rw [extensionMatrix, LinearMap.toMatrix'_apply]
  change LinearMap.toMatrix' (-((vertexCoords e b k).symm (Pi.single c 1) a.1.2.1).comp
    (ξ a.1.1 a.1.2.1 a.1.2.2)) a.2.1 a.2.2 = _
  simp only [map_neg, LinearMap.toMatrix'_comp, vertexCoords,
    LinearEquiv.symm_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.toMatrix'_toLin', Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply,
    arrowCoords]

open scoped Classical in
/-- The finite standard raw-cochain basis gives the frozen indicator-matrix formula. -/
theorem extensionMatrix_standard (ξ : AIdx d e) (a : AIdx d b) (c : VIdx e b) :
    extensionMatrix ((arrowCoords d e k).symm (Pi.single ξ 1)) a c =
      -∑ j : Fin (e a.1.2.1),
        if ξ = ⟨a.1, j, a.2.2⟩ ∧ c = ⟨a.1.2.1, a.2.1, j⟩ then 1 else 0 := by
  classical
  rw [extensionMatrix_apply, LinearEquiv.apply_symm_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

end Quiver.RepSpace

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver.RepSpace

variable {p : Pair} (D : TestDecomposition p)

open scoped Classical in
/-- The raw polynomial extension matrix is the actual standard-cochain matrix over
every specialization field. There are no rational representatives to specialize. -/
theorem map_rawExtensionMatrix {L : Type*} [Field L] (t u : Fin D.count)
    (φ : MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetFunctionField p.target) →+* L)
    (ξ : AIdx (D.dimension t) (D.dimension u)) :
    (D.rawExtensionMatrix t u ξ).map φ =
      (extensionMatrix ((arrowCoords (D.dimension t) (D.dimension u) L).symm
        (Pi.single ξ 1))).submatrix id (D.test u).indexing := by
  classical
  ext a c
  simp only [Matrix.map_apply, rawExtensionMatrix, map_neg, map_sum,
    Matrix.submatrix_apply, id_eq, extensionMatrix_standard]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Specialization of a raw residue polynomial is the entry of the actual adjugate
product with the actual standard-cochain differential. -/
theorem map_rawResiduePolynomial {L : Type*} [Field L] (t u : Fin D.count)
    (φ : MvPolynomial (RepVar (D.dimension t) ⊕ RepVar (D.dimension u))
      (TargetFunctionField p.target) →+* L) (w : D.ResidueIndex t u) :
    φ (D.rawResiduePolynomial t u w) =
      (((D.residueTestMatrix t).map (fun q ↦ φ (MvPolynomial.rename
          (Sum.inl : RepVar (D.dimension t) →
            RepVar (D.dimension t) ⊕ RepVar (D.dimension u)) q))).adjugate *
        (extensionMatrix ((arrowCoords (D.dimension t) (D.dimension u) L).symm
          (Pi.single w.1 1))).submatrix id (D.test u).indexing *
        ((D.residueTestMatrix u).map (fun q ↦ φ (MvPolynomial.rename
          (Sum.inr : RepVar (D.dimension u) →
            RepVar (D.dimension t) ⊕ RepVar (D.dimension u)) q))).adjugate)
        w.2.1 w.2.2 := by
  classical
  let A := (D.residueTestMatrix t).map (MvPolynomial.rename
    (Sum.inl : RepVar (D.dimension t) → RepVar (D.dimension t) ⊕ RepVar (D.dimension u)))
  let B := (D.residueTestMatrix u).map (MvPolynomial.rename
    (Sum.inr : RepVar (D.dimension u) → RepVar (D.dimension t) ⊕ RepVar (D.dimension u)))
  have h := congrArg (fun M ↦ M w.2.1 w.2.2)
    (Matrix.map_adjugate_extension_residue φ A B (D.rawExtensionMatrix t u w.1))
  rw [D.map_rawExtensionMatrix] at h
  simpa only [A, B, rawResiduePolynomial, Matrix.map_map, Matrix.map_apply,
    Function.comp_def] using h

end StretchedLRFiniteness.Skeleton.TestDecomposition
