/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant

/-!
# Bases for the Schofield determinant

The coordinate bases of the vertex and arrow spaces, with the vertex basis indexed by
the chosen row-to-column equivalence, give the Schofield determinant directly.
-/

public section

namespace Quiver.RepSpace

open Module

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

/-- Fixed bases identify every Schofield determinant with the determinant of its Hom
differential in those bases. -/
theorem exists_schofield_bases (k : Type) [Field k] (τ : AIdx a b ≃ VIdx a b)
    [DecidableEq (AIdx a b)] :
    ∃ (d : Basis (AIdx a b) k
        (VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k)))
      (e : Basis (AIdx a b) k
        (ArrowMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k))),
      ∀ (A : CoordRep k Q a) (B : CoordRep k Q b),
        schofieldDet τ A B = (LinearMap.toMatrix d e (homDifferential A B)).det := by
  let d := (LinearEquiv.funCongrLeft k k τ.symm).trans (vertexCoords a b k).symm
  let e := (arrowCoords a b k).symm
  refine ⟨(Pi.basisFun k (AIdx a b)).map d, (Pi.basisFun k (AIdx a b)).map e, ?_⟩
  intro A B
  rw [schofieldDet_eq_det, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.det_toMatrix']
  apply congrArg (fun f : (AIdx a b → k) →ₗ[k] (AIdx a b → k) ↦ LinearMap.det f)
  ext x i
  simp [d, e]

end Quiver.RepSpace
