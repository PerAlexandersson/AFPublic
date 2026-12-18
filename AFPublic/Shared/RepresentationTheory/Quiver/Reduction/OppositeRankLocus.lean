/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.LinearAlgebra.Matrix.Rank
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability

/-!
# Rank loci under quiver reversal

Reversing the quiver interchanges the representations in a pair and transposes the maps
between their vertex spaces. This preserves the vertex ranks of an intertwining morphism.
-/

namespace Quiver.RepSpace.Reduction

variable {Q k : Type} [Quiver.{0} Q] [Field k]

private theorem arrowCoords_opCoordRep_eq {a : Q → ℕ} (A : CoordRep k Q a) :
    arrowCoords _ _ k (opCoordRep A) = arrowCoords a a k A ∘ (oppositeRepVarEquiv a).symm := by
  funext x
  rcases x with ⟨⟨i, j, e⟩, r, c⟩
  simp [opCoordRep, transposeCoordMap, arrowCoords, oppositeRepVarEquiv]

/-- Reversing the quiver and interchanging the two representations takes a point in the
rank locus to a point with the same rank at each opposite vertex. -/
public theorem rankLocus_opposite (s t b : Q → ℕ) (x : RepVar s ⊕ RepVar t → k) :
    x ∈ rankLocus (k := k) s t b →
      (x ∘ (((Equiv.sumCongr (oppositeRepVarEquiv s) (oppositeRepVarEquiv t)).trans
        (Equiv.sumComm _ _)).symm)) ∈
        rankLocus (k := k) (fun i : Qᵒᵖ => t i.unop)
          (fun i => s i.unop) (fun i => b i.unop) := by
  intro hx
  let A := ((pairCoordsEquiv s t k).symm x).1
  let B := ((pairCoordsEquiv s t k).symm x).2
  obtain ⟨f, hf⟩ := hx
  have he : x ∘ (((Equiv.sumCongr (oppositeRepVarEquiv s) (oppositeRepVarEquiv t)).trans
      (Equiv.sumComm _ _)).symm) = coords (opCoordRep B) (opCoordRep A) := by
    rw [← show coords A B = x from coords_pairCoordsEquiv_symm x]
    funext z
    cases z <;> simp [coords, arrowCoords_opCoordRep_eq]
  rw [he, rankLocus, Set.mem_ofPred_eq, ← pairCoordsEquiv_apply, LinearEquiv.symm_apply_apply]
  refine ⟨opHom A B f, ?_⟩
  funext i
  calc
    _ = (LinearMap.toMatrix' (f.val i.unop)).transpose.rank := by
      simp [vertexRank, opHom, transposeCoordMap, Matrix.toLin'_apply', Matrix.rank]
      rfl
    _ = (LinearMap.toMatrix' (f.val i.unop)).rank := Matrix.rank_transpose _
    _ = _ := by
      rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      exact congrFun hf i.unop

end Quiver.RepSpace.Reduction
