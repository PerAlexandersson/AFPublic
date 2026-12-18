/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import AFPublic.Shared.RepresentationTheory.Quiver.StationaryCoordinates
import Mathlib.Tactic

/-! # Pinning a coordinate on a Hom line -/

public section

namespace Quiver.RepSpace

open Matrix Module

variable {k Q : Type} [Field k] [Quiver.{0} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] {a b : Q → ℕ}

open Classical in
/-- A nonzero cofactor on a Hom line picks a coordinate at which its generator can be pinned.
This gives the normalization used in `local-lemma-4`. -/
theorem exists_pinned_hom (τ : AIdx a b ≃ VIdx a b) {A : CoordRep k Q a} {B : CoordRep k Q b}
    (hd : finrank k (homSpace A B) = 1) :
    ∃ (i j : AIdx a b) (f : homSpace A B),
      ((diffMatrix A B).submatrix id τ).adjugate j i ≠ 0 ∧
        vertexCoords a b k f.val (τ j) = 1 := by
  let M := (diffMatrix A B).submatrix id τ
  have hr : M.rank + 1 = Fintype.card (AIdx a b) := by
    have ht := (homDifferential A B).finrank_range_add_finrank_ker
    have hv := (vertexCoords a b k).finrank_eq
    rw [Module.finrank_pi] at hv
    change ((diffMatrix A B).submatrix id τ).rank + 1 = _
    erw [Matrix.rank_submatrix _ (Equiv.refl _) τ, rank_diffMatrix, Fintype.card_congr τ]
    change finrank k (homDifferential A B).ker = 1 at hd
    lia
  have hdet : M.det = 0 := by
    change schofieldDet τ A B = 0
    by_contra hne
    rw [(schofieldDet_ne_zero_iff τ A B).mp hne, finrank_bot] at hd
    exact Nat.zero_ne_one hd
  obtain ⟨i, j, hij⟩ : ∃ i j, M.adjugate j i ≠ 0 := by
    by_contra! hall
    apply adjugate_ne_zero_of_corank_one M hr
    ext j i
    exact hall i j
  let u : AIdx a b → k := (M.adjugate j i)⁻¹ • M.adjugate.col i
  have hu : M *ᵥ u = 0 := by
    change M *ᵥ ((M.adjugate j i)⁻¹ • M.adjugate.col i) = 0
    rw [mulVec_smul, ← col_mul_eq_mulVec_col, mul_adjugate, hdet,
      zero_smul, col_zero, Pi.zero_apply, smul_zero]
  let f := (vertexCoords a b k).symm (u ∘ τ.symm)
  have hcoords : vertexCoords a b k f = u ∘ τ.symm := (vertexCoords a b k).apply_symm_apply _
  have hv : vertexCoords a b k f ∘ τ = u := by
    rw [hcoords]
    funext r
    simp
  have hf : homDifferential A B f = 0 := by
    apply (arrowCoords a b k).injective
    rwa [map_zero, ← square_mulVec_vertexCoords τ A B f, hv]
  refine ⟨i, j, ⟨f, hf⟩, hij, ?_⟩
  change vertexCoords a b k f (τ j) = 1
  rw [hcoords, Function.comp_apply, Equiv.symm_apply_apply]
  change (M.adjugate j i)⁻¹ * M.adjugate j i = 1
  exact inv_mul_cancel₀ hij

end Quiver.RepSpace
