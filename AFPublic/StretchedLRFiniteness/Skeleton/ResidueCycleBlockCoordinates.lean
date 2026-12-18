/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePullback
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLinearization

/-! # Block coordinates in the actual full source frames -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} (D : TestDecomposition p)

/-- Full arrow Hom coordinates split into the original test summands. -/
def sourceArrowBlockIndex :
    (Σ j : Fin D.count, AIdx (D.dimension j) p.target) ≃ AIdx p.source p.target where
  toFun a := ⟨a.2.1, a.2.2.1, D.sourceBlockIndex a.2.1.1 ⟨a.1, a.2.2.2⟩⟩
  invFun a := ⟨((D.sourceBlockIndex a.1.1).symm a.2.2).1,
    a.1, a.2.1, ((D.sourceBlockIndex a.1.1).symm a.2.2).2⟩
  left_inv := by
    rintro ⟨t, a, r, s⟩
    exact congrArg (fun z : Σ j, Fin (D.dimension j a.1) ↦
      (⟨z.1, a, r, z.2⟩ : Σ j, AIdx (D.dimension j) p.target))
      ((D.sourceBlockIndex a.1).symm_apply_apply ⟨t, s⟩)
  right_inv a := by cases a; simp

/-- Full vertex Hom coordinates split into the same original test summands. -/
def sourceVertexBlockIndex :
    (Σ j : Fin D.count, VIdx (D.dimension j) p.target) ≃ VIdx p.source p.target where
  toFun a := ⟨a.2.1, a.2.2.1, D.sourceBlockIndex a.2.1 ⟨a.1, a.2.2.2⟩⟩
  invFun a := ⟨((D.sourceBlockIndex a.1).symm a.2.2).1,
    a.1, a.2.1, ((D.sourceBlockIndex a.1).symm a.2.2).2⟩
  left_inv := by
    rintro ⟨t, a, r, s⟩
    exact congrArg (fun z : Σ j, Fin (D.dimension j a) ↦
      (⟨z.1, a, r, z.2⟩ : Σ j, VIdx (D.dimension j) p.target))
      ((D.sourceBlockIndex a).symm_apply_apply ⟨t, s⟩)
  right_inv a := by cases a; simp

/-- Restriction to one summand in the full vertex coordinate frame. -/
theorem sourceVertexBlockIndex_symm_apply (t : Fin D.count) (v : p.quiver.Vertex)
    (r : Fin (p.target v)) (s : Fin (D.dimension t v)) :
    D.sourceVertexBlockIndex.symm ⟨v, r, D.sourceBlockIndex v ⟨t, s⟩⟩ = ⟨t, v, r, s⟩ :=
  D.sourceVertexBlockIndex.symm_apply_apply ⟨t, v, r, s⟩

/-- Column coordinates also remember the original full determinant indexing. -/
def sourceColumnBlockIndex :
    (Σ j : Fin D.count, AIdx (D.dimension j) p.target) ≃ AIdx p.source p.target :=
  (Equiv.sigmaCongrRight (fun j ↦ (D.test j).indexing)).trans
    (D.sourceVertexBlockIndex.trans D.indexing.symm)

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit frozen split-source entry is the ordinary block diagonal matrix entry. -/
theorem splitSourceEntry_block {K : Type*} [Field K]
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (a : Σ i : p.quiver.Vertex, Σ j : p.quiver.Vertex, (i ⟶ j))
    (r : Σ j : Fin D.count, Fin (D.dimension j a.2.1))
    (s : Σ j : Fin D.count, Fin (D.dimension j a.1)) :
    D.splitSourceEntry A ⟨a, D.sourceBlockIndex a.2.1 r, D.sourceBlockIndex a.1 s⟩ =
      Matrix.blockDiagonal' (fun j ↦ fun x y ↦
        arrowCoords (D.dimension j) (D.dimension j) K (A j) ⟨a, x, y⟩) r s := by
  rcases r with ⟨i, r⟩
  rcases s with ⟨j, s⟩
  rw [splitSourceEntry, Finset.sum_eq_single i]
  · simp only [Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [Finset.sum_eq_single r]
    · by_cases hij : i = j
      · subst j
        simp [Matrix.blockDiagonal'_apply_eq]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
        apply Finset.sum_eq_zero
        intro k _
        simp [hij]
    · intro k _ hkr
      simp [hkr]
    · simp
  · intro k _ hki
    apply Finset.sum_eq_zero
    intro r' _
    apply Finset.sum_eq_zero
    intro s' _
    have hne : D.sourceBlockIndex a.2.1 ⟨k, r'⟩ ≠ D.sourceBlockIndex a.2.1 ⟨i, r⟩ :=
      fun h ↦ hki (congrArg Sigma.fst ((D.sourceBlockIndex _).injective h))
    simp [hne]
  · simp

variable {D} {S : ExtensionResidueSystem D} {t u : Fin D.count}

end StretchedLRFiniteness.Skeleton.TestDecomposition
