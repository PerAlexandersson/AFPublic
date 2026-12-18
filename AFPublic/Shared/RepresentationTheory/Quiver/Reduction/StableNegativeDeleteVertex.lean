/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.DeletedVertexDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import Mathlib.Tactic

/-!
# Simultaneous zero-support deletion, including the complete LR dictionary

## Main declarations

* `StableNegativePair.deleteVertex`: both generic stability conditions survive deletion.
* `allPositivePairsHaveLRRealizations_deleteVertex`: the complete deleted-quiver dictionary.

Source: companion revision 6b849680, `models-proposition-1` (support-zero paragraph) and
`reduction-the-reduced-pair-used-in-the-final-argument`. All maps are literal restriction
and extension by zero. No exceptional representation or geometric provider is needed.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [DecidableEq Q]

/-- The left Euler character restricts when the source dimension vanishes at v. -/
theorem coordLeftEulerWeight_deleteVertex (a : Q → ℕ) (v : Q) (ha : a v = 0)
    (i : DeletedVertex v) : coordLeftEulerWeight (fun j : DeletedVertex v ↦ a j.val) i =
      coordLeftEulerWeight a i.val := by
  unfold coordLeftEulerWeight
  congr 1
  exact sum_deleteVertex v (fun j ↦ (Fintype.card (j ⟶ i.val) : ℤ) * a j)
    (by simp [ha])

/-- The actual self-Euler degree survives simultaneous support deletion. -/
theorem eulerDegree_deleteVertex (a : Q → ℕ) (v : Q) (ha : a v = 0) :
    eulerDegree (fun i : DeletedVertex v ↦ a i.val) = eulerDegree a := by
  unfold eulerDegree
  rw [eulerForm_deleteVertex v (fun i ↦ (a i : ℤ))
    (fun i ↦ (a i : ℤ)) (by simp [ha]) (by simp [ha])]

/-- Both generic stability conditions, the positive pair and both degrees survive. -/
theorem StableNegativePair.deleteVertex {a b : Q → ℕ} (h : StableNegativePair k a b)
    (v : Q) (ha : a v = 0) (hb : b v = 0) :
    StableNegativePair k (fun i : DeletedVertex v ↦ a i.val)
      (fun i : DeletedVertex v ↦ b i.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (eulerForm_deleteVertex v _ _ (by simp [ha]) (by simp [hb])).trans h.1
  · exact (genericHom_deleteVertex v ha hb).trans h.2.1
  · obtain ⟨x, hx⟩ := h.2.2.1.exists_point
    apply generically_isDimensionStable_of_exists
    refine ⟨restrictDeleted v ((arrowCoords a a k).symm x), ?_⟩
    have he : eulerWeightRight (fun i : DeletedVertex v ↦ b i.val) =
        fun i : DeletedVertex v ↦ eulerWeightRight b i.val :=
      funext (eulerWeightRight_deleteVertex v hb)
    rw [he]
    exact stable_delete_zero_vertex v _ ha hx
  · obtain ⟨x, hx⟩ := h.2.2.2.1.exists_point
    apply generically_isDimensionStable_of_exists
    refine ⟨restrictDeleted v ((arrowCoords b b k).symm x), ?_⟩
    have he : coordLeftEulerWeight (fun i : DeletedVertex v ↦ a i.val) =
        fun i : DeletedVertex v ↦ coordLeftEulerWeight a i.val :=
      funext (coordLeftEulerWeight_deleteVertex a v ha)
    rw [he]
    exact stable_delete_zero_vertex v _ hb hx
  · simpa only [eulerDegree_deleteVertex a v ha] using h.2.2.2.2.1
  · simpa only [eulerDegree_deleteVertex b v hb] using h.2.2.2.2.2

/-- Every positive pair on the deleted quiver is extended by zero before applying Cauchy. -/
theorem allPositivePairsHaveLRRealizations_deleteVertex
    (hLR : AllPositivePairsHaveLRRealizations k Q) (v : Q) :
    AllPositivePairsHaveLRRealizations k (DeletedVertex v) := by
  classical
  intro a b he hHom
  let a₀ := zeroExtendDimension v ℕ a
  let b₀ := zeroExtendDimension v ℕ b
  have ha₀ : a₀ v = 0 := zeroExtendDimension_at v ℕ a
  have hb₀ : b₀ v = 0 := zeroExtendDimension_at v ℕ b
  have har : (fun i : DeletedVertex v ↦ a₀ i.val) = a := by
    ext i
    exact zeroExtendDimension_subtype v ℕ a i
  have hbr : (fun i : DeletedVertex v ↦ b₀ i.val) = b := by
    ext i
    exact zeroExtendDimension_subtype v ℕ b i
  have he₀ : eulerForm Q (fun i ↦ (a₀ i : ℤ)) (fun i ↦ (b₀ i : ℤ)) = 0 := by
    rw [← eulerForm_deleteVertex v _ _ (by simp [ha₀]) (by simp [hb₀])]
    simpa only [← har, ← hbr] using he
  have hHom₀ : genericHom a₀ b₀ k = 0 := by
    rw [← genericHom_deleteVertex v ha₀ hb₀, har, hbr]
    exact hHom
  obtain ⟨lam, mu, nu, hN, hM⟩ := hLR a₀ b₀ he₀ hHom₀
  refine ⟨lam, mu, nu, ?_, ?_⟩
  · intro N hNp
    rw [hN N hNp]
    simpa only [har, hbr, one_smul] using
      (circ_delete_zero_vertex_scaled (k := k) v ha₀ hb₀ 1 N).symm
  · intro M hMp
    rw [hM M hMp]
    simpa only [har, hbr, one_smul] using
      (circ_delete_zero_vertex_scaled (k := k) v ha₀ hb₀ M 1).symm

end Quiver.RepSpace.Reduction
