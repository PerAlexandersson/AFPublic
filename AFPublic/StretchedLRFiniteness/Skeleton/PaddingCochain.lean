/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import Mathlib.Algebra.BigOperators.Fin

/-!
# Padding an arrow cochain by zero

The original cochain is recovered in the first block after adding direct summands
to both representations. The corresponding extension matrix acquires zero blocks.
-/

public section

namespace Quiver.RepSpace

set_option backward.isDefEq.respectTransparency false in
/-- Padding a nonboundary arrow cochain preserves its class and adds zero blocks
to the extension matrix in direct-sum coordinates. -/
theorem exists_padded_cochain {k Q : Type} [Field k] [Quiver.{0} Q] [Fintype Q]
    {a d c e : Q → ℕ} (b : Q → ℕ)
    (U : CoordRep k Q a) (V : CoordRep k Q d) (W : CoordRep k Q c) (Z : CoordRep k Q e)
    (η : ArrowMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (d i) → k))
    (hn : η ∉ LinearMap.range (homDifferential U V)) :
    ∃ ξ : ArrowMaps k Q (fun i ↦ Fin ((a + c) i) → k) (fun i ↦ Fin ((d + e) i) → k),
      ξ ∉ LinearMap.range (homDifferential
        (coordProd (d₁ := a) (d₂ := c) U W) (coordProd (d₁ := d) (d₂ := e) V Z)) ∧
      (extensionMatrix (b := b) ξ).submatrix (arrowSumLeftEquiv a c b).symm
          (vertexSumLeftEquiv d e b).symm =
        Matrix.fromBlocks (extensionMatrix η) 0 0 0 := by
  classical
  let ξ : ArrowMaps k Q (fun i ↦ Fin (a i + c i) → k) (fun i ↦ Fin (d i + e i) → k) :=
    fun i j q ↦ Matrix.toLin' (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (LinearMap.toMatrix' (η i j q)) 0 0
        (0 : Matrix (Fin (e j)) (Fin (c i)) k)))
  have hξ (i j : Q) (q : i ⟶ j) : LinearMap.toMatrix' (ξ i j q) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (LinearMap.toMatrix' (η i j q)) 0 0
          (0 : Matrix (Fin (e j)) (Fin (c i)) k)) :=
    LinearMap.toMatrix'_toLin' _
  refine ⟨ξ, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    apply hn
    let g : VertexMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (d i) → k) :=
      fun i ↦ Matrix.toLin' ((LinearMap.toMatrix' (f i)).submatrix
        (Fin.castAdd (e i)) (Fin.castAdd (c i)))
    refine ⟨g, ?_⟩
    funext i j q
    apply LinearMap.toMatrix'.injective
    apply Matrix.ext
    intro r s
    have h := congrArg (fun z : ArrowMaps k Q (fun i ↦ Fin (a i + c i) → k)
      (fun i ↦ Fin (d i + e i) → k) ↦
        LinearMap.toMatrix' (z i j q) (Fin.castAdd (e j) r) (Fin.castAdd (c i) s)) hf
    simpa [hξ, g, LinearMap.toMatrix'_comp, Matrix.reindex_apply, Matrix.mul_apply,
      Fin.sum_univ_add, -LinearMap.toMatrix'_apply] using h
  · change (extensionMatrix (b := b) ξ).submatrix (arrowSumLeftEquiv a c b).symm
      (vertexSumLeftEquiv d e b).symm = _
    have hsingle (z : VIdx d b ⊕ VIdx e b) (w : VIdx (d + e) b) :
        (Pi.single ((vertexSumLeftEquiv d e b).symm z) (1 : k) : VIdx (d + e) b → k) w =
          (Pi.single z (1 : k) : VIdx d b ⊕ VIdx e b → k) (vertexSumLeftEquiv d e b w) := by
      by_cases hz : vertexSumLeftEquiv d e b w = z
      · subst z
        simp
      · have hw : w ≠ (vertexSumLeftEquiv d e b).symm z :=
          fun h ↦ hz ((vertexSumLeftEquiv d e b).eq_symm_apply.mp h)
        rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hz]
    apply Matrix.ext
    intro r s
    rw [Matrix.submatrix_apply, extensionMatrix_apply]
    simp_rw [hsingle]
    rcases r with r | r <;> rcases s with s | s <;>
      simp [hξ, arrowCoords, Matrix.reindex_apply, Fin.sum_univ_add, Pi.single_apply,
        extensionMatrix_apply, -LinearMap.toMatrix'_apply]

end Quiver.RepSpace
