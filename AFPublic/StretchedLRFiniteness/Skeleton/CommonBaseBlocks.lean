/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.TestComplement
public import AFPublic.StretchedLRFiniteness.Skeleton.ExtensionBlocks
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateReindex
import AFPublic.Shared.LinearAlgebra.Matrix.BlockAdjugate
import Mathlib.Tactic

/-!
# Vanishing of the extension numerator at a common base

In `local-extension-blocks-and-residues`, remove the invertible tests,
then form the actual source extension. Its off-diagonal adjugate block
is the negative of the residue numerator.
-/

public section

namespace Quiver.RepSpace

open Matrix

variable {k Q : Type} [Field k] [Quiver.{0} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] {a b d e : Q → ℕ}

private theorem split_square {I J I' J' : Type} (A : Matrix I I' k) (B : Matrix J J' k)
    (H : Matrix I J' k) (τ : I ≃ I') (σ : J ≃ J') :
    (fromBlocks A H 0 B).submatrix id (Equiv.sumCongr τ σ) =
      fromBlocks (A.submatrix id τ) (H.submatrix id σ) 0 (B.submatrix id σ) := by
  ext (i | i) (j | j) <;> rfl

open scoped Classical in
/-- Delete a summand whose Hom differential is invertible. -/
theorem adjugate_zero_of_complement (τ : AIdx a b ≃ VIdx a b)
    (σ : AIdx d b ≃ VIdx d b) (ρ : AIdx (a + d) b ≃ VIdx (a + d) b)
    (B : CoordRep k Q b) (W : CoordRep k Q d) (hw : schofieldDet σ W B ≠ 0)
    (hz : ∀ X : CoordRep k Q (a + d), ((diffMatrix X B).submatrix id ρ).adjugate = 0)
    (U : CoordRep k Q a) : ((diffMatrix U B).submatrix id τ).adjugate = 0 := by
  have hh := adjugate_zero_submatrix _ ρ (hz (coordProd U W)) (arrowSumLeftEquiv a d b).symm
    ((Equiv.sumCongr τ σ).trans (vertexSumLeftEquiv a d b).symm)
  have he := congrArg (fun M ↦ M.submatrix id (Equiv.sumCongr τ σ))
    (diffMatrix_coordProd_left U W B)
  rw [submatrix_submatrix, Function.comp_id, split_square] at he
  change ((diffMatrix (coordProd U W) B).submatrix (arrowSumLeftEquiv a d b).symm
    ((vertexSumLeftEquiv a d b).symm ∘ Equiv.sumCongr τ σ)).adjugate = 0 at hh
  erw [he, adjugate_upper_blocks] at hh
  have hl := congrArg Matrix.toBlocks₁₁ hh
  change schofieldDet σ W B • ((diffMatrix U B).submatrix id τ).adjugate = 0 at hl
  exact (smul_eq_zero.mp hl).resolve_left hw

open scoped Classical in
/-- If every source of the sum dimension has vanishing adjugate, every
actual extension has zero double adjugate. -/
theorem extension_numerator_zero (τ : AIdx d b ≃ VIdx d b) (σ : AIdx e b ≃ VIdx e b)
    (ρ : AIdx (d + e) b ≃ VIdx (d + e) b)
    (B : CoordRep k Q b)
    (hz : ∀ X : CoordRep k Q (d + e), ((diffMatrix X B).submatrix id ρ).adjugate = 0)
    (U : CoordRep k Q d) (V : CoordRep k Q e)
    (ξ : ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k)) :
    ((diffMatrix U B).submatrix id τ).adjugate * (extensionMatrix ξ).submatrix id σ *
      ((diffMatrix V B).submatrix id σ).adjugate = 0 := by
  obtain ⟨W, hw⟩ := exists_extension_blocks U V B ξ
  have hh := adjugate_zero_submatrix _ ρ (hz W) (arrowSumLeftEquiv d e b).symm
    ((Equiv.sumCongr τ σ).trans (vertexSumLeftEquiv d e b).symm)
  have he := congrArg (fun M ↦ M.submatrix id (Equiv.sumCongr τ σ)) hw
  rw [submatrix_submatrix, Function.comp_id, split_square] at he
  change ((diffMatrix W B).submatrix (arrowSumLeftEquiv d e b).symm
    ((vertexSumLeftEquiv d e b).symm ∘ Equiv.sumCongr τ σ)).adjugate = 0 at hh
  erw [he, adjugate_upper_blocks] at hh
  exact neg_eq_zero.mp (congrArg Matrix.toBlocks₁₂ hh)

end Quiver.RepSpace
namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace MvPolynomial

variable {p : Pair} (D : TestDecomposition p)
  {k : Type} [Field k] [Algebra ℂ k] [IsAlgClosed k]
variable {i j : Fin D.count} {B : CoordRep k p.quiver.Vertex p.target}
  (hij : i ≠ j)
  (hi : ∀ f ∈ D.testSections k i, eval (arrowCoords p.target p.target k B) f = 0)
  (hj : ∀ g ∈ D.testSections k j, eval (arrowCoords p.target p.target k B) g = 0)

include hij hi hj

variable {L : Type} [Field L] [CharZero L] [Algebra ℂ L] [Algebra L k]
  [IsScalarTower ℂ L k] {A : CoordRep k p.quiver.Vertex p.source}
  {ι : Type} [Fintype ι] {d : ι → RepVar p.target}
  (ha : AlgebraicIndependent L (arrowCoords p.source p.source k A))
  (hb : Set.range (arrowCoords p.target p.target k B) ⊆ Set.range (algebraMap L k))
  (hd : AlgebraicIndependent ℂ (arrowCoords p.target p.target k B ∘ d))
  (hc : Fintype.card (RepVar p.target) ≤ Fintype.card ι + 2)
  (h : SubquotientNonneg A B)

include ha hb hd hc h

open scoped Classical in
/-- At the common base every source extension gives zero double adjugate.
No choice of the other test sources enters the conclusion. -/
theorem numerator_zero_of_common_base
    (U : CoordRep k p.quiver.Vertex (D.dimension i))
    (V : CoordRep k p.quiver.Vertex (D.dimension j))
    (ξ : ArrowMaps k p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → k)
      (fun v ↦ Fin (D.dimension j v) → k)) :
    ((diffMatrix U B).submatrix id (D.test i).indexing).adjugate *
      (extensionMatrix ξ).submatrix id (D.test j).indexing *
      ((diffMatrix V B).submatrix id (D.test j).indexing).adjugate = 0 := by
  obtain ⟨a, σ, W, he, hw⟩ := D.exists_invertible_complement hij hi hj ha hb hd hc h
  have full (b : p.quiver.Vertex → ℕ) (hb' : b = p.source) :
      ∃ ρ : AIdx b p.target ≃ VIdx b p.target, ∀ T : CoordRep k p.quiver.Vertex b,
        ((diffMatrix T B).submatrix id ρ).adjugate = 0 := by
    subst b
    exact ⟨D.indexing, D.adjugate_zero_of_common_base hij hi hj ha hb hd hc h⟩
  obtain ⟨ρ, hρ⟩ := full _ he
  let τ := (arrowSumLeftEquiv (D.dimension i) (D.dimension j) p.target).trans
    ((Equiv.sumCongr (D.test i).indexing (D.test j).indexing).trans
      (vertexSumLeftEquiv (D.dimension i) (D.dimension j) p.target).symm)
  exact extension_numerator_zero _ _ τ B (adjugate_zero_of_complement τ σ ρ B W hw hρ)
    U V ξ

end StretchedLRFiniteness.Skeleton.TestDecomposition
