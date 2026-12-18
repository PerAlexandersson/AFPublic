/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedParameters
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.PermutationCover
public import Mathlib.LinearAlgebra.Matrix.Rank
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChartCover
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Coordinate permutations for ordered graph solutions

Permuting bases preserves the equality of two chart values. A maximal minor of
the graph difference puts the two solutions in the position required by
`OrderedPt.recover_framed` for `ordered-proposition-1`.
-/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type} [Quiver.{0} Q] {s t a b c : Q → ℕ} {K : Type}

namespace ChartPt

/-- Reindex the source and target bases of a chart by vertexwise permutations. -/
@[expose] def permute (x : ChartPt s t K)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) : ChartPt s t K where
  C i := (x.C i).submatrix (ρ i) (π i)
  A i j h := (x.A i j h).submatrix (π j) (π i)
  B i j h := (x.B i j h).submatrix (ρ j) (ρ i)
  X i j h := (x.X i j h).submatrix (π j) (ρ i)

/-- The permutation induced on the arrow-entry coordinates of the frame. -/
@[expose] def framedVarPerm (π : ∀ i, Equiv.Perm (Fin (s i)))
    (ρ : ∀ i, Equiv.Perm (Fin (t i))) : Equiv.Perm (FramedVar s t) :=
  .sumCongr (permVar π) (.sumCongr (permVar ρ) {
    toFun x := ⟨x.1, π x.1.2.1 x.2.1, ρ x.1.1 x.2.2⟩
    invFun x := ⟨x.1, (π x.1.2.1).symm x.2.1, (ρ x.1.1).symm x.2.2⟩
    left_inv x := by simp
    right_inv x := by simp })

/-- Framed coordinates are reindexed by the induced permutation. -/
theorem framedCoords_permute (x : ChartPt s t K)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i))) :
    framedCoords (x.permute π ρ) = framedCoords x ∘ framedVarPerm π ρ := by
  funext u
  rcases u with u | (u | u) <;> rfl

private theorem chartBlock_permute [CommRing K] (x : ChartPt s t K)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i)))
    (i j : Q) (h : i ⟶ j) :
    chartBlock (x.permute π ρ) i j h = (chartBlock x i j h).submatrix
      (Sum.map (π j) (ρ j)) (Sum.map (π i) (ρ i)) := by
  simp only [chartBlock, permute, fromBlocks_submatrix_sumMap, submatrix_sub,
    submatrix_add, Pi.sub_apply, Pi.add_apply, submatrix_mul_equiv]

/-- Equal chart values stay equal after simultaneous permutation of the two marks. -/
theorem chartMap_permute_eq [CommRing K] {x z : ChartPt s t K}
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i)))
    (h : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z)) :
    chartMap (chartPtEquiv.symm (x.permute π ρ)) =
      chartMap (chartPtEquiv.symm (z.permute π ρ)) := by
  have hb : chartBlock x = chartBlock z := flattenBlocks_injective h
  have hp : chartBlock (x.permute π ρ) = chartBlock (z.permute π ρ) := by
    funext i j q
    rw [chartBlock_permute, chartBlock_permute, hb]
  simp only [chartMap, Equiv.apply_symm_apply, hp]

end ChartPt

/-- Maximal minors put a difference of two graph maps in the ordered chart position. -/
theorem exists_permute_ordered_factorization [Field K] (x z : ChartPt (a + b) (b + c) K)
    (hrank : ∀ i, (z.C i - x.C i).rank = b i) :
    ∃ (π : ∀ i, Equiv.Perm (Fin ((a + b) i))) (ρ : ∀ i, Equiv.Perm (Fin ((b + c) i)))
      (S : ∀ i, Matrix (Fin (b i)) (Fin (a i)) K)
      (T : ∀ i, Matrix (Fin (c i)) (Fin (b i)) K)
      (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K),
      (∀ i, (M i).det ≠ 0) ∧
        ∀ i, ((z.permute π ρ).C i - (x.permute π ρ).C i).submatrix
          finSumFinEquiv finSumFinEquiv = fromRows 1 (T i) * M i * fromCols (-S i) 1 := by
  classical
  have hminor (i : Q) : ∃ (π : Equiv.Perm (Fin ((a + b) i)))
      (ρ : Equiv.Perm (Fin ((b + c) i))),
      (((z.C i - x.C i).submatrix ρ π).submatrix
        finSumFinEquiv finSumFinEquiv).toBlocks₁₂.det ≠ 0 := by
    obtain ⟨r, s, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (hrank i).ge
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun r : Fin (b i) ↦ (finSumFinEquiv (.inr r) : Fin ((a + b) i))) s
      (finSumFinEquiv.injective.comp Sum.inr_injective) s.injective
    obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair
      (fun s : Fin (b i) ↦ (finSumFinEquiv (.inl s) : Fin ((b + c) i))) r
      (finSumFinEquiv.injective.comp Sum.inl_injective) r.injective
    refine ⟨π, ρ, ?_⟩
    convert hdet using 1
    congr 1
    ext r s
    exact congrArg₂ (z.C i - x.C i) (hρ r) (hπ s)
  choose π ρ hminor using hminor
  let H (i : Q) := ((z.C i - x.C i).submatrix (ρ i) (π i)).submatrix
    finSumFinEquiv finSumFinEquiv
  have hrank' (i : Q) : (H i).rank = b i := by
    simpa only [H, Matrix.rank_submatrix] using hrank i
  refine ⟨π, ρ, fun i ↦ -((H i).toBlocks₁₂⁻¹ * (H i).toBlocks₁₁),
    fun i ↦ (H i).toBlocks₂₂ * (H i).toBlocks₁₂⁻¹, fun i ↦ (H i).toBlocks₁₂, hminor, ?_⟩
  intro i
  change H i = _
  simpa only [neg_neg] using matrix_eq_marked_factorization (H i) (hrank' i) (hminor i)

end Quiver.RepSpace
