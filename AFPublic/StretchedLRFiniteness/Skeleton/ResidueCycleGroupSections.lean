/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleSplitDifferential
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLinearization
import AFPublic.Shared.RingTheory.MvPolynomial.FactorSplitSpans
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Projective assignment of the original group sections -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} (D : TestDecomposition p)

/-- The test partition recovers the full source after summing the original groups. -/
theorem source_group_sum : ∑ g, D.groupSource g = p.source := by
  classical
  funext v
  simp only [Finset.sum_apply]
  simp_rw [← D.source_refines]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left] using D.dimension_sum v

/-- No additional determinantal spanning theorem is needed for this inclusion. -/
theorem group_target_product_le :
    (∏ g, semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g))) ≤
      semiInvariants ℂ p.target (eulerWeightLeft p.source) := by
  have hw : (∑ g, eulerWeightLeft (D.groupSource g)) = eulerWeightLeft p.source := by
    rw [← eulerWeightLeft_sum, D.source_group_sum]
  simpa only [hw] using
    (prod_semiInvariants_le (K := ℂ) (α := p.target)
      (fun g ↦ eulerWeightLeft (D.groupSource g)))

/-- In a squarefree full system, an associated product identifies each original group
section projectively. This applies to every supplied test decomposition. -/
theorem associated_group_sections (hp : p.IsReduced)
    (f q : Fin D.groupCount → MvPolynomial (RepVar p.target) ℂ)
    (hf : ∀ g, f g ∈ semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g)))
    (hq : ∀ g, q g ∈ semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g)))
    (hf0 : (∏ g, f g) ≠ 0) (hprod : Associated (∏ g, f g) (∏ g, q g)) :
    ∀ g, Associated (f g) (q g) := by
  apply MvPolynomial.associated_values_of_associated_products
    (fun g ↦ semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g)))
    f q hf hq hf0 hprod
  intro s hs hs0
  exact hp.2.2.2.2.2.2.2.2 s (D.group_target_product_le hs) hs0

/-- The test product assigned to a group is an actual section of its complete space. -/
theorem test_group_product_mem
    (A : ∀ j, CoordRep ℂ p.quiver.Vertex (D.dimension j)) (g : Fin D.groupCount) :
    (∏ j, if D.group j = g then targetDeterminant (D.test j).indexing (A j) else 1) ∈
      semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g)) := by
  rw [← D.spans_group g]
  exact Submodule.subset_span (Set.mem_range_self A)

/-- The source in the frozen full-source frames, over the ground field. -/
def splitSourceRep (A : ∀ j, CoordRep ℂ p.quiver.Vertex (D.dimension j)) :
    CoordRep ℂ p.quiver.Vertex p.source :=
  (arrowCoords p.source p.source ℂ).symm (D.splitSourceEntry A)

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The actual full split differential is the Schofield matrix of the split source. -/
theorem splitSourceRep_matrix
    (A : ∀ j, CoordRep ℂ p.quiver.Vertex (D.dimension j))
    (B : CoordRep ℂ p.quiver.Vertex p.target) :
    (diffMatrix (D.splitSourceRep A) B).submatrix id D.indexing =
      D.cycleSplitDifferential A B := by
  rw [diffMatrix, coordinateDifferential_eq]
  unfold cycleSplitDifferential
  have hc : arrowCoords p.source p.source ℂ (D.splitSourceRep A) =
      D.splitSourceEntry A :=
    LinearEquiv.apply_symm_apply (arrowCoords p.source p.source ℂ) _
  change (LinearMap.toMatrix' (matrixDifferential p.source p.target ℂ
    (fun i j a r s ↦ arrowCoords p.source p.source ℂ (D.splitSourceRep A)
      ⟨⟨i, j, a⟩, r, s⟩)
    (fun i j a r s ↦ arrowCoords p.target p.target ℂ B ⟨⟨i, j, a⟩, r, s⟩))).submatrix
      id D.indexing = _
  rw [hc]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Only a constant sign separates the actual full split determinant from its test product. -/
theorem targetDeterminant_splitSourceRep :
    ∃ ε : ℤˣ, ∀ A : ∀ j, CoordRep ℂ p.quiver.Vertex (D.dimension j),
      targetDeterminant D.indexing (D.splitSourceRep A) =
        ε • ∏ j, targetDeterminant (D.test j).indexing (A j) := by
  let er := D.sourceArrowBlockIndex
  let ec := D.sourceColumnBlockIndex
  let ε := Equiv.Perm.sign (ec.symm.trans er)
  refine ⟨ε, ?_⟩
  intro A
  apply MvPolynomial.funext
  intro y
  let B : CoordRep ℂ p.quiver.Vertex p.target := (arrowCoords p.target p.target ℂ).symm y
  have he := Matrix.det_reindex er.symm ec.symm (D.cycleSplitDifferential A B)
  change ((D.cycleSplitDifferential A B).submatrix er ec).det =
    (↑ε : ℂ) * (D.cycleSplitDifferential A B).det at he
  dsimp only [er, ec] at he
  rw [D.cycleSplitDifferential_block, Matrix.det_blockDiagonal'] at he
  have hε : (↑ε : ℂ) * (↑ε : ℂ) = 1 := by
    exact_mod_cast Int.units_coe_mul_self ε
  have hh : (D.cycleSplitDifferential A B).det =
      (↑ε : ℂ) * ∏ j, schofieldDet (D.test j).indexing (A j) B := by
    change _ = (↑ε : ℂ) * ∏ j,
      ((diffMatrix (A j) B).submatrix id (D.test j).indexing).det
    rw [he, ← mul_assoc, hε, one_mul]
  have hy : arrowCoords p.target p.target ℂ B = y := LinearEquiv.apply_symm_apply _ y
  rw [← hy]
  change MvPolynomial.eval _ (Reduction.schofieldPolyRight _ _) =
    MvPolynomial.eval _ (ε • ∏ j, Reduction.schofieldPolyRight _ _)
  simp only [Units.smul_def, map_zsmul, map_prod, Reduction.eval_schofieldPolyRight]
  rw [zsmul_eq_mul]
  rw [← D.splitSourceRep_matrix A B] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- The projective assignment on the nonvanishing split-source open set. -/
theorem associated_group_splitSource (hp : p.IsReduced)
    (A : ∀ j, CoordRep ℂ p.quiver.Vertex (D.dimension j))
    (hA : targetDeterminant D.indexing (D.splitSourceRep A) ≠ 0) :
    ∀ g, Associated
      (MvPolynomial.specializeRight (D.splitSourceEntry A)
        (MvPolynomial.rename Sum.swap (D.groupPolynomial g)))
      (∏ j, if D.group j = g then targetDeterminant (D.test j).indexing (A j) else 1) := by
  classical
  let f g := MvPolynomial.specializeRight (D.splitSourceEntry A)
    (MvPolynomial.rename Sum.swap (D.groupPolynomial g))
  let q g := ∏ j, if D.group j = g then targetDeterminant (D.test j).indexing (A j) else 1
  have hf g : f g ∈ semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g)) :=
    specializeRight_mem_semiInvariants_of_generic (D.group_target_character g) _
  have hq g : q g ∈ semiInvariants ℂ p.target (eulerWeightLeft (D.groupSource g)) :=
    D.test_group_product_mem A g
  have hfac : Associated (targetDeterminant D.indexing (D.splitSourceRep A)) (∏ g, f g) := by
    have he := (D.group_factorization.map (MvPolynomial.rename (R := ℂ) Sum.swap)).map
      (MvPolynomial.specializeRight (D.splitSourceEntry A))
    have hc : arrowCoords p.source p.source ℂ (D.splitSourceRep A) =
        D.splitSourceEntry A := LinearEquiv.apply_symm_apply _ _
    rw [← hc] at he
    simp only [map_prod, specializeRight_flip_determinantPolynomial] at he
    simpa only [hc, f] using he
  have hprodq : (∏ g, q g) = ∏ j, targetDeterminant (D.test j).indexing (A j) := by
    dsimp only [q]
    rw [Finset.prod_comm]
    simp
  obtain ⟨ε, hε⟩ := D.targetDeterminant_splitSourceRep
  have hsplit : Associated (targetDeterminant D.indexing (D.splitSourceRep A)) (∏ g, q g) := by
    rw [hε A, hprodq]
    exact associated_zunit_smul ε _
  exact D.associated_group_sections hp f q hf hq (hfac.ne_zero_iff.mp hA)
    (hfac.symm.trans hsplit)

end StretchedLRFiniteness.Skeleton.TestDecomposition
