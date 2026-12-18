/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MovingSupport
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePolynomialRemainder
import AFPublic.StretchedLRFiniteness.Skeleton.MovingEvaluation
import AFPublic.StretchedLRFiniteness.Skeleton.MovingLocalization
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
import Mathlib.Tactic

/-!
# Detecting an actual moving arrow

For `local-extension-blocks-and-residues`, evaluate the raw residue in the
local quotient at a moving prime. The two pure source factors are units
and the two reduced equations vanish there.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p) {F R α : Type}
  [Field F] [Algebra ℂ F] [CommRing R]

/-- At a moving specialization the pure source gcd is a unit. Thus
vanishing of the full determinant implies vanishing of the reduced equation. -/
theorem reduced_eq_zero_of_specialization (i : Fin D.count)
    (U : CoordRep F p.quiver.Vertex (D.dimension i)) (d : RepVar (D.dimension i) → α)
    (ρ : MvPolynomial (RepVar p.target) F →+* R)
    (φ : MvPolynomial α (TargetFunctionField p.target) →+* R)
    (ht : ∀ a : MvPolynomial (RepVar p.target) ℂ,
      φ (C (algebraMap (MvPolynomial (RepVar p.target) ℂ) _ a)) = ρ (map (algebraMap ℂ F) a))
    (hu : ∀ l, φ (X (d l)) = ρ (C (arrowCoords _ _ F U l)))
    (ha : AlgebraicIndependent ℂ (arrowCoords _ _ F U))
    (hz : ρ (schofieldPolyRight (D.test i).indexing U) = 0) :
    φ (rename d (atGenericTarget (D.test i).polynomial)) = 0 := by
  classical
  have he : φ (rename d (atGenericTarget (determinantPolynomial (D.test i).indexing))) = 0 := by
    rw [← D.det_residueTestMatrix, AlgHom.map_det, RingHom.map_det]
    change (((D.residueTestMatrix i).map (rename d)).map φ).det = 0
    rw [D.map_residueTestMatrix_of_specialization i U d ρ φ ht hu]
    rw [← rightSchofieldMatrix_det, RingHom.map_det] at hz
    exact hz
  rw [(D.test i).factorization, atGenericTarget, map_mul, map_mul, map_mul] at he
  have hunit : IsUnit (φ (rename d (atGenericTarget (rename Sum.inl (D.test i).gcd :
      MvPolynomial (RepVar (D.dimension i) ⊕ RepVar p.target) ℂ)))) := by
    rw [D.map_source_factor_of_specialization i U d ρ φ ht hu]
    have hn : aeval (arrowCoords _ _ F U) (D.test i).gcd ≠ 0 :=
      fun h ↦ (D.test i).isGcd.1 (ha.eq_zero_of_aeval_eq_zero _ h)
    exact ((isUnit_iff_ne_zero.mpr hn).map C).map ρ
  exact hunit.mul_right_eq_zero.mp he

open scoped Classical in
omit [Algebra ℂ F] in
private theorem extension_specialization (i j : Fin D.count)
    (ρ : MvPolynomial (RepVar p.target) F →+* R)
    (φ : MvPolynomial (RepVar (D.dimension i) ⊕ RepVar (D.dimension j))
      (TargetFunctionField p.target) →+* R)
    (ξ : AIdx (D.dimension i) (D.dimension j)) :
    (D.rawExtensionMatrix i j ξ).map φ =
      (((extensionMatrix ((arrowCoords (D.dimension i) (D.dimension j) F).symm
        (Pi.single ξ 1))).submatrix id (D.test j).indexing).map C).map ρ := by
  ext a c
  simp only [Matrix.map_apply, rawExtensionMatrix, Matrix.submatrix_apply, id_eq,
    extensionMatrix_standard, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

variable {i j : Fin D.count}
  (U : CoordRep F p.quiver.Vertex (D.dimension i))
  (V : CoordRep F p.quiver.Vertex (D.dimension j))

open scoped Classical in
/-- A standard cochain surviving on a semistable chart has a nonzero
connecting map on a moving component of the two test hypersurfaces. -/
theorem moving_of_standard_nonboundary
    (hp : p.IsReduced) (hij : i ≠ j)
    (huv : AlgebraicIndependent ℂ (D.sourcePairCoords U V))
    (hF : IntermediateField.adjoin ℂ (Set.range (D.sourcePairCoords U V)) = ⊤)
    (hf : schofieldPolyRight (D.test i).indexing U ≠ 0)
    (hg : schofieldPolyRight (D.test j).indexing V ≠ 0)
    (hc : IsRelPrime (schofieldPolyRight (D.test i).indexing U)
      (schofieldPolyRight (D.test j).indexing V))
    {m : ℕ} (hm : 0 < m) {s : MvPolynomial (RepVar p.target) F}
    (hs : s ∈ semiInvariants F p.target (m • leftEulerWeight p.source))
    (ξ : AIdx (D.dimension i) (D.dimension j))
    (hn : ¬ ∃ (n : ℕ) (S T : Matrix (AIdx (D.dimension i) p.target)
      (AIdx (D.dimension j) p.target) (MvPolynomial (RepVar p.target) F)),
        s ^ n • ((extensionMatrix ((arrowCoords (D.dimension i) (D.dimension j) F).symm
          (Pi.single ξ 1))).submatrix id (D.test j).indexing).map C =
          rightSchofieldMatrix (D.test i).indexing U * S +
          T * rightSchofieldMatrix (D.test j).indexing V) :
    ∃ a b, D.NonzeroMovingConnectingMap D.geometricLabels i j a b := by
  classical
  let η := (arrowCoords (D.dimension i) (D.dimension j) F).symm (Pi.single ξ 1)
  obtain ⟨P, hP, _, _, _, _, hd, a, b, hr⟩ :=
    D.exists_moving_support_of_nonboundary U V η hp hij huv hF hf hg hc hm hs hn
  let M := rightSchofieldMatrix (D.test i).indexing U
  let N := rightSchofieldMatrix (D.test j).indexing V
  let H := ((extensionMatrix (b := p.target) η).submatrix id (D.test j).indexing).map
    (C (σ := RepVar p.target))
  obtain ⟨R, _, ρ, φ, h₁, h₂, hne, ht, hu⟩ :=
    exists_moving_evaluation (p := p) P hd (schofieldPolyRight (D.test i).indexing U)
      (schofieldPolyRight (D.test j).indexing V) ((M.adjugate * H * N.adjugate) a b)
      hr (D.sourcePairCoords U V)
  have hl := D.reduced_eq_zero_of_specialization i U Sum.inl ρ φ ht
    (fun l ↦ hu (.inl l)) (huv.comp Sum.inl Sum.inl_injective) h₁
  have hr' := D.reduced_eq_zero_of_specialization j V Sum.inr ρ φ ht
    (fun l ↦ hu (.inr l)) (huv.comp Sum.inr Sum.inr_injective) h₂
  apply (D.moving_detection_iff_reduced_ideal_remainder i j).mpr
  refine ⟨⟨ξ, a, b⟩, fun h ↦ hne ?_⟩
  have hzero : φ (D.rawResiduePolynomial i j (ξ, a, b)) = 0 := by
    obtain ⟨c, d, he⟩ := Ideal.mem_span_pair.mp h
    rw [← he, map_add, map_mul, map_mul, hl, hr', mul_zero, mul_zero, add_zero]
  let L := (D.residueTestMatrix i).map (rename
    (Sum.inl : RepVar (D.dimension i) → RepVar (D.dimension i) ⊕ RepVar (D.dimension j)))
  let T := (D.residueTestMatrix j).map (rename
    (Sum.inr : RepVar (D.dimension j) → RepVar (D.dimension i) ⊕ RepVar (D.dimension j)))
  have he : (L.adjugate * D.rawExtensionMatrix i j ξ * T.adjugate).map φ =
      (M.adjugate * H * N.adjugate).map ρ := by
    rw [Matrix.map_adjugate_extension_residue, Matrix.map_adjugate_extension_residue,
      D.map_residueTestMatrix_of_specialization i U Sum.inl ρ φ ht (fun l ↦ hu (.inl l)),
      D.map_residueTestMatrix_of_specialization j V Sum.inr ρ φ ht (fun l ↦ hu (.inr l)),
      D.extension_specialization i j ρ φ ξ]
  change ((M.adjugate * H * N.adjugate).map ρ) a b = 0
  rw [← he]
  exact hzero

end StretchedLRFiniteness.Skeleton.TestDecomposition
