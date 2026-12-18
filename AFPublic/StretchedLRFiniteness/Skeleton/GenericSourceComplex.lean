/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DeterminantIncidence
public import AFPublic.Shared.LinearAlgebra.Matrix.RawExtensionHomotopy
public import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The boundary complex for two independent generic sources -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

/-- The target ring over the function field of two sources. -/
abbrev TwoSourceRing (a b : Q.Vertex → ℕ) :=
  MvPolynomial (RepVar b) (FractionRing (MvPolynomial (RepVar a ⊕ RepVar a) ℂ))

open Classical in
/-- The Schofield matrix with source entries taken from the indicated block. -/
@[expose] def genericSourceMatrix (τ : AIdx a b ≃ VIdx a b)
    (ι : RepVar a → RepVar a ⊕ RepVar a) :
    Matrix (AIdx a b) (AIdx a b) (TwoSourceRing a b) :=
  let φ : MvPolynomial (RepVar a ⊕ RepVar b) ℤ →+* TwoSourceRing a b :=
    genericOuter.comp ((rename ι).toRingHom.comp
      ((sumAlgEquiv ℂ (RepVar a) (RepVar b)).toRingHom.comp (map (Int.castRingHom ℂ))))
  φ.mapMatrix ((diffMatrixPoly a b).submatrix id τ)

open Classical in
/-- The determinant agrees with the corresponding generic equation. -/
theorem genericSourceMatrix_det (τ : AIdx a b ≃ VIdx a b)
    (ι : RepVar a → RepVar a ⊕ RepVar a) :
    (genericSourceMatrix τ ι).det = genericOuter (rename ι (sourceEquation τ)) := by
  unfold genericSourceMatrix
  rw [← RingHom.map_det]
  rfl

open Classical in
/-- A nonempty chart and no fixed target divisor suffice for the generic pair. -/
theorem genericSourceMatrix_pair_of_gcdOne (τ : AIdx a b ≃ VIdx a b)
    (hn : ∃ U, targetDeterminant τ U ≠ 0) (hg : characterGcdOne b (eulerWeightLeft a)) :
    let A := genericSourceMatrix τ Sum.inl
    let B := genericSourceMatrix τ Sum.inr
    A.det ≠ 0 ∧ B.det ≠ 0 ∧ IsRelPrime A.det B.det := by
  dsimp only
  rw [genericSourceMatrix_det, genericSourceMatrix_det]
  have he : sourceEquation τ ≠ 0 := by
    obtain ⟨U, hU⟩ := hn
    intro hz
    exact hU (by rw [← eval_sourceEquation, hz, map_zero])
  refine ⟨?_, ?_, isRelPrime_genericOuter (sourceEquation_isRelPrime τ hn hg)⟩
  · simpa only [map_zero] using genericOuter_injective.ne
      ((rename_injective (Sum.inl (β := RepVar a)) Sum.inl_injective).ne he)
  · simpa only [map_zero] using genericOuter_injective.ne
      ((rename_injective (Sum.inr (α := RepVar a)) Sum.inr_injective).ne he)

open Classical in
/-- At every positive scale both determinants are nonzero and coprime
in the polynomial ring in the target variables over the two-source field. -/
theorem genericSourceMatrix_pair (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    let A := genericSourceMatrix τm Sum.inl
    let B := genericSourceMatrix τm Sum.inr
    A.det ≠ 0 ∧ B.det ≠ 0 ∧ IsRelPrime A.det B.det :=
  genericSourceMatrix_pair_of_gcdOne τm (exists_chart_of_geometric_ne_zero τm
    (geometric_determinant_squarefree_nsmul τ hp m hm τm).ne_zero)
    (targetGcdOne_nsmul hp.2.2.2.2.2.2.2.1 m)

open Classical in
/-- Joint irreducibility supplies coprimality without reducedness. -/
theorem genericSourceMatrix_pair_of_irreducible (τ : AIdx a b ≃ VIdx a b)
    (ha : Sincere a) (hb : PrimitiveDimension b)
    (hi : Irreducible (determinantPolynomial τ)) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    let A := genericSourceMatrix τm Sum.inl
    let B := genericSourceMatrix τm Sum.inr
    A.det ≠ 0 ∧ B.det ≠ 0 ∧ IsRelPrime A.det B.det :=
  genericSourceMatrix_pair_of_gcdOne τm (exists_chart_of_geometric_ne_zero τm
    (geometric_determinant_irreducible_nsmul τ ha hb hi m hm τm).ne_zero)
    (targetGcdOne_nsmul (targetGcdOne_of_irreducible τ ha hb hi) m)

open Classical in
/-- Equation (6.3) for the actual scaled differentials. Any difference of
splittings of a boundary has a unique homotopy over the target ring. -/
theorem genericSourceMatrix_homotopy (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    let A := genericSourceMatrix τm Sum.inl
    let B := genericSourceMatrix τm Sum.inr
    ∀ P, Matrix.rawMatrixBoundary A B P = 0 ↔ ∃! L, Matrix.rawMatrixHomotopy A B L = P := by
  obtain ⟨hA, _, hc⟩ := genericSourceMatrix_pair τ hp m hm τm
  exact Matrix.rawMatrixBoundary_kernel_eq_unique_homotopy _ _ hA hc

open Classical in
/-- A raw class vanishes exactly when all its double-adjugate entries
vanish modulo the two generic equations. -/
theorem genericSourceMatrix_boundary_iff (τ : AIdx a b ≃ VIdx a b)
    (hp : Pair.IsReduced ⟨Q, a, b⟩) (m : ℕ) (hm : 0 < m)
    (τm : AIdx (m • a) b ≃ VIdx (m • a) b) :
    let A := genericSourceMatrix τm Sum.inl
    let B := genericSourceMatrix τm Sum.inr
    ∀ H, (∀ i j, (A.adjugate * H * B.adjugate) i j ∈ Ideal.span {A.det, B.det}) ↔
      ∃ S T, H = A * S + T * B := by
  obtain ⟨hA, hB, hc⟩ := genericSourceMatrix_pair τ hp m hm τm
  exact Matrix.double_adjugate_mem_pair_iff _ _ hA hB hc

end StretchedLRFiniteness.Skeleton
