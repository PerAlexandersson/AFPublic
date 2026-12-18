/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatChart
public import Mathlib.RingTheory.MvPolynomial.Localization
import AFPublic.Shared.LinearAlgebra.Matrix.RankMinors
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! # The diagonal function field of the full extension chart -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type*} [Quiver Q] {a b : Q → ℕ}

abbrev ChartDiagonalVar (a b : Q → ℕ) := RepVar a ⊕ RepVar b
abbrev ChartMovingVar (a b : Q → ℕ) := VIdx a b ⊕ AIdx b a

/-- The diagonal/moving rearrangement retains all original independent variables. -/
@[expose] def chartVariableEquiv :
    ChartVar a b ≃ ChartMovingVar a b ⊕ ChartDiagonalVar a b where
  toFun
    | .inl c => .inl (.inl c)
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr (.inl x)) => .inr (.inr x)
    | .inr (.inr (.inr x)) => .inl (.inr x)
  invFun
    | .inl (.inl c) => .inl c
    | .inl (.inr x) => .inr (.inr (.inr x))
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr x) => .inr (.inr (.inl x))
  left_inv x := by rcases x with x | (x | (x | x)) <;> rfl
  right_inv x := by rcases x with (x | x) | (x | x) <;> rfl

/-- The original chart ring as a polynomial ring over its diagonal coordinate ring. -/
@[expose] def chartCoefficientEquiv (k : Type*) [CommRing k] :
    MvPolynomial (ChartVar a b) k ≃ₐ[k]
      MvPolynomial (ChartMovingVar a b) (MvPolynomial (ChartDiagonalVar a b) k) :=
  (renameEquiv k chartVariableEquiv).trans (sumAlgEquiv k _ _)

/-- Pass to the diagonal fraction field, retaining all graph and extension variables. -/
@[expose] def chartGenericMap (k : Type*) [Field k] :
    MvPolynomial (ChartVar a b) k →+*
      MvPolynomial (ChartMovingVar a b) (FractionRing (MvPolynomial (ChartDiagonalVar a b) k)) :=
  (MvPolynomial.map (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).comp
    (chartCoefficientEquiv k).toRingHom

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The diagonal representations with their original independent arrow variables. -/
@[expose] def chartDiagonalPoint (k : Type*) [CommRing k] :
    ChartPt a b (MvPolynomial (ChartDiagonalVar a b) k) where
  C := 0
  A i j h r s := X (.inl ⟨⟨i, j, h⟩, r, s⟩)
  B i j h r s := X (.inr ⟨⟨i, j, h⟩, r, s⟩)
  X := 0

/-- The same chosen Hom minor in the diagonal polynomial ring. -/
@[expose] def diagonalHomMinor (k : Type*) [CommRing k] (e : AIdx a b ↪ VIdx a b) :
    MvPolynomial (ChartDiagonalVar a b) k := by
  classical
  let p := chartDiagonalPoint (a := a) (b := b) k
  exact ((LinearMap.toMatrix' (matrixDifferential a b _ p.A p.B)).submatrix id e).det

/-- Computing the coefficient rearrangement shows that the Hom minor contains
no graph or extension variables. This is an equality of actual polynomials. -/
theorem chartCoefficientEquiv_diagonalMinor (k : Type*) [CommRing k]
    (e : AIdx a b ↪ VIdx a b) :
    chartCoefficientEquiv k (chartDiagonalMinor k e) = C (diagonalHomMinor k e) := by
  classical
  let f : MvPolynomial (ChartDiagonalVar a b) k →+* MvPolynomial (ChartVar a b) k :=
    eval₂Hom C (fun i => X (chartVariableEquiv.symm (.inr i)))
  let p := chartDiagonalPoint (a := a) (b := b) k
  have hA : (chartPtEquiv (X : ChartVar a b → MvPolynomial (ChartVar a b) k)).A =
      (p.map f).A := by
    funext i j h r s
    change X (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩)) =
      f (X (.inl ⟨⟨i, j, h⟩, r, s⟩))
    simp [f, chartVariableEquiv]
  have hB : (chartPtEquiv (X : ChartVar a b → MvPolynomial (ChartVar a b) k)).B =
      (p.map f).B := by
    funext i j h r s
    change X (.inr (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩))) =
      f (X (.inr ⟨⟨i, j, h⟩, r, s⟩))
    simp [f, chartVariableEquiv]
  have hm : chartDiagonalMinor k e = f (diagonalHomMinor k e) := by
    unfold chartDiagonalMinor
    dsimp only
    rw [hA, hB, matrixDifferential_matrix_map]
    exact (f.map_det _).symm
  have hf : (chartCoefficientEquiv k).toRingHom.comp f = C := by
    apply ringHom_ext
    · intro c
      simp [f, chartCoefficientEquiv, renameEquiv]
    · intro i
      rcases i with i | i <;> simp [f, chartCoefficientEquiv, chartVariableEquiv, renameEquiv]
  rw [hm]
  exact DFunLike.congr_fun hf _

/-- On the diagonal function field, nonvanishing of the chosen diagonal minor
is sufficient. The equality says precisely that the minor has no moving variables. -/
theorem chartGenericMap_flat (k : Type*) [Field k] (e : AIdx a b ↪ VIdx a b)
    (d : MvPolynomial (ChartDiagonalVar a b) k) (hd : d ≠ 0)
    (he : chartCoefficientEquiv k (chartDiagonalMinor k e) = C d) :
    ((chartGenericMap k).comp (eval₂Hom C (chartPoly a b k))).Flat := by
  let D := MvPolynomial (ChartDiagonalVar a b) k
  let P := MvPolynomial (ChartMovingVar a b) D
  let F := FractionRing D
  let L := MvPolynomial (ChartMovingVar a b) F
  let E := (chartCoefficientEquiv (a := a) (b := b) k).toRingEquiv
  let M := (nonZeroDivisors D).map (C : D →+* P)
  let _ : Algebra P L := MvPolynomial.algebraMvPolynomial
  let _ : IsLocalization M L := MvPolynomial.isLocalization (nonZeroDivisors D) F
  let _ : Algebra (MvPolynomial (ChartVar a b) k) L :=
    ((algebraMap P L).comp E.toRingHom).toAlgebra
  let _ : IsLocalization (M.map E.symm) L :=
    IsLocalization.isLocalization_of_base_ringEquiv M L E.symm
  have hm : chartDiagonalMinor k e ∈ M.map E.symm := by
    refine ⟨C d, ?_, ?_⟩
    · exact ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd, rfl⟩
    · apply E.injective
      change E (E.symm (C d)) = E (chartDiagonalMinor k e)
      rw [E.apply_symm_apply]
      exact he.symm
  exact chartMap_flat_of_isLocalization k e (M.map E.symm) hm

/-- The final flatness statement requires only nonvanishing of the actual
maximal diagonal Hom minor. No flatness or moving-coordinate premise remains. -/
theorem chartGenericMap_flat_of_diagonalMinor_ne_zero (k : Type*) [Field k]
    (e : AIdx a b ↪ VIdx a b) (he : diagonalHomMinor k e ≠ 0) :
    ((chartGenericMap k).comp (eval₂Hom C (chartPoly a b k))).Flat :=
  chartGenericMap_flat k e (diagonalHomMinor k e) he
    (chartCoefficientEquiv_diagonalMinor k e)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Generic vanishing of the diagonal Ext differential supplies the minor itself.
This formulation requires no chosen minor or flatness certificate. -/
theorem chartGenericMap_flat_of_surjective_diagonal (k : Type*) [Field k]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (hD : Function.Surjective (matrixDifferential a b
      (FractionRing (MvPolynomial (ChartDiagonalVar a b) k))
      ((chartDiagonalPoint k).map
        (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).A
      ((chartDiagonalPoint k).map
        (algebraMap (MvPolynomial (ChartDiagonalVar a b) k) _)).B)) :
    ((chartGenericMap k).comp (eval₂Hom C (chartPoly a b k))).Flat := by
  classical
  let _ := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  let D := MvPolynomial (ChartDiagonalVar a b) k
  let F := FractionRing D
  let g := algebraMap D F
  let p := (chartDiagonalPoint (a := a) (b := b) k).map g
  let M := LinearMap.toMatrix' (matrixDifferential a b F p.A p.B)
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hD y
    refine ⟨x, ?_⟩
    simpa only [M, LinearMap.toMatrix'_mulVec] using hx
  have hr := Matrix.mulVec_surjective_iff_rank_eq_card.mp hs
  have hi : LinearIndependent F M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row]
    exact hr.symm
  obtain ⟨e, he⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero_of_field.mp hi
  apply chartGenericMap_flat_of_diagonalMinor_ne_zero k e
  intro hz
  apply he
  have hm : g (diagonalHomMinor k e) = (M.submatrix id e).det := by
    dsimp only [M, p]
    rw [matrixDifferential_matrix_map]
    exact g.map_det _
  rw [← hm, hz, map_zero]

end Quiver.RepSpace
