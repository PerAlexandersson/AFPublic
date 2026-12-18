/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayBlockMatrices
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateResidue
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection

/-!
# Polynomial extension of Schofield inverse blocks

A linear functional of an inverse block extends to the source affine space
if its adjugate numerator vanishes on the squarefree Schofield hypersurface.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- The Schofield adjugate as a map from arrow copies to vertex copies. -/
@[expose] def copyAdjugate {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    (∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k) →ₗ[k]
      (∀ c : VertexCopy a, Fin (b c.1) → k) :=
  (copyVertexCoords k a b).symm.toLinearMap.comp
    ((LinearEquiv.funCongrLeft k k τ).symm.toLinearMap.comp
      ((Matrix.mulVecLin ((diffMatrix A B).submatrix id τ).adjugate).comp
        (copyArrowCoords k a b).toLinearMap))

open Classical in
/-- On the determinant open, the adjugate is the determinant times the inverse. -/
theorem copyAdjugate_eq_det_smul {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (h : schofieldDet τ A B ≠ 0)
    (Y : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k) :
    copyAdjugate τ A B Y = schofieldDet τ A B • (schofieldColumnEquiv τ A B h).symm Y := by
  let F := (schofieldColumnEquiv τ A B h).symm Y
  let M := (diffMatrix A B).submatrix id τ
  have hM : M *ᵥ (copyVertexCoords k a b F ∘ τ) = copyArrowCoords k a b Y := by
    simpa only [M, F, LinearEquiv.apply_symm_apply] using
      diffMatrix_mulVec_copyVertexCoords τ A B h F
  apply (copyVertexCoords k a b).injective
  apply (LinearEquiv.funCongrLeft k k τ).injective
  simp only [copyAdjugate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, map_smul]
  change M.adjugate *ᵥ copyArrowCoords k a b Y =
    M.det • (copyVertexCoords k a b F ∘ τ)
  rw [← hM, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

open Classical in
/-- On the determinant zero locus, any nonzero adjugate value spans the adjugate image. -/
theorem copyAdjugate_proportional {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) (h : schofieldDet τ A B = 0)
    (Y Z : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k)
    (hy : copyAdjugate τ A B Y ≠ 0) :
    ∃ t : k, copyAdjugate τ A B Z = t • copyAdjugate τ A B Y := by
  let M := (diffMatrix A B).submatrix id τ
  let P := M.adjugate.mulVecLin
  let E := (LinearEquiv.funCongrLeft k k τ).symm.trans (copyVertexCoords k a b).symm
  have he (W : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k) :
      copyAdjugate τ A B W = E (P (copyArrowCoords k a b W)) := rfl
  have hdet : M.det = 0 := h
  have hne : M.adjugate ≠ 0 := by
    intro hz
    apply hy
    rw [he]
    change E (M.adjugate *ᵥ copyArrowCoords k a b Y) = 0
    rw [hz, Matrix.zero_mulVec, map_zero]
  have hcorank := Matrix.rank_add_one_eq_card_of_det_eq_zero_adjugate_ne_zero M hdet hne
  have hr : Module.finrank k (LinearMap.range P) = 1 := by
    change Module.finrank k (LinearMap.range M.adjugate.mulVecLin) = 1
    rw [Matrix.range_adjugate_eq_ker_of_corank_one M hdet hcorank,
      Matrix.finrank_ker_mulVecLin_of_corank_one M hcorank]
  let u : LinearMap.range P := ⟨_, LinearMap.mem_range_self P (copyArrowCoords k a b Y)⟩
  let v : LinearMap.range P := ⟨_, LinearMap.mem_range_self P (copyArrowCoords k a b Z)⟩
  have hu : u ≠ 0 := by
    intro hz
    apply hy
    rw [he]
    change E (u : AIdx a b → k) = 0
    rw [hz]
    exact map_zero E
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hr hu v
  have hval : t • (u : AIdx a b → k) = (v : AIdx a b → k) := congrArg Subtype.val ht
  refine ⟨t, ?_⟩
  rw [he Y, he Z, ← map_smul]
  exact congrArg E hval.symm

private def leftSpecialization {a b : Q → ℕ} (B : CoordRep k Q b) :
    MvPolynomial (RepVar a ⊕ RepVar b) ℤ →+* MvPolynomial (RepVar a) k :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (arrowCoords b b k B i)))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem eval_leftSpecialization {a b : Q → ℕ} (A : CoordRep k Q a)
    (B : CoordRep k Q b) (p : MvPolynomial (RepVar a ⊕ RepVar b) ℤ) :
    MvPolynomial.eval (arrowCoords a a k A) (leftSpecialization B p) =
      MvPolynomial.aeval (coords A B) p := by
  rw [leftSpecialization, MvPolynomial.map_eval₂Hom]
  congr 1
  ext i
  · simp
  · cases i <;> simp [coords]

open Classical in
/-- A fixed linear functional of an adjugate value is polynomial in the source entries. -/
theorem exists_adjugate_numerator {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (B : CoordRep k Q b) (Y : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → k)
    (c : VertexCopy a) (L : (Fin (b c.1) → k) →ₗ[k] k) :
    ∃ n : MvPolynomial (RepVar a) k, ∀ A : CoordRep k Q a,
      MvPolynomial.eval (arrowCoords a a k A) n = L (copyAdjugate τ A B Y c) := by
  let M := ((diffMatrixPoly a b).submatrix id τ).map (leftSpecialization B)
  let v : AIdx a b → MvPolynomial (RepVar a) k := MvPolynomial.C ∘ copyArrowCoords k a b Y
  refine ⟨∑ r : Fin (b c.1), MvPolynomial.C (L (Pi.single r 1)) *
    (M.adjugate *ᵥ v) (τ.symm ⟨c.1, r, c.2⟩), ?_⟩
  intro A
  let φ := MvPolynomial.eval (arrowCoords a a k A)
  have hM : M.map φ = (diffMatrix A B).submatrix id τ := by
    rw [diffMatrix_eq_aeval]
    ext i j
    exact eval_leftSpecialization A B _
  have hadj : M.adjugate.map φ = (M.map φ).adjugate := φ.map_adjugate M
  have hC (r : k) : φ (MvPolynomial.C r) = r := MvPolynomial.eval_C _
  have hv : φ ∘ v = copyArrowCoords k a b Y := funext fun _ ↦ hC _
  have hnum (r : Fin (b c.1)) :
      φ ((M.adjugate *ᵥ v) (τ.symm ⟨c.1, r, c.2⟩)) =
        copyAdjugate τ A B Y c r := by
    change _ = (((diffMatrix A B).submatrix id τ).adjugate *ᵥ copyArrowCoords k a b Y)
      (τ.symm ⟨c.1, r, c.2⟩)
    rw [RingHom.map_mulVec, hadj, hM, hv]
  change φ _ = _
  simp only [map_sum, map_mul, hC, hnum]
  let x := copyAdjugate τ A B Y c
  change (∑ r : Fin (b c.1), L (Pi.single r 1) * x r) = L x
  have hx : (∑ r : Fin (b c.1), x r • (Pi.single r 1 : Fin (b c.1) → k)) = x := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, LinearMap.sum_single_apply]
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg L hx

variable [IsAlgClosed k] [DecidableEq Q] [∀ i j : Q, DecidableEq (i ⟶ j)]

/-- A block functional whose adjugate numerator vanishes at every Schofield zero
is polynomial on the determinant open when the source determinant is squarefree. -/
theorem exists_polynomial_of_vanishing_adjugate {a b : Q → ℕ} (τ : AIdx a b ≃ VIdx a b)
    (B : CoordRep k Q b) (hs : Squarefree (schofieldPolyLeft τ B))
    (c : VertexCopy a) (d : ArrowCopy a) (y : Fin (b (arrowCopyVertex d)) → k)
    (L : (Fin (b c.1) → k) →ₗ[k] k)
    (hz : ∀ A : CoordRep k Q a, schofieldDet τ A B = 0 →
      L (copyAdjugate τ A B (Pi.single d y) c) = 0) :
    ∃ p : MvPolynomial (RepVar a) k, ∀ (A : CoordRep k Q a) (h : schofieldDet τ A B ≠ 0),
      MvPolynomial.eval (arrowCoords a a k A) p =
        L ((schofieldColumnEquiv τ A B h).symm (Pi.single d y) c) := by
  classical
  obtain ⟨n, hn⟩ := exists_adjugate_numerator τ B (Pi.single d y) c L
  let I := Ideal.span {schofieldPolyLeft τ B}
  have hI : I.IsRadical := isRadical_iff_span_singleton.mp hs.isRadical
  have hvan : n ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    let A := (arrowCoords a a k).symm x
    have hA : arrowCoords a a k A = x := (arrowCoords a a k).apply_symm_apply x
    have hdet : schofieldDet τ A B = 0 := by
      rw [← eval_schofieldPolyLeft, hA]
      exact hx _ (Ideal.subset_span (Set.mem_singleton _))
    rw [← hA]
    exact (hn A).trans (hz A hdet)
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hvan
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hvan
  refine ⟨p, fun A h ↦ mul_left_cancel₀ h ?_⟩
  have he := hn A
  rw [hp, map_mul, eval_schofieldPolyLeft, copyAdjugate_eq_det_smul τ A B h,
    Pi.smul_apply, map_smul, smul_eq_mul] at he
  exact he

end Quiver.RepSpace.Reduction
