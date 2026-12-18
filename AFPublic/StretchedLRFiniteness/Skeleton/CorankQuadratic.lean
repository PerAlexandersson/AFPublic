/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CorankTwo
public import Mathlib.Algebra.Polynomial.Eval.Defs
import AFPublic.Shared.LinearAlgebra.Matrix.KernelCoefficient
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.CoordinateBases
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HomParameterLinear
import Mathlib.Tactic

/-!
# The quadratic term of a Schofield determinant in corank two

For the common-base calculation in `local-extension-blocks-and-residues`
we evaluate the determinant on actual target lines. In two suitable
directions the quadratic term is a nonzero multiple of the product
of the two parameters.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Module Polynomial

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The Schofield determinant at a fixed source, along a line in the target. -/
@[expose] def targetDetLine (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B Y : CoordRep k Q b) : k[X] :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ C (arrowCoords a a k A i))
    (fun j ↦ C (arrowCoords b b k B j) + X * C (arrowCoords b b k Y j)))
    (schofieldDetPoly a b τ)

theorem eval_targetDetLine (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B Y : CoordRep k Q b) (t : k) :
    (targetDetLine τ A B Y).eval t = schofieldDet τ A (B + t • Y) := by
  rw [schofieldDet_eq_aeval, targetDetLine, ← coe_evalRingHom, MvPolynomial.map_aeval,
    MvPolynomial.aeval_eq_eval₂Hom]
  congr 2
  · exact Subsingleton.elim _ _
  funext i
  rcases i with i | i
  · simp [coords]
  simp only [coords, X_mul_C, Sum.elim_inr, coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X]
  erw [map_add, map_smul]
  simp [mul_comm]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The Hom differential is affine along a line of target representations. -/
theorem homDifferential_line (A : CoordRep k Q a) (B Y : CoordRep k Q b) (t : k) :
    homDifferential A (B + t • Y) =
      homDifferential A B + t • homDifferential 0 Y := by
  change Reduction.homDifferentialParameters (A, B + t • Y) =
    Reduction.homDifferentialParameters (A, B) +
      t • Reduction.homDifferentialParameters ((0 : CoordRep k Q a), Y)
  rw [show (A, B + t • Y) = (A, B) + t • ((0 : CoordRep k Q a), Y) by simp,
    map_add, map_smul]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem det_two_variations (A : CoordRep k Q a) (B Y Z : CoordRep k Q b)
    (F : Basis (Fin 2) k (homSpace A B)) (G : Basis (Fin 2) k (extSpace A B))
    (h₁ : (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Y)) = G 0)
    (h₂ : (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Y)) = 0)
    (h₃ : (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Z)) = 0)
    (h₄ : (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Z)) = G 1)
    (s t : k) :
    (LinearMap.toMatrix F G ((homDifferential A B).range.mkQ.comp
      ((homDifferential 0 (s • Y + t • Z)).comp (homSpace A B).subtype))).det = s * t := by
  let T (f : homSpace A B) :=
    (homDifferential A B).range.mkQ.comp (markedDifferential f.val)
  have he (f : homSpace A B) :
      (homDifferential A B).range.mkQ (homDifferential 0 (s • Y + t • Z) f.val) =
        s • T f (0, Y) + t • T f (0, Z) := by
    change T f (0, s • Y + t • Z) = _
    rw [show ((0 : CoordRep k Q a), s • Y + t • Z) = s • (0, Y) + t • (0, Z) by simp,
      map_add, map_smul, map_smul]
  change T (F 0) (0, Y) = _ at h₁
  change T (F 1) (0, Y) = _ at h₂
  change T (F 0) (0, Z) = _ at h₃
  change T (F 1) (0, Z) = _ at h₄
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    he, h₁, h₂, h₃, h₄, smul_zero, zero_add, add_zero]
  simp

/-- At an algebraically independent source in corank two, two target
directions give distinct linear factors in the quadratic term. -/
theorem targetDetLine_quadratic_of_corank_two_moving
    {K : Type} [Field K] [CharZero K] [Algebra K k] [IsAlgClosed k]
    (τ : AIdx a b ≃ VIdx a b) {A : CoordRep k Q a} {B : CoordRep k Q b}
    (ha : AlgebraicIndependent K (arrowCoords a a k A)) (hc : pairCodim A B ≤ 2)
    (h : SubquotientNonneg A B) (hd : finrank k (homSpace A B) = 2) :
    ∃ (Y Z : CoordRep k Q b) (u : kˣ), ∀ s t : k,
      let p := targetDetLine τ A B (s • Y + t • Z)
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t) := by
  classical
  have he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0 := by
    rw [← card_VIdx_sub_card_AIdx, Fintype.card_congr τ]
    exact sub_self _
  obtain ⟨F, G, Y, Z, h₁, h₂, h₃, h₄⟩ :=
    target_diagonal_of_corank_two_moving ha hc h he hd
  obtain ⟨d, e, hde⟩ := exists_schofield_bases k τ
  obtain ⟨u, hu⟩ := LinearMap.exists_unit_kernel_coefficient d e (homDifferential A B) F G
  refine ⟨Y, Z, u, fun s t ↦ ?_⟩
  let R := s • Y + t • Z
  obtain ⟨hl, hm⟩ := hu (homDifferential 0 R) (targetDetLine τ A B R) (fun z ↦ by
    rw [eval_targetDetLine, hde, homDifferential_line])
  refine ⟨hl 0 (by decide), hl 1 (by decide), hm.trans ?_⟩
  exact congrArg (u.val * ·) (det_two_variations A B Y Z F G h₁ h₂ h₃ h₄ s t)

/-- In corank two, two actual target directions give a split quadratic
with distinct linear factors in the Schofield determinant. -/
theorem targetDetLine_quadratic_of_corank_two
    {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    [Algebra K k] [Algebra L k] [IsScalarTower K L k] [IsAlgClosed k]
    (τ : AIdx a b ≃ VIdx a b) {A : CoordRep k Q a} {B : CoordRep k Q b}
    {ι : Type} [Fintype ι] {j : ι → RepVar b}
    (ha : AlgebraicIndependent L (arrowCoords a a k A))
    (hb : Set.range (arrowCoords b b k B) ⊆ Set.range (algebraMap L k))
    (hi : AlgebraicIndependent K (arrowCoords b b k B ∘ j))
    (hj : Fintype.card (RepVar b) ≤ Fintype.card ι + 2)
    (h : SubquotientNonneg A B) (hd : finrank k (homSpace A B) = 2) :
    ∃ (Y Z : CoordRep k Q b) (u : kˣ), ∀ s t : k,
      let p := targetDetLine τ A B (s • Y + t • Z)
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t) :=
  targetDetLine_quadratic_of_corank_two_moving τ
    (AlgebraicIndependent.restrictScalars (algebraMap K L).injective ha)
    (pairCodim_le_two_of_target ha hb hi hj) h hd

end StretchedLRFiniteness.Skeleton
