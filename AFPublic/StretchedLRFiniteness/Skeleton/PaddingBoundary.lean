/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Padding a polynomial boundary by direct sums -/

public section

noncomputable section

namespace Quiver.RepSpace

open Matrix MvPolynomial Reduction

private theorem boundary_submatrix {R m n p q m' n' p' q' : Type} [CommRing R]
    [Fintype n] [Fintype p] [Fintype n'] [Fintype p'] (r : R)
    (A : Matrix m n R) (B : Matrix p q R) (H : Matrix m q R)
    (er : m' ≃ m) (ec : n' ≃ n) (fr : p' ≃ p) (fc : q' ≃ q)
    (h : ∃ (S : Matrix n q R) (T : Matrix m p R), r • H = A * S + T * B) :
    ∃ (S : Matrix n' q' R) (T : Matrix m' p' R),
      r • H.submatrix er fc = A.submatrix er ec * S + T * B.submatrix fr fc := by
  obtain ⟨S, T, h⟩ := h
  refine ⟨S.submatrix ec fc, T.submatrix er fr, ?_⟩
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  exact congrArg (fun M ↦ M.submatrix er fc) h

variable {k Q : Type} [Field k] [Quiver.{0} Q] [Fintype Q] {a c b : Q → ℕ}

private def rectangularRightMatrix (U : CoordRep k Q a) :
    Matrix (AIdx a b) (VIdx a b) (MvPolynomial (RepVar b) k) :=
  (diffMatrixPoly a b).map (rightSpecialization U)

private theorem eval_rectangularRightMatrix (U : CoordRep k Q a) (Y : CoordRep k Q b) :
    (rectangularRightMatrix U).map (eval (arrowCoords b b k Y)) = diffMatrix U Y := by
  rw [diffMatrix_eq_aeval]
  ext i j
  exact eval_rightSpecialization U Y _

private theorem rectangularRightMatrix_coordProd [Infinite k]
    (U : CoordRep k Q a) (W : CoordRep k Q c) :
    (rectangularRightMatrix (coordProd U W)).submatrix
        (arrowSumLeftEquiv a c b).symm (vertexSumLeftEquiv a c b).symm =
      fromBlocks (rectangularRightMatrix U) 0 0 (rectangularRightMatrix W) := by
  apply Matrix.ext
  intro i j
  apply MvPolynomial.funext
  intro x
  let Y : CoordRep k Q b := (arrowCoords b b k).symm x
  have hx : arrowCoords b b k Y = x := LinearEquiv.apply_symm_apply _ _
  have h := diffMatrix_coordProd_left U W Y
  rw [← eval_rectangularRightMatrix (coordProd U W) Y, ← eval_rectangularRightMatrix U Y,
    ← eval_rectangularRightMatrix W Y, hx, submatrix_map] at h
  rw [← Matrix.map_zero (eval x) (map_zero (eval x)),
    ← Matrix.map_zero (eval x) (map_zero (eval x)), ← fromBlocks_map] at h
  exact congrArg (fun M ↦ M i j) h

set_option backward.isDefEq.respectTransparency false in
/-- A boundary continues to hold after padding the two sources by direct sums. -/
theorem padded_boundary [Infinite k] [∀ i j : Q, Fintype (i ⟶ j)] {d e : Q → ℕ}
    (U : CoordRep k Q a) (V : CoordRep k Q d) (W : CoordRep k Q c) (Z : CoordRep k Q e)
    (τ : AIdx a b ≃ VIdx a b) (υ : AIdx d b ≃ VIdx d b)
    (σ : AIdx (a + c) b ≃ VIdx (a + c) b) (δ : AIdx (d + e) b ≃ VIdx (d + e) b)
    (η : ArrowMaps k Q (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (d i) → k))
    (ξ : ArrowMaps k Q (fun i ↦ Fin ((a + c) i) → k) (fun i ↦ Fin ((d + e) i) → k))
    (he : (extensionMatrix (b := b) ξ).submatrix
        (arrowSumLeftEquiv a c b).symm (vertexSumLeftEquiv d e b).symm =
      fromBlocks (extensionMatrix η) 0 0 0)
    (r : MvPolynomial (RepVar b) k)
    (h : ∃ S T : Matrix (AIdx a b) (AIdx d b) (MvPolynomial (RepVar b) k),
      r • ((extensionMatrix η).submatrix id υ).map C =
        rightSchofieldMatrix τ U * S + T * rightSchofieldMatrix υ V) :
    ∃ S T : Matrix (AIdx (a + c) b) (AIdx (d + e) b) (MvPolynomial (RepVar b) k),
      r • ((extensionMatrix ξ).submatrix id δ).map C =
        rightSchofieldMatrix σ (coordProd U W) * S +
          T * rightSchofieldMatrix δ (coordProd V Z) := by
  let M := rectangularRightMatrix (b := b) U
  let N := rectangularRightMatrix (b := b) V
  let H : Matrix (AIdx a b) (VIdx d b) (MvPolynomial (RepVar b) k) :=
    (extensionMatrix η).map C
  change ∃ S T, r • H.submatrix id υ = M.submatrix id τ * S + T * N.submatrix id υ at h
  have h₀ : ∃ S T, r • H = M * S + T * N := by
    have hh := boundary_submatrix r (M.submatrix id τ) (N.submatrix id υ) (H.submatrix id υ)
      (Equiv.refl _) τ.symm (Equiv.refl _) υ.symm h
    simpa only [Equiv.coe_refl, submatrix_submatrix, Function.id_comp, Equiv.self_comp_symm,
      submatrix_id_id] using hh
  let A := rectangularRightMatrix (b := b) (coordProd U W)
  let B := rectangularRightMatrix (b := b) (coordProd V Z)
  let G : Matrix (AIdx (a + c) b) (VIdx (d + e) b) (MvPolynomial (RepVar b) k) :=
    (extensionMatrix ξ).map C
  let ar := arrowSumLeftEquiv a c b
  let ac := vertexSumLeftEquiv a c b
  let br := arrowSumLeftEquiv d e b
  let bc := vertexSumLeftEquiv d e b
  have hA : A.submatrix ar.symm ac.symm = fromBlocks M 0 0 (rectangularRightMatrix W) :=
    rectangularRightMatrix_coordProd U W
  have hB : B.submatrix br.symm bc.symm = fromBlocks N 0 0 (rectangularRightMatrix Z) :=
    rectangularRightMatrix_coordProd V Z
  have hG : G.submatrix ar.symm bc.symm = fromBlocks H 0 0 0 := by
    change ((extensionMatrix ξ).map C).submatrix _ _ = _
    erw [submatrix_map, he, fromBlocks_map]
    simp only [H, Matrix.map_zero _ (map_zero (C (σ := RepVar b)))]
  have hsplit : ∃ S T, r • G.submatrix ar.symm bc.symm =
      A.submatrix ar.symm ac.symm * S + T * B.submatrix br.symm bc.symm := by
    obtain ⟨S, T, hST⟩ := h₀
    refine ⟨fromBlocks S 0 0 0, fromBlocks T 0 0 0, ?_⟩
    simp only [hA, hB, hG, fromBlocks_smul, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, fromBlocks_add, smul_zero, hST]
  have hc : ac.symm ∘ (σ.trans ac) = σ := funext fun j ↦ ac.symm_apply_apply (σ j)
  have hd : bc.symm ∘ (δ.trans bc) = δ := funext fun j ↦ bc.symm_apply_apply (δ j)
  have hh := boundary_submatrix r (A.submatrix ar.symm ac.symm) (B.submatrix br.symm bc.symm)
    (G.submatrix ar.symm bc.symm) ar (σ.trans ac) br (δ.trans bc) hsplit
  change ∃ S T, r • G.submatrix id δ = A.submatrix id σ * S + T * B.submatrix id δ
  simpa only [submatrix_submatrix, Equiv.symm_comp_self, hc, hd] using! hh

end Quiver.RepSpace
