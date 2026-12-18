/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OppositeGeneration
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayPoles
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtensionTrace

/-!
# Adjugate blocks as covariant values

The polynomial adjugate transforms on the whole representation space, including
points where the Schofield matrix is singular.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial Matrix

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

open Classical in
private theorem copyAdjugate_gauge (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep ℂ Q.Vertex a) (W : CoordRep ℂ Q.Vertex b)
    (g : GaugeGroup ℂ Q.Vertex (fun i ↦ Fin (b i) → ℂ))
    (Y : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → ℂ) :
    copyAdjugate τ A (g • W) (fun d ↦ g (arrowCopyVertex d) (Y d)) =
      fun c ↦ χ_right a g • g c.1 (copyAdjugate τ A W Y c) := by
  let e := (vertexCoords a b ℂ).trans (LinearEquiv.funCongrLeft ℂ ℂ τ)
  let v := (copyVertexCoords ℂ a b).trans (LinearEquiv.funCongrLeft ℂ ℂ τ)
  let f := arrowCoords a b ℂ
  let u : GaugeGroup ℂ Q.Vertex (fun i ↦ Fin (a i) → ℂ) := 1
  let L := (f.toLinearMap.comp (arrowChange u⁻¹ g).toLinearMap).comp f.symm.toLinearMap
  let R := (e.toLinearMap.comp (familyChange u g⁻¹).toLinearMap).comp e.symm.toLinearMap
  let X := LinearMap.toMatrix' L
  let T := LinearMap.toMatrix' R
  let M (U : CoordRep ℂ Q.Vertex b) := (diffMatrix A U).submatrix id τ
  have hg := square_gauge_coordinates τ g
  have hd : X.det * T.det = χ_right a g := hg.1
  have hM : M (g • W) = X * M W * T := hg.2 A W
  have hX : X *ᵥ copyArrowCoords ℂ a b Y =
      copyArrowCoords ℂ a b (fun d ↦ g (arrowCopyVertex d) (Y d)) := by
    change (LinearMap.toMatrix' L) *ᵥ _ = _
    rw [LinearMap.toMatrix'_mulVec]
    have hY : arrowColumns a b (f.symm (copyArrowCoords ℂ a b Y)) = Y :=
      (arrowColumns a b).apply_symm_apply Y
    funext j
    rcases j with ⟨⟨i, j, ξ⟩, r, s⟩
    have hj := congrFun hY ⟨⟨i, j, ξ⟩, s⟩
    rw [arrowColumns_apply] at hj
    change arrowColumns a b (arrowChange u⁻¹ g (f.symm (copyArrowCoords ℂ a b Y)))
      ⟨⟨i, j, ξ⟩, s⟩ r = g j (Y ⟨⟨i, j, ξ⟩, s⟩) r
    rw [arrowColumns_apply, arrowChange_apply]
    change g j (f.symm (copyArrowCoords ℂ a b Y) i j ξ (Pi.single s 1)) r = _
    rw [hj]
  have hT (V : ∀ c : VertexCopy a, Fin (b c.1) → ℂ) :
      T *ᵥ v V = v (fun c ↦ g⁻¹ c.1 (V c)) := by
    change (LinearMap.toMatrix' R) *ᵥ _ = _
    rw [LinearMap.toMatrix'_mulVec]
    have hcoord (F : VertexMaps ℂ Q.Vertex (fun i ↦ Fin (a i) → ℂ)
        (fun i ↦ Fin (b i) → ℂ)) : e F = v (vertexColumns a b F) := rfl
    have hV : vertexColumns a b (e.symm (v V)) = V := by
      apply v.injective
      rw [← hcoord, LinearEquiv.apply_symm_apply]
    change e (familyChange u g⁻¹ (e.symm (v V))) = _
    rw [hcoord]
    congr 1
    funext c
    rcases c with ⟨i, s⟩
    have hi := congrFun hV ⟨i, s⟩
    rw [vertexColumns_apply] at hi
    rw [vertexColumns_apply, familyChange_apply]
    change g⁻¹ i (e.symm (v V) i (Pi.single s 1)) = _
    rw [hi]
  have hAdj : T * ((M (g • W)).adjugate * X) = χ_right a g • (M W).adjugate := by
    rw [hM, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc
      _ = (T * T.adjugate) * (M W).adjugate * (X.adjugate * X) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_one, smul_smul, hd]
  have hcopy (U : CoordRep ℂ Q.Vertex b)
      (Z : ∀ d : ArrowCopy a, Fin (b (arrowCopyVertex d)) → ℂ) :
      v (copyAdjugate τ A U Z) = (M U).adjugate *ᵥ copyArrowCoords ℂ a b Z := by
    simp only [M, v, copyAdjugate, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply]
  have hvec := congrArg (fun N : Matrix (AIdx a b) (AIdx a b) ℂ ↦
    N *ᵥ copyArrowCoords ℂ a b Y) hAdj
  change (T * ((M (g • W)).adjugate * X)) *ᵥ copyArrowCoords ℂ a b Y =
    (χ_right a g • (M W).adjugate) *ᵥ copyArrowCoords ℂ a b Y at hvec
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, Matrix.smul_mulVec,
    ← hcopy, ← hcopy, hT, ← map_smul] at hvec
  have he := v.injective hvec
  funext c
  have hc := congrFun he c
  change (g c.1).symm (copyAdjugate τ A (g • W)
    (fun d ↦ g (arrowCopyVertex d) (Y d)) c) = χ_right a g • copyAdjugate τ A W Y c at hc
  simpa only [map_smul, LinearEquiv.apply_symm_apply] using congrArg (g c.1) hc

open Classical in
/-- Every adjugate block is the value of a polynomial covariant of twist one. -/
theorem CovariantValue.adjugate (τ : AIdx a b ≃ VIdx a b) (A : CoordRep ℂ Q.Vertex a)
    (B : CoordRep ℂ Q.Vertex b) (c : VertexCopy a) (d : ArrowCopy a) :
    CovariantValue a B 1 (adjugateBlock τ A B c d) := by
  let j := arrowCopyVertex d
  let R := MvPolynomial (RepVar b) ℂ
  let M := (rightSchofieldMatrix τ A).adjugate
  let input (s : Fin (b j)) : AIdx a b → R :=
    C ∘ copyArrowCoords ℂ a b (Pi.single d (Pi.single s 1))
  let K : Matrix (Fin (b c.1)) (Fin (b j)) R :=
    Matrix.of fun r s ↦ (M *ᵥ input s) (τ.symm ⟨c.1, r, c.2⟩)
  let P := arrowBlockMatrix R b j c.1 K
  have hP (W : CoordRep ℂ Q.Vertex b) :
      P.map (eval (arrowCoords b b ℂ W)) =
        totalVertexMatrix ℂ b (adjugateBlock τ A W c d) := by
    let φ := eval (arrowCoords b b ℂ W)
    let S := (LinearMap.proj c).comp ((copyAdjugate τ A W).comp
      (LinearMap.single ℂ (fun q : ArrowCopy a ↦ Fin (b (arrowCopyVertex q)) → ℂ) d))
    have hM : M.map φ = ((diffMatrix A W).submatrix id τ).adjugate := by
      rw [← eval_rightSchofieldMatrix]
      exact φ.map_adjugate _
    have hK (s : Fin (b j)) :
        (K.map φ).mulVecLin (Pi.single s 1) = S (Pi.single s 1) := by
      have hv : φ ∘ input s = copyArrowCoords ℂ a b (Pi.single d (Pi.single s 1)) := by
        funext q
        exact eval_C _
      funext r
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      change φ ((M *ᵥ input s) (τ.symm ⟨c.1, r, c.2⟩)) =
        (((diffMatrix A W).submatrix id τ).adjugate *ᵥ
          copyArrowCoords ℂ a b (Pi.single d (Pi.single s 1))) (τ.symm ⟨c.1, r, c.2⟩)
      rw [RingHom.map_mulVec, hM, hv]
    have hS : (K.map φ).mulVecLin = S := by
      apply LinearMap.pi_ext
      intro s z
      have hz : (Pi.single s z : Fin (b j) → ℂ) = z • Pi.single s 1 := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [hz, map_smul, map_smul, hK]
    change (arrowBlockMatrix R b j c.1 K).map φ = _
    rw [map_arrowBlockMatrix]
    change totalVertexMatrix ℂ b (arrowBlockEnd ℂ b j c.1 (K.map φ)) = _
    apply congrArg (totalVertexMatrix ℂ b)
    apply LinearMap.ext
    intro x
    change (Pi.single c.1 ((K.map φ).mulVecLin (x j)) : ∀ i : Q.Vertex, Fin (b i) → ℂ) =
      Pi.single c.1 (S (x j))
    rw [hS]
  refine ⟨P, hP B, ?_⟩
  intro W g x
  rw [hP, hP, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, pow_one]
  have hy : (fun q ↦ g (arrowCopyVertex q)
      ((Pi.single d (x j) : ∀ q : ArrowCopy a, Fin (b (arrowCopyVertex q)) → ℂ) q)) =
        Pi.single d (g j (x j)) := by
    funext q
    by_cases h : q = d
    · subst q
      simp [j]
    · simp [Pi.single_eq_of_ne h]
  simp only [adjugateBlock, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
  change Pi.single c.1 (copyAdjugate τ A (g • W) (Pi.single d (g j (x j))) c) =
    fun i ↦ χ_right a g • g i
      ((Pi.single c.1 (copyAdjugate τ A W (Pi.single d (x j)) c) :
        ∀ l : Q.Vertex, Fin (b l) → ℂ) i)
  rw [← hy, copyAdjugate_gauge]
  funext i
  by_cases h : i = c.1
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

end StretchedLRFiniteness.Skeleton
