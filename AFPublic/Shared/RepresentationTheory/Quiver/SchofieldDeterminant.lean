/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The coordinate Schofield determinant -/

@[expose] public section

namespace Quiver.RepSpace

universe u v w

variable {Q : Type v} [Quiver.{w} Q]

/-- Matrix-entry indices for the vertex term of the Hom differential. -/
abbrev VIdx (d e : Q → ℕ) := Σ i : Q, Fin (e i) × Fin (d i)

/-- Matrix-entry indices for the arrow term of the Hom differential. -/
abbrev AIdx (d e : Q → ℕ) :=
  Σ a : (Σ i : Q, Σ j : Q, (i ⟶ j)), Fin (e a.2.1) × Fin (d a.1)

/-- Coordinates on the affine space of representations. -/
abbrev RepVar (d : Q → ℕ) := AIdx d d

variable (d e : Q → ℕ)

section Cardinalities

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The two index sets have dimension difference equal to the Euler form. -/
theorem card_VIdx_sub_card_AIdx :
    (Fintype.card (VIdx d e) : ℤ) - Fintype.card (AIdx d e) =
      eulerForm Q (fun i ↦ (d i : ℤ)) (fun i ↦ (e i : ℤ)) := by
  simp only [VIdx, AIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    eulerForm, Nat.cast_sum, Nat.cast_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

end Cardinalities

section Matrices

variable (R : Type u) [CommRing R]

/-- The matrix formula for the differential, over any commutative ring. -/
def matrixDifferential
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    (B : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (e j)) (Fin (e i)) R) :
    (VIdx d e → R) →ₗ[R] (AIdx d e → R) where
  toFun f a :=
    (∑ t, B a.1.1 a.1.2.1 a.1.2.2 a.2.1 t * f ⟨a.1.1, t, a.2.2⟩) -
      ∑ t, f ⟨a.1.2.1, a.2.1, t⟩ * A a.1.1 a.1.2.1 a.1.2.2 t a.2.2
  map_add' f g := by
    ext a
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro t _ <;> ring

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The universal differential over `ℤ`, with independent arrow-entry variables. -/
noncomputable def diffMatrixPoly :
    Matrix (AIdx d e) (VIdx d e) (MvPolynomial (RepVar d ⊕ RepVar e) ℤ) := by
  classical
  exact LinearMap.toMatrix' (matrixDifferential d e _
    (fun i j a r s ↦ MvPolynomial.X (Sum.inl ⟨⟨i, j, a⟩, r, s⟩))
    (fun i j a r s ↦ MvPolynomial.X (Sum.inr ⟨⟨i, j, a⟩, r, s⟩)))

/-- The universal Schofield determinant, with a chosen identification of the two index sets. -/
noncomputable def schofieldDetPoly (τ : AIdx d e ≃ VIdx d e) :
    MvPolynomial (RepVar d ⊕ RepVar e) ℤ := by
  classical
  exact ((diffMatrixPoly d e).submatrix id τ).det

end Matrices

section Coordinates

variable (k : Type u) [Field k]

/-- Flattening the matrices of a family of vertex maps. -/
noncomputable def vertexCoords :
    VertexMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) ≃ₗ[k]
      (VIdx d e → k) where
  toFun f x := LinearMap.toMatrix' (f x.1) x.2.1 x.2.2
  invFun f i := Matrix.toLin' (Matrix.of fun r s ↦ f ⟨i, r, s⟩)
  left_inv f := by
    funext i
    exact Matrix.toLin'_toMatrix' (f i)
  right_inv f := by
    funext x
    change LinearMap.toMatrix' (Matrix.toLin' _) _ _ = _
    simp only [LinearMap.toMatrix'_toLin', Matrix.of_apply]
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

/-- Flattening the matrices of a family of arrow maps. -/
noncomputable def arrowCoords :
    ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) ≃ₗ[k]
      (AIdx d e → k) where
  toFun f x := LinearMap.toMatrix' (f x.1.1 x.1.2.1 x.1.2.2) x.2.1 x.2.2
  invFun f i j a := Matrix.toLin' (Matrix.of fun r s ↦ f ⟨⟨i, j, a⟩, r, s⟩)
  left_inv f := by
    funext i j a
    exact Matrix.toLin'_toMatrix' (f i j a)
  right_inv f := by
    funext x
    change LinearMap.toMatrix' (Matrix.toLin' _) _ _ = _
    simp only [LinearMap.toMatrix'_toLin', Matrix.of_apply]
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

variable {d e k}

/-- The coordinates of two representations in the disjoint sets of universal variables. -/
noncomputable def coords (A : CoordRep k Q d) (B : CoordRep k Q e) :
    RepVar d ⊕ RepVar e → k :=
  Sum.elim (arrowCoords d d k A) (arrowCoords e e k B)

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The matrix of the Hom differential in the standard matrix-entry coordinates. -/
noncomputable def diffMatrix (A : CoordRep k Q d) (B : CoordRep k Q e) :
    Matrix (AIdx d e) (VIdx d e) k := by
  classical
  exact LinearMap.toMatrix' (((arrowCoords d e k).toLinearMap.comp
    (homDifferential A B)).comp (vertexCoords d e k).symm.toLinearMap)

/-- The Schofield determinant with an explicit row-to-column identification. -/
noncomputable def schofieldDet (τ : AIdx d e ≃ VIdx d e)
    (A : CoordRep k Q d) (B : CoordRep k Q e) : k := by
  classical
  exact ((diffMatrix A B).submatrix id τ).det

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Matrix multiplication gives exactly the standard two-term Hom differential. -/
theorem coordinateDifferential_eq (A : CoordRep k Q d) (B : CoordRep k Q e) :
    ((arrowCoords d e k).toLinearMap.comp (homDifferential A B)).comp
      (vertexCoords d e k).symm.toLinearMap =
    matrixDifferential d e k (fun i j a ↦ LinearMap.toMatrix' (A i j a))
      (fun i j a ↦ LinearMap.toMatrix' (B i j a)) := by
  classical
  refine LinearMap.ext fun f ↦ ?_
  funext a
  change LinearMap.toMatrix' ((B a.1.1 a.1.2.1 a.1.2.2).comp
      (Matrix.toLin' (Matrix.of fun r s ↦ f ⟨a.1.1, r, s⟩)) -
    (Matrix.toLin' (Matrix.of fun r s ↦ f ⟨a.1.2.1, r, s⟩)).comp
      (A a.1.1 a.1.2.1 a.1.2.2)) a.2.1 a.2.2 = _
  simp only [map_sub, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    Matrix.sub_apply, Matrix.mul_apply, matrixDifferential, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Evaluating the universal matrix recovers the differential of the chosen pair. -/
theorem diffMatrix_eq_aeval (A : CoordRep k Q d) (B : CoordRep k Q e) :
    diffMatrix A B = (diffMatrixPoly d e).map (MvPolynomial.aeval (coords A B)) := by
  classical
  rw [diffMatrix, coordinateDifferential_eq]
  ext a c
  simp [diffMatrixPoly, LinearMap.toMatrix'_apply, matrixDifferential,
    Pi.single_apply, coords, arrowCoords, apply_ite]

/-- The Schofield determinant is the specialization of an integral universal polynomial. -/
theorem schofieldDet_eq_aeval (τ : AIdx d e ≃ VIdx d e)
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    schofieldDet τ A B = MvPolynomial.aeval (coords A B) (schofieldDetPoly d e τ) := by
  classical
  rw [schofieldDet, diffMatrix_eq_aeval, schofieldDetPoly]
  exact (MvPolynomial.aeval (R := ℤ) (coords A B)).toRingHom.map_det _ |>.symm

/-- The coordinate determinant is the determinant of an endomorphism after identifying indices. -/
theorem schofieldDet_eq_det (τ : AIdx d e ≃ VIdx d e)
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    schofieldDet τ A B = LinearMap.det
      ((((arrowCoords d e k).toLinearMap.comp (homDifferential A B)).comp
        (vertexCoords d e k).symm.toLinearMap).comp
          (LinearEquiv.funCongrLeft k k τ.symm).toLinearMap) := by
  classical
  let t : (AIdx d e → k) ≃ₗ[k] (VIdx d e → k) :=
    LinearEquiv.funCongrLeft k k τ.symm
  let f := (((arrowCoords d e k).toLinearMap.comp (homDifferential A B)).comp
    (vertexCoords d e k).symm.toLinearMap).comp t.toLinearMap
  have hm : LinearMap.toMatrix' f = (diffMatrix A B).submatrix id τ := by
    ext i j
    have ht : t (Pi.single j 1) = Pi.single (τ j) 1 := by
      ext x
      change (Pi.single j (1 : k) : AIdx d e → k) (τ.symm x) =
        (Pi.single (τ j) (1 : k) : VIdx d e → k) x
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    change (arrowCoords d e k) (homDifferential A B
      ((vertexCoords d e k).symm (t (Pi.single j 1)))) i = _
    rw [ht]
    rfl
  exact (congrArg Matrix.det hm.symm).trans (LinearMap.det_toMatrix' f)

/-- The determinant is nonzero exactly when the morphism space vanishes (DW Remark 2.4). -/
theorem schofieldDet_ne_zero_iff (τ : AIdx d e ≃ VIdx d e)
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    schofieldDet τ A B ≠ 0 ↔ homSpace A B = ⊥ := by
  classical
  let t : (AIdx d e → k) ≃ₗ[k] (VIdx d e → k) :=
    LinearEquiv.funCongrLeft k k τ.symm
  let f := (((arrowCoords d e k).toLinearMap.comp (homDifferential A B)).comp
    (vertexCoords d e k).symm.toLinearMap).comp t.toLinearMap
  rw [schofieldDet_eq_det, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
    homSpace, LinearMap.ker_eq_bot, LinearMap.ker_eq_bot]
  change Function.Injective f ↔ Function.Injective (homDifferential A B)
  exact ⟨fun h x y he ↦ by
    apply (vertexCoords d e k).injective
    apply t.symm.injective
    apply h
    simpa [f] using congrArg (arrowCoords d e k) he,
    fun h ↦ (arrowCoords d e k).injective.comp
      (h.comp ((vertexCoords d e k).symm.injective.comp t.injective))⟩

end Coordinates

section DirectSum

variable {k : Type u} [Field k] {d d₁ d₂ e e₁ e₂ : Q → ℕ}

/-- Coordinate direct sum, with each vertex's first summand preceding its second summand. -/
noncomputable def coordProd (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂) :
    CoordRep k Q (fun i ↦ d₁ i + d₂ i) := by
  classical
  exact fun i j a ↦ Matrix.toLin' (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (LinearMap.toMatrix' (A₁ i j a)) 0 0
      (LinearMap.toMatrix' (A₂ i j a))))

@[simp] theorem toMatrix_coordProd (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂)
    (i j : Q) (a : i ⟶ j) :
    LinearMap.toMatrix' (coordProd A₁ A₂ i j a) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (LinearMap.toMatrix' (A₁ i j a)) 0 0
          (LinearMap.toMatrix' (A₂ i j a))) := by
  classical
  exact LinearMap.toMatrix'_toLin' _

@[simp] theorem coordProd_apply_left_left (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂)
    (i j : Q) (a : i ⟶ j) (r : Fin (d₁ j)) (s : Fin (d₁ i)) :
    coordProd A₁ A₂ i j a (Pi.single (Fin.castAdd (d₂ i) s) 1) (Fin.castAdd (d₂ j) r) =
      A₁ i j a (Pi.single s 1) r := by
  change LinearMap.toMatrix' (coordProd A₁ A₂ i j a) _ _ =
    LinearMap.toMatrix' (A₁ i j a) r s
  rw [toMatrix_coordProd]
  simp [Matrix.reindex_apply]

@[simp] theorem coordProd_apply_left_right (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂)
    (i j : Q) (a : i ⟶ j) (r : Fin (d₁ j)) (s : Fin (d₂ i)) :
    coordProd A₁ A₂ i j a (Pi.single (Fin.natAdd (d₁ i) s) 1) (Fin.castAdd (d₂ j) r) =
      0 := by
  change LinearMap.toMatrix' (coordProd A₁ A₂ i j a) _ _ = 0
  rw [toMatrix_coordProd]
  simp [Matrix.reindex_apply]

@[simp] theorem coordProd_apply_right_left (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂)
    (i j : Q) (a : i ⟶ j) (r : Fin (d₂ j)) (s : Fin (d₁ i)) :
    coordProd A₁ A₂ i j a (Pi.single (Fin.castAdd (d₂ i) s) 1) (Fin.natAdd (d₁ j) r) =
      0 := by
  change LinearMap.toMatrix' (coordProd A₁ A₂ i j a) _ _ = 0
  rw [toMatrix_coordProd]
  simp [Matrix.reindex_apply]

@[simp] theorem coordProd_apply_right_right (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂)
    (i j : Q) (a : i ⟶ j) (r : Fin (d₂ j)) (s : Fin (d₂ i)) :
    coordProd A₁ A₂ i j a (Pi.single (Fin.natAdd (d₁ i) s) 1) (Fin.natAdd (d₁ j) r) =
      A₂ i j a (Pi.single s 1) r := by
  change LinearMap.toMatrix' (coordProd A₁ A₂ i j a) _ _ =
    LinearMap.toMatrix' (A₂ i j a) r s
  rw [toMatrix_coordProd]
  simp [Matrix.reindex_apply]

/-- Splitting a column's source coordinate splits the vertex indices. -/
def vertexSumLeftEquiv (d₁ d₂ e : Q → ℕ) :
    VIdx (fun i ↦ d₁ i + d₂ i) e ≃ VIdx d₁ e ⊕ VIdx d₂ e :=
  (Equiv.sigmaCongrRight fun i ↦
    (Equiv.prodCongr (Equiv.refl (Fin (e i))) finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib _ _ _)).trans (Equiv.sigmaSumDistrib _ _)

/-- Splitting the source coordinate splits the arrow indices. -/
def arrowSumLeftEquiv (d₁ d₂ e : Q → ℕ) :
    AIdx (fun i ↦ d₁ i + d₂ i) e ≃ AIdx d₁ e ⊕ AIdx d₂ e :=
  (Equiv.sigmaCongrRight fun a : Σ i : Q, Σ j : Q, i ⟶ j ↦
    (Equiv.prodCongr (Equiv.refl (Fin (e a.2.1))) finSumFinEquiv.symm).trans
      (Equiv.prodSumDistrib _ _ _)).trans (Equiv.sigmaSumDistrib _ _)

/-- Splitting the target coordinate splits the vertex indices. -/
def vertexSumRightEquiv (d e₁ e₂ : Q → ℕ) :
    VIdx d (fun i ↦ e₁ i + e₂ i) ≃ VIdx d e₁ ⊕ VIdx d e₂ :=
  (Equiv.sigmaCongrRight fun i ↦
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin (d i)))).trans
      (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sigmaSumDistrib _ _)

/-- Splitting the target coordinate splits the arrow indices. -/
def arrowSumRightEquiv (d e₁ e₂ : Q → ℕ) :
    AIdx d (fun i ↦ e₁ i + e₂ i) ≃ AIdx d e₁ ⊕ AIdx d e₂ :=
  (Equiv.sigmaCongrRight fun a : Σ i : Q, Σ j : Q, i ⟶ j ↦
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin (d a.1)))).trans
      (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sigmaSumDistrib _ _)

omit [Quiver Q] in
@[simp] theorem vertexSumLeftEquiv_apply_castAdd (i : Q) (r : Fin (e i)) (s : Fin (d₁ i)) :
    vertexSumLeftEquiv d₁ d₂ e ⟨i, r, Fin.castAdd (d₂ i) s⟩ = Sum.inl ⟨i, r, s⟩ :=
  (vertexSumLeftEquiv d₁ d₂ e).eq_symm_apply.mp rfl

omit [Quiver Q] in
@[simp] theorem vertexSumLeftEquiv_apply_natAdd (i : Q) (r : Fin (e i)) (s : Fin (d₂ i)) :
    vertexSumLeftEquiv d₁ d₂ e ⟨i, r, Fin.natAdd (d₁ i) s⟩ = Sum.inr ⟨i, r, s⟩ :=
  (vertexSumLeftEquiv d₁ d₂ e).eq_symm_apply.mp rfl

omit [Quiver Q] in
@[simp] theorem vertexSumRightEquiv_apply_castAdd (i : Q) (r : Fin (e₁ i)) (s : Fin (d i)) :
    vertexSumRightEquiv d e₁ e₂ ⟨i, Fin.castAdd (e₂ i) r, s⟩ = Sum.inl ⟨i, r, s⟩ :=
  (vertexSumRightEquiv d e₁ e₂).eq_symm_apply.mp rfl

omit [Quiver Q] in
@[simp] theorem vertexSumRightEquiv_apply_natAdd (i : Q) (r : Fin (e₂ i)) (s : Fin (d i)) :
    vertexSumRightEquiv d e₁ e₂ ⟨i, Fin.natAdd (e₁ i) r, s⟩ = Sum.inr ⟨i, r, s⟩ :=
  (vertexSumRightEquiv d e₁ e₂).eq_symm_apply.mp rfl

@[simp] theorem arrowSumLeftEquiv_symm_inl (a : AIdx d₁ e) :
    (arrowSumLeftEquiv d₁ d₂ e).symm (Sum.inl a) =
      ⟨a.1, a.2.1, Fin.castAdd (d₂ a.1.1) a.2.2⟩ := rfl

@[simp] theorem arrowSumLeftEquiv_symm_inr (a : AIdx d₂ e) :
    (arrowSumLeftEquiv d₁ d₂ e).symm (Sum.inr a) =
      ⟨a.1, a.2.1, Fin.natAdd (d₁ a.1.1) a.2.2⟩ := rfl

@[simp] theorem arrowSumRightEquiv_symm_inl (a : AIdx d e₁) :
    (arrowSumRightEquiv d e₁ e₂).symm (Sum.inl a) =
      ⟨a.1, Fin.castAdd (e₂ a.1.2.1) a.2.1, a.2.2⟩ := rfl

@[simp] theorem arrowSumRightEquiv_symm_inr (a : AIdx d e₂) :
    (arrowSumRightEquiv d e₁ e₂).symm (Sum.inr a) =
      ⟨a.1, Fin.natAdd (e₁ a.1.2.1) a.2.1, a.2.2⟩ := rfl

private theorem det_reindex_sign {r c r' c' : Type*}
    [Fintype r] [Fintype r'] [DecidableEq r] [DecidableEq r']
    (τ : r ≃ c) (ρ : r' ≃ r) (κ : c' ≃ c) (σ : r' ≃ c') :
    ∃ ε : ℤˣ, ∀ M : Matrix r c k,
      (M.submatrix id τ).det = ε • (M.submatrix ρ (κ ∘ σ)).det := by
  classical
  let p : Equiv.Perm r' := ((σ.trans κ).trans τ.symm).trans ρ.symm
  refine ⟨(Equiv.Perm.sign p)⁻¹, fun M ↦ ?_⟩
  have hm : (M.submatrix ρ (κ ∘ σ)).det =
      Equiv.Perm.sign p • (M.submatrix id τ).det := by
    have he : M.submatrix ρ (κ ∘ σ) =
        ((M.submatrix id τ).submatrix ρ ρ).submatrix id p := by
      ext i j
      simp [p]
    rw [he, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hm, inv_smul_smul]

private theorem fromBlocks_submatrix_sumCongr {r₁ r₂ c₁ c₂ : Type*}
    (M₁ : Matrix r₁ c₁ k) (M₂ : Matrix r₂ c₂ k)
    (τ₁ : r₁ ≃ c₁) (τ₂ : r₂ ≃ c₂) :
    (Matrix.fromBlocks M₁ 0 0 M₂).submatrix id (Equiv.sumCongr τ₁ τ₂) =
      Matrix.fromBlocks (M₁.submatrix id τ₁) 0 0 (M₂.submatrix id τ₂) := by
  ext (i | i) (j | j) <;> rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Source direct sums split the differential into two independent blocks. -/
theorem diffMatrix_coordProd_left (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂)
    (B : CoordRep k Q e) :
    (diffMatrix (coordProd A₁ A₂) B).submatrix
        (arrowSumLeftEquiv d₁ d₂ e).symm (vertexSumLeftEquiv d₁ d₂ e).symm =
      Matrix.fromBlocks (diffMatrix A₁ B) 0 0 (diffMatrix A₂ B) := by
  classical
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_submatrix]
  refine LinearMap.ext fun f ↦ ?_
  funext a
  rcases a with (⟨⟨i, j, a⟩, r, s⟩ | ⟨⟨i, j, a⟩, r, s⟩) <;>
    simp only [diffMatrix, coordinateDifferential_eq, Matrix.toLin'_toMatrix',
      LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, Equiv.symm_symm,
      arrowSumLeftEquiv_symm_inl, arrowSumLeftEquiv_symm_inr] <;>
    simp [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec, LinearMap.toMatrix'_mulVec,
      matrixDifferential, Fin.sum_univ_add, Function.comp_def]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Target direct sums split the differential into two independent blocks. -/
theorem diffMatrix_coordProd_right (A : CoordRep k Q d)
    (B₁ : CoordRep k Q e₁) (B₂ : CoordRep k Q e₂) :
    (diffMatrix A (coordProd B₁ B₂)).submatrix
        (arrowSumRightEquiv d e₁ e₂).symm (vertexSumRightEquiv d e₁ e₂).symm =
      Matrix.fromBlocks (diffMatrix A B₁) 0 0 (diffMatrix A B₂) := by
  classical
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_submatrix]
  refine LinearMap.ext fun f ↦ ?_
  funext a
  rcases a with (⟨⟨i, j, a⟩, r, s⟩ | ⟨⟨i, j, a⟩, r, s⟩) <;>
    simp only [diffMatrix, coordinateDifferential_eq, Matrix.toLin'_toMatrix',
      LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, Equiv.symm_symm,
      arrowSumRightEquiv_symm_inl, arrowSumRightEquiv_symm_inr] <;>
    simp [Matrix.toLin'_apply, Matrix.fromBlocks_mulVec, LinearMap.toMatrix'_mulVec,
      matrixDifferential, Fin.sum_univ_add, Function.comp_def]

/-- Direct sums in the source multiply Schofield determinants up to a single indexing sign.
The sign depends on the three fixed row-to-column identifications, not the representations. -/
theorem schofieldDet_prod_left
    (τ : AIdx (fun i ↦ d₁ i + d₂ i) e ≃ VIdx (fun i ↦ d₁ i + d₂ i) e)
    (τ₁ : AIdx d₁ e ≃ VIdx d₁ e) (τ₂ : AIdx d₂ e ≃ VIdx d₂ e) :
    ∃ ε : ℤˣ, ∀ (A₁ : CoordRep k Q d₁) (A₂ : CoordRep k Q d₂) (B : CoordRep k Q e),
      schofieldDet τ (coordProd A₁ A₂) B =
        ε • (schofieldDet τ₁ A₁ B * schofieldDet τ₂ A₂ B) := by
  classical
  obtain ⟨ε, hε⟩ := det_reindex_sign (k := k) τ (arrowSumLeftEquiv d₁ d₂ e).symm
    (vertexSumLeftEquiv d₁ d₂ e).symm (Equiv.sumCongr τ₁ τ₂)
  refine ⟨ε, fun A₁ A₂ B ↦ ?_⟩
  rw [schofieldDet, hε]
  have hm := congrArg (fun M ↦ M.submatrix id (Equiv.sumCongr τ₁ τ₂))
    (diffMatrix_coordProd_left A₁ A₂ B)
  rw [Matrix.submatrix_submatrix, Function.comp_id, fromBlocks_submatrix_sumCongr] at hm
  rw [hm, Matrix.det_fromBlocks_zero₂₁]
  rfl

/-- Direct sums in the target multiply determinants with a representation-independent sign. -/
theorem schofieldDet_prod_right
    (τ : AIdx d (fun i ↦ e₁ i + e₂ i) ≃ VIdx d (fun i ↦ e₁ i + e₂ i))
    (τ₁ : AIdx d e₁ ≃ VIdx d e₁) (τ₂ : AIdx d e₂ ≃ VIdx d e₂) :
    ∃ ε : ℤˣ, ∀ (A : CoordRep k Q d) (B₁ : CoordRep k Q e₁) (B₂ : CoordRep k Q e₂),
      schofieldDet τ A (coordProd B₁ B₂) =
        ε • (schofieldDet τ₁ A B₁ * schofieldDet τ₂ A B₂) := by
  classical
  obtain ⟨ε, hε⟩ := det_reindex_sign (k := k) τ (arrowSumRightEquiv d e₁ e₂).symm
    (vertexSumRightEquiv d e₁ e₂).symm (Equiv.sumCongr τ₁ τ₂)
  refine ⟨ε, fun A B₁ B₂ ↦ ?_⟩
  rw [schofieldDet, hε]
  have hm := congrArg (fun M ↦ M.submatrix id (Equiv.sumCongr τ₁ τ₂))
    (diffMatrix_coordProd_right A B₁ B₂)
  rw [Matrix.submatrix_submatrix, Function.comp_id, fromBlocks_submatrix_sumCongr] at hm
  rw [hm, Matrix.det_fromBlocks_zero₂₁]
  rfl

end DirectSum

section GraphChart

variable {k : Type u} [Field k]
variable {U W : Q → Type*}
variable [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- A representation with upper triangular blocks. -/
def upperBlockRep (A : RepSpace k Q U) (B : RepSpace k Q W)
    (X : ArrowMaps k Q W U) : RepSpace k Q (fun i ↦ U i × W i) :=
  fun i j a ↦ ((A i j a).comp (LinearMap.fst k _ _) +
    (X i j a).comp (LinearMap.snd k _ _)).prod
      ((B i j a).comp (LinearMap.snd k _ _))

/-- Inverse graph shear: the gauge action is `Sⱼ⁻¹ Mₐ Sᵢ` for `Sᵢ = [[1,0],[zᵢ,1]]`. -/
def inverseGraphShear (z : VertexMaps k Q U W) :
    GaugeGroup k Q (fun i ↦ U i × W i) :=
  fun i ↦ (LinearEquiv.refl k (U i)).skewProd (LinearEquiv.refl k (W i)) (-z i)

/-- The lower-left graph-chart block is the Hom differential minus the quadratic correction.
This is the linear-algebraic identity underlying companion `factors-eq-jacobian`.
The original lower-left block is zero, and we specify `S⁻¹ M S` to fix the sign. -/
theorem lowerLeft_graph_conj (A : RepSpace k Q U) (B : RepSpace k Q W)
    (X : ArrowMaps k Q W U) (z : VertexMaps k Q U W) (i j : Q) (a : i ⟶ j) :
    (LinearMap.snd k (U j) (W j)).comp
      (((inverseGraphShear z • upperBlockRep A B X) i j a).comp
        (LinearMap.inl k (U i) (W i))) =
    homDifferential A B z i j a - (z j).comp ((X i j a).comp (z i)) := by
  ext x
  simp [inverseGraphShear, upperBlockRep, LinearEquiv.skewProd_apply,
    LinearEquiv.skewProd_symm_apply, sub_eq_add_neg, add_assoc]
  abel

end GraphChart

end Quiver.RepSpace
