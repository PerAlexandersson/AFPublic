/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayMatrixJets
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofield
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Copy-indexed Schofield block matrices over arbitrary coefficient rings -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable (R : Type*) [CommRing R]

open Classical in
/-- Copy-indexed vertex vectors, regrouped into the original entry coordinates. -/
def copyVertexCoords (a b : Q → ℕ) :
    (∀ c : VertexCopy a, Fin (b c.1) → R) ≃ₗ[R] (VIdx a b → R) where
  toFun F c := F ⟨c.1, c.2.2⟩ c.2.1
  invFun x c r := x ⟨c.1, r, c.2⟩
  left_inv _F := rfl
  right_inv _x := rfl
  map_add' _F _G := rfl
  map_smul' _c _F := rfl

open Classical in
/-- Copy-indexed arrow vectors, regrouped without changing source-copy labels. -/
def copyArrowCoords (a b : Q → ℕ) :
    (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → R) ≃ₗ[R] (AIdx a b → R) where
  toFun F c := F ⟨c.1, c.2.2⟩ c.2.1
  invFun x c r := x ⟨c.1, r, c.2⟩
  left_inv _F := rfl
  right_inv _x := rfl
  map_add' _F _G := rfl
  map_smul' _c _F := rfl

open Classical in
/-- Inverse Schofield map from arrow copies to vertex copies. -/
def copySchofieldInverse {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (U : Matrix.GeneralLinearGroup (AIdx a b) R) :
    (∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → R) →ₗ[R]
      (∀ c : VertexCopy a, Fin (b c.1) → R) :=
  (copyVertexCoords R a b).symm.toLinearMap.comp
    ((LinearEquiv.funCongrLeft R R tau).symm.toLinearMap.comp
      ((Matrix.mulVecLin (U⁻¹).val).comp (copyArrowCoords R a b).toLinearMap))

open Classical in
/-- Flatten the direct sum of vertex spaces into one coordinate vector. -/
def totalVertexCoords (b : Q → ℕ) :
    (∀ i : Q, Fin (b i) → R) ≃ₗ[R] (VertexCopy b → R) :=
  (LinearEquiv.piCurry R (fun (i : Q) (_ : Fin (b i)) ↦ R)).symm

open Classical in
/-- Endomorphisms of the total vertex space as matrices in its standard coordinates. -/
def totalVertexMatrix (b : Q → ℕ) :
    Module.End R (∀ i : Q, Fin (b i) → R) ≃ₐ[R]
      Matrix (VertexCopy b) (VertexCopy b) R :=
  ((totalVertexCoords R b).conjAlgEquiv R).trans LinearMap.toMatrixAlgEquiv'

open Classical in
/-- The arrow matrices and inverse blocks, acting on the total vertex space. -/
def blockEndGenerators {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (U : Matrix.GeneralLinearGroup (AIdx a b) R)
    (X : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (b j)) (Fin (b i)) R) :
    StableRayGeneratorIndex a → Module.End R (∀ i : Q, Fin (b i) → R) :=
  Sum.elim (fun i ↦ (LinearMap.single R _ i).comp (LinearMap.proj i))
    (Sum.elim
      (fun e ↦ (LinearMap.single R _ e.2.1).comp
        ((Matrix.mulVecLin (X e.1 e.2.1 e.2.2)).comp (LinearMap.proj e.1)))
      (fun cd ↦ (LinearMap.single R _ cd.1.1).comp
        ((LinearMap.proj cd.1).comp ((copySchofieldInverse R tau U).comp
          ((LinearMap.single R _ cd.2).comp (LinearMap.proj (arrowCopyVertex cd.2)))))))

open Classical in
/-- The full matrix family used in the trace calculation. -/
def blockMatrixGenerators {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (U : Matrix.GeneralLinearGroup (AIdx a b) R)
    (X : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (b j)) (Fin (b i)) R) :
    StableRayGeneratorIndex a → Matrix (VertexCopy b) (VertexCopy b) R :=
  fun j ↦ totalVertexMatrix R b (blockEndGenerators R tau U X j)

variable {R}

open Classical in
private theorem map_single {S I : Type*} [CommRing S] [DecidableEq I]
    {V : I → Type*} (φ : R →+* S) (i : I) (y : V i → R) :
    (fun j t ↦ φ ((Pi.single i y : ∀ j, V j → R) j t)) =
      (Pi.single i (fun t ↦ φ (y t)) : ∀ j, V j → S) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · ext t
    simp [Pi.single_eq_of_ne h]

open Classical in
omit [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem map_totalVertexCoords_single {S : Type*} [CommRing S] (φ : R →+* S)
    {b : Q → ℕ} (d : VertexCopy b) :
    (fun i r ↦ φ ((totalVertexCoords R b).symm (Pi.single d 1) i r)) =
      (totalVertexCoords S b).symm (Pi.single d 1) := by
  funext i r
  change φ ((Pi.single d (1 : R) : VertexCopy b → R) ⟨i, r⟩) =
    (Pi.single d (1 : S) : VertexCopy b → S) ⟨i, r⟩
  by_cases h : (⟨i, r⟩ : VertexCopy b) = d <;> simp [h]

open Classical in
/-- Mapping coefficients commutes with the copy-indexed inverse. -/
theorem map_copySchofieldInverse {S : Type*} [CommRing S] (φ : R →+* S)
    {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (U : Matrix.GeneralLinearGroup (AIdx a b) R)
    (F : ∀ c : ArrowCopy a, Fin (b (arrowCopyVertex c)) → R) :
    (fun c r ↦ φ (copySchofieldInverse R tau U F c r)) =
      copySchofieldInverse S tau (Matrix.GeneralLinearGroup.map φ U)
        (fun c r ↦ φ (F c r)) := by
  funext c r
  change φ (((U⁻¹).val *ᵥ (copyArrowCoords R a b F))
      (tau.symm ⟨c.1, r, c.2⟩)) = _
  rw [RingHom.map_mulVec]
  rfl

open Classical in
/-- Coefficient evaluation commutes with every projector, arrow, and inverse block. -/
theorem map_blockEndGenerators {S : Type*} [CommRing S] (φ : R →+* S)
    {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (U : Matrix.GeneralLinearGroup (AIdx a b) R)
    (X : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (b j)) (Fin (b i)) R)
    (j : StableRayGeneratorIndex a) (v : ∀ i : Q, Fin (b i) → R) :
    (fun i r ↦ φ (blockEndGenerators R tau U X j v i r)) =
      blockEndGenerators S tau (Matrix.GeneralLinearGroup.map φ U)
        (fun i j e ↦ (X i j e).map φ) j (fun i r ↦ φ (v i r)) := by
  rcases j with i | (e | ⟨c, d⟩)
  · exact map_single (V := fun i ↦ Fin (b i)) φ i (v i)
  · rcases e with ⟨i, j, e⟩
    change (fun l r ↦ φ ((Pi.single j (X i j e *ᵥ v i) : ∀ l, Fin (b l) → R) l r)) = _
    rw [map_single]
    congr 1
    funext r
    exact RingHom.map_mulVec φ _ _ r
  · change (fun i r ↦ φ ((Pi.single c.1
        (copySchofieldInverse R tau U (Pi.single d (v (arrowCopyVertex d))) c) :
          ∀ i, Fin (b i) → R) i r)) = _
    rw [map_single]
    congr 1
    have h := map_copySchofieldInverse φ tau U (Pi.single d (v (arrowCopyVertex d)))
    rw [map_single] at h
    exact congrFun h c

open Classical in
/-- Coefficient evaluation commutes with the matrix generator family. -/
theorem map_blockMatrixGenerators {S : Type*} [CommRing S] (φ : R →+* S)
    {a b : Q → ℕ} (tau : AIdx a b ≃ VIdx a b)
    (U : Matrix.GeneralLinearGroup (AIdx a b) R)
    (X : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (b j)) (Fin (b i)) R)
    (j : StableRayGeneratorIndex a) :
    (blockMatrixGenerators R tau U X j).map φ =
      blockMatrixGenerators S tau (Matrix.GeneralLinearGroup.map φ U)
        (fun i j e ↦ (X i j e).map φ) j := by
  ext c d
  have h := congrFun (congrFun (map_blockEndGenerators φ tau U X j
    ((totalVertexCoords R b).symm (Pi.single d 1))) c.1) c.2
  rwa [map_totalVertexCoords_single] at h

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

variable {k : Type*} {Q : Type} [Field k] [Fintype Q] [Quiver Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

open Classical in
/-- The square-coordinate differential is the copy-indexed Schofield map. -/
theorem diffMatrix_mulVec_copyVertexCoords {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hs : schofieldDet tau A B ≠ 0) (F : ∀ c : VertexCopy a, Fin (b c.1) → k) :
    (diffMatrix A B).submatrix id tau *ᵥ (copyVertexCoords k a b F ∘ tau) =
      copyArrowCoords k a b (schofieldColumnEquiv tau A B hs F) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (copyVertexCoords k a b F ∘ tau) ∘ tau.symm = copyVertexCoords k a b F := by
    ext v
    simp
  rw [he, diffMatrix, LinearMap.toMatrix'_mulVec]
  simp only [Function.comp_id, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change arrowCoords a b k (homDifferential A B
      ((vertexCoords a b k).symm (copyVertexCoords k a b F))) = _
  simp [schofieldColumnEquiv, vertexColumns, arrowColumns, copyVertexCoords,
    copyArrowCoords]

open Classical in
/-- The universal inverse recovers the existing copy-indexed inverse at a point. -/
theorem copySchofieldInverse_eq_of_matrix {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hs : schofieldDet tau A B ≠ 0) (U : Matrix.GeneralLinearGroup (AIdx a b) k)
    (hU : U.val = (diffMatrix A B).submatrix id tau) :
    copySchofieldInverse k tau U = (schofieldColumnEquiv tau A B hs).symm.toLinearMap := by
  refine LinearMap.ext fun Y ↦ ?_
  let F := (schofieldColumnEquiv tau A B hs).symm Y
  have hY : schofieldColumnEquiv tau A B hs F = Y := LinearEquiv.apply_symm_apply _ _
  have h := diffMatrix_mulVec_copyVertexCoords tau A B hs F
  rw [hY, ← hU] at h
  apply (copyVertexCoords k a b).injective
  apply (LinearEquiv.funCongrLeft k k tau).injective
  simp only [copySchofieldInverse, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  change (U⁻¹).val *ᵥ (copyArrowCoords k a b Y) = copyVertexCoords k a b F ∘ tau
  rw [← h, Matrix.mulVec_mulVec]
  simp

open Classical in
/-- The ring-level generators specialize to the original stable-point family. -/
theorem blockEndGenerators_eq_of_matrix {a b : Q → ℕ}
    (tau : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hs : schofieldDet tau A B ≠ 0) (U : Matrix.GeneralLinearGroup (AIdx a b) k)
    (hU : U.val = (diffMatrix A B).submatrix id tau) :
    blockEndGenerators k tau U (fun i j e ↦ LinearMap.toMatrix' (B i j e)) =
      stableRayGenerator B (schofieldColumnEquiv tau A B hs) := by
  have h := copySchofieldInverse_eq_of_matrix tau A B hs U hU
  funext j
  rcases j with i | (e | ⟨c, d⟩)
  · rfl
  · change (LinearMap.single k (fun i ↦ Fin (b i) → k) e.2.1).comp
      ((Matrix.toLin' (LinearMap.toMatrix' (B e.1 e.2.1 e.2.2))).comp
        (show (∀ i : Q, Fin (b i) → k) →ₗ[k] (Fin (b e.1) → k) from
          LinearMap.proj e.1)) = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  · simp only [blockEndGenerators, Sum.elim_inr, stableRayGenerator, h]

end Quiver.RepSpace.Reduction

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver Q]
variable (R : Type*) [CommRing R]

open Classical in
/-- Embed one arrow map into an endomorphism of the total vertex space. -/
def arrowBlockEnd (b : Q → ℕ) (i j : Q) (X : Matrix (Fin (b j)) (Fin (b i)) R) :
    Module.End R (∀ i : Q, Fin (b i) → R) :=
  (LinearMap.single R _ j).comp ((Matrix.mulVecLin X).comp (LinearMap.proj i))

open Classical in
/-- The matrix of a single embedded arrow block. -/
def arrowBlockMatrix (b : Q → ℕ) (i j : Q) :
    Matrix (Fin (b j)) (Fin (b i)) R →ₗ[R] Matrix (VertexCopy b) (VertexCopy b) R where
  toFun X := totalVertexMatrix R b (arrowBlockEnd R b i j X)
  map_add' X Y := by
    rw [← map_add]
    congr 1
    ext v l r
    simp [arrowBlockEnd, Pi.single_add]
  map_smul' c X := by
    rw [← map_smul]
    congr 1
    ext v l r
    simp [arrowBlockEnd, Pi.single_smul]

variable {R}

open Classical in
omit [Quiver Q] in
/-- A single arrow block commutes with coefficient maps. -/
theorem map_arrowBlockMatrix {S : Type*} [CommRing S] (φ : R →+* S)
    (b : Q → ℕ) (i j : Q) (X : Matrix (Fin (b j)) (Fin (b i)) R) :
    (arrowBlockMatrix R b i j X).map φ = arrowBlockMatrix S b i j (X.map φ) := by
  have he (v : ∀ l : Q, Fin (b l) → R) :
      (fun l r ↦ φ (arrowBlockEnd R b i j X v l r)) =
        arrowBlockEnd S b i j (X.map φ) (fun l r ↦ φ (v l r)) := by
    change (fun l r ↦ φ ((Pi.single j (X *ᵥ v i) : ∀ l, Fin (b l) → R) l r)) = _
    rw [map_single]
    congr 1
    funext r
    exact RingHom.map_mulVec φ _ _ r
  ext c d
  have h := congrFun (congrFun (he ((totalVertexCoords R b).symm (Pi.single d 1))) c.1) c.2
  rwa [map_totalVertexCoords_single] at h

open Classical in
omit [Quiver Q] in
/-- First jets of embedded arrows are embedded first jets. -/
theorem arrowBlockMatrix_firstJet {k : Type*} [Field k]
    (b : Q → ℕ) (i j : Q) (X dX : Matrix (Fin (b j)) (Fin (b i)) k) :
    arrowBlockMatrix (DualNumber k) b i j (Matrix.firstJet X dX) =
      Matrix.firstJet (arrowBlockMatrix k b i j X) (arrowBlockMatrix k b i j dX) := by
  rw [Matrix.firstJet_eq_inl_add_smul, map_add, map_smul]
  rw [← map_arrowBlockMatrix, ← map_arrowBlockMatrix]
  exact (Matrix.firstJet_eq_inl_add_smul _ _).symm

open Classical in
/-- Inner first jets on the embedded arrows are ordinary infinitesimal gauge
changes. Taking diagonal blocks of the conjugating endomorphism suffices. -/
theorem exists_gauge_tangent_of_inner_arrow_blocks {k : Type*} [Field k]
    {b : Q → ℕ} (B dB : CoordRep k Q b)
    (H : Matrix (VertexCopy b) (VertexCopy b) k)
    (hH : ∀ (i j : Q) (e : i ⟶ j),
      arrowBlockMatrix k b i j (LinearMap.toMatrix' (dB i j e)) =
        H * arrowBlockMatrix k b i j (LinearMap.toMatrix' (B i j e)) -
          arrowBlockMatrix k b i j (LinearMap.toMatrix' (B i j e)) * H) :
    ∃ G : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k),
      dB = -(homDifferential B B G) := by
  let T := (totalVertexMatrix k b).symm H
  let G : VertexMaps k Q (fun i ↦ Fin (b i) → k) (fun i ↦ Fin (b i) → k) :=
    fun i ↦ (LinearMap.proj i).comp (T.comp (LinearMap.single k _ i))
  refine ⟨G, ?_⟩
  funext i j e
  refine LinearMap.ext fun x ↦ ?_
  have he : arrowBlockEnd k b i j (LinearMap.toMatrix' (dB i j e)) =
      T * arrowBlockEnd k b i j (LinearMap.toMatrix' (B i j e)) -
        arrowBlockEnd k b i j (LinearMap.toMatrix' (B i j e)) * T := by
    apply (totalVertexMatrix k b).injective
    rw [map_sub, map_mul, map_mul]
    simpa only [T, AlgEquiv.apply_symm_apply, arrowBlockMatrix, LinearMap.coe_mk,
      AddHom.coe_mk] using hH i j e
  have h := congrArg (fun F : Module.End k (∀ i : Q, Fin (b i) → k) ↦
    F (Pi.single i x) j) he
  simpa [arrowBlockEnd, G, homDifferential_apply, LinearMap.toMatrix'_mulVec,
    neg_sub] using h

end Quiver.RepSpace.Reduction
