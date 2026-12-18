/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Characters of the Schofield determinant

## Main declarations

* `Quiver.RepSpace.homDifferential_gauge`, `schofieldDet_gauge`: covariance of the complex.
* `Quiver.RepSpace.schofieldDet_smul_left`, `schofieldDet_smul_right`: semi-invariance.
* `Quiver.RepSpace.χ_left_eq_prod_zpow`, `χ_right_eq_prod_zpow`: integer exponent formulas.

The gauge action is `gⱼ Aₐ gᵢ⁻¹`. We distinguish evaluation at the translated
representation from the inverse-pullback action on polynomial functions used by
Derksen--Weyman, arXiv:math/0608288v2, Section 2, Definition 2.5.
For evaluation the left weight is `⟨·,e⟩` and the right weight is `-⟨d,·⟩`.
Inverse pullback therefore gives DW's weights `-⟨·,e⟩` and `⟨d,·⟩`.
Source: companion Section `sec:prelim`.
-/

@[expose] public section

namespace Quiver.RepSpace

open scoped Kronecker

private theorem det_blockDiagonal_dependent {I : Type*} [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {k : Type*} [Field k] (M : ∀ i, Matrix (J i) (J i) k) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  classical
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I)
    (Fintype.equivFin I).injective
  have ht : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro i j h
    exact Matrix.blockDiagonal'_apply_ne M i.2 j.2 (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : J i ≃ {a : Σ i, J i // a.1 = i} :=
    { toFun := fun x ↦ ⟨⟨i, x⟩, rfl⟩
      invFun := fun x ↦ x.2 ▸ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨j, x⟩, h⟩; cases h; rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext x y
  exact Matrix.blockDiagonal'_apply_eq M i x y

section Families

variable {I : Type*} {k : Type*} [Field k] {d e : I → ℕ}

/-- Simultaneous postcomposition and precomposition on a family of Hom spaces. -/
noncomputable def familyChange
    (g : ∀ i, (Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k))
    (h : ∀ i, (Fin (e i) → k) ≃ₗ[k] (Fin (e i) → k)) :
    VertexMaps k I (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) ≃ₗ[k]
      VertexMaps k I (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) :=
  LinearEquiv.piCongrRight fun i ↦ (g i).symm.arrowCongr (h i)

@[simp] theorem familyChange_apply
    (g : ∀ i, (Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k))
    (h : ∀ i, (Fin (e i) → k) ≃ₗ[k] (Fin (e i) → k))
    (f : VertexMaps k I (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k))
    (i : I) (x : Fin (d i) → k) :
    familyChange g h f i x = h i (f i (g i x)) := rfl

variable [Fintype I]

private theorem singleRect_mulVec {m n : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m] (t : m) (u : n) (v : n → k) :
    (Matrix.of (fun r s ↦ if r = t ∧ s = u then (1 : k) else 0)).mulVec v =
      v u • Pi.single t 1 := by
  ext r
  by_cases hr : r = t <;> simp [Matrix.mulVec, dotProduct, hr]

private theorem familyChange_matrix
    (g : ∀ i, (Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k))
    (h : ∀ i, (Fin (e i) → k) ≃ₗ[k] (Fin (e i) → k)) :
    letI := Classical.decEq I
    LinearMap.toMatrix' (((vertexCoords d e k).toLinearMap.comp
      (familyChange g h).toLinearMap).comp (vertexCoords d e k).symm.toLinearMap) =
      Matrix.blockDiagonal' (fun i ↦
        (LinearMap.toMatrix' (h i).toLinearMap) ⊗ₖ
          (LinearMap.toMatrix' (g i).toLinearMap).transpose) := by
  classical
  ext ⟨i, r, s⟩ ⟨j, t, u⟩
  by_cases hij : i = j
  · subst j
    suffices hs : (h i) ((Matrix.of (fun r s ↦
        if r = t ∧ s = u then (1 : k) else 0)).mulVec ((g i) (Pi.single s 1))) r =
        h i (Pi.single t 1) r * g i (Pi.single s 1) u by
      simpa [LinearMap.toMatrix'_apply, vertexCoords, familyChange, Matrix.toLin'_apply,
        Pi.single_apply, Matrix.blockDiagonal'_apply_eq] using hs
    rw [singleRect_mulVec]
    simp [mul_comm]
  · suffices hs : (h i) ((Matrix.of (fun _ _ ↦ (0 : k)) :
        Matrix (Fin (e i)) (Fin (d i)) k).mulVec ((g i) (Pi.single s 1))) r = 0 by
      simpa [LinearMap.toMatrix'_apply, vertexCoords, familyChange, Matrix.toLin'_apply,
        Pi.single_apply, hij, Matrix.blockDiagonal'_apply_ne] using hs
    rw [show (Matrix.of (fun _ _ ↦ (0 : k)) : Matrix (Fin (e i)) (Fin (d i)) k) = 0
      from rfl]
    simp

/-- Determinant of the action on a finite family of rectangular Hom spaces. -/
theorem det_familyChange
    (g : ∀ i, (Fin (d i) → k) ≃ₗ[k] (Fin (d i) → k))
    (h : ∀ i, (Fin (e i) → k) ≃ₗ[k] (Fin (e i) → k)) :
    LinearMap.det (familyChange g h).toLinearMap =
      ∏ i, LinearMap.det (h i).toLinearMap ^ d i *
        LinearMap.det (g i).toLinearMap ^ e i := by
  classical
  rw [← LinearMap.det_conj (familyChange g h).toLinearMap (vertexCoords d e k),
    ← LinearMap.det_toMatrix', ← LinearMap.comp_assoc, familyChange_matrix,
    det_blockDiagonal_dependent]
  simp only [Matrix.det_kronecker, Matrix.det_transpose, Fintype.card_fin,
    LinearMap.det_toMatrix']

end Families

section Gauge

variable {Q : Type*} [Quiver Q] {k : Type*} [Field k] {d e : Q → ℕ}

/-- Uncurrying the three arrow indices does not change the underlying Hom spaces. -/
def arrowFamilyEquiv :
    ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) ≃ₗ[k]
      VertexMaps k (Σ i : Q, Σ j : Q, i ⟶ j)
        (fun a ↦ Fin (d a.1) → k) (fun a ↦ Fin (e a.2.1) → k) where
  toFun f a := f a.1 a.2.1 a.2.2
  invFun f i j a := f ⟨i, j, a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On arrow Hom spaces, postcompose at the target and precompose at the source. -/
noncomputable def arrowChange
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k))
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k)) :
    ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) ≃ₗ[k]
      ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k) :=
  (arrowFamilyEquiv.trans
    (familyChange (fun a ↦ g a.1) (fun a ↦ h a.2.1))).trans arrowFamilyEquiv.symm

@[simp] theorem arrowChange_apply
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k))
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k))
    (f : ArrowMaps k Q (fun i ↦ Fin (d i) → k) (fun i ↦ Fin (e i) → k))
    (i j : Q) (a : i ⟶ j) (x : Fin (d i) → k) :
    arrowChange g h f i j a x = h j (f i j a (g i x)) := rfl

/-- Covariance of the Hom differential under independent source and target gauge changes. -/
theorem homDifferential_gauge
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k))
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k))
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    homDifferential (g • A) (h • B) =
      ((arrowChange g⁻¹ h).toLinearMap.comp (homDifferential A B)).comp
        (familyChange g h⁻¹).toLinearMap := by
  refine LinearMap.ext fun f ↦ ?_
  ext i j a x
  simp [LinearMap.comp_apply, gaugeSmul_apply, homDifferential_apply]

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Determinant of the induced gauge change on the arrow term. -/
theorem det_arrowChange
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k))
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k)) :
    LinearMap.det (arrowChange g h).toLinearMap =
      ∏ i, ∏ j, ∏ _a : i ⟶ j,
        LinearMap.det (h j).toLinearMap ^ d i * LinearMap.det (g i).toLinearMap ^ e j := by
  simpa only [arrowChange, ← LinearEquiv.comp_coe, LinearMap.comp_assoc,
    LinearEquiv.symm_symm,
    Fintype.prod_sigma] using
    (LinearMap.det_conj (familyChange (fun a : Σ i : Q, Σ j : Q, i ⟶ j ↦ g a.1)
      (fun a ↦ h a.2.1)).toLinearMap arrowFamilyEquiv.symm).trans
        (det_familyChange _ _)

private theorem det_change {X Y Z : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (a : X ≃ₗ[k] Z) (b : Y ≃ₗ[k] Z) (D : X →ₗ[k] Y)
    (C : Y →ₗ[k] Y) (E : X →ₗ[k] X) :
    LinearMap.det (b.toLinearMap.comp (C.comp (D.comp E)) |>.comp a.symm.toLinearMap) =
      LinearMap.det C * LinearMap.det (b.toLinearMap.comp D |>.comp a.symm.toLinearMap) *
        LinearMap.det E := by
  have he : (b.toLinearMap.comp (C.comp (D.comp E))).comp a.symm.toLinearMap =
      (b.toLinearMap.comp C |>.comp b.symm.toLinearMap).comp
        ((b.toLinearMap.comp D |>.comp a.symm.toLinearMap).comp
          (a.toLinearMap.comp E |>.comp a.symm.toLinearMap)) := by
    ext x
    simp
  rw [he, LinearMap.det_comp, LinearMap.det_comp]
  simp only [LinearMap.comp_assoc, LinearMap.det_conj]
  ring

/-- Gauge covariance of the determinant, expressed through the two induced linear actions. -/
theorem schofieldDet_gauge
    (τ : AIdx d e ≃ VIdx d e)
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k))
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k))
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    schofieldDet τ (g • A) (h • B) =
      LinearMap.det (arrowChange g⁻¹ h).toLinearMap * schofieldDet τ A B *
        LinearMap.det (familyChange g h⁻¹).toLinearMap := by
  rw [schofieldDet_eq_det, homDifferential_gauge, schofieldDet_eq_det]
  let a := (vertexCoords d e k).trans (LinearEquiv.funCongrLeft k k τ)
  convert det_change a (arrowCoords d e k) (homDifferential A B)
    (arrowChange g⁻¹ h).toLinearMap (familyChange g h⁻¹).toLinearMap using 1 <;>
    simp only [a, LinearMap.comp_assoc] <;> rfl

/-- Source character for evaluation at a translated representation. Its DW pullback weight
is the negative of the exponent vector. -/
noncomputable def χ_left (e : Q → ℕ)
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k)) : k :=
  ↑((∏ i, LinearEquiv.det (g i) ^ e i) *
    ∏ i, ∏ j, ∏ _a : i ⟶ j, (LinearEquiv.det (g i))⁻¹ ^ e j)

/-- Target character for evaluation at a translated representation. -/
noncomputable def χ_right (d : Q → ℕ)
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k)) : k :=
  ↑((∏ i, ∏ j, ∏ _a : i ⟶ j, LinearEquiv.det (h j) ^ d i) *
    ∏ i, (LinearEquiv.det (h i))⁻¹ ^ d i)

/-- The determinant of the inverse equivalence is the inverse determinant. -/
private theorem det_inverse_equiv {V : Type*} [AddCommGroup V] [Module k V]
    (g : V ≃ₗ[k] V) :
    LinearMap.det (g⁻¹).toLinearMap = (LinearMap.det g.toLinearMap)⁻¹ := by
  change LinearMap.det g.symm.toLinearMap = _
  rw [← LinearEquiv.coe_inv_det, Units.val_inv_eq_inv_val, LinearEquiv.coe_det]

/-- Source semi-invariance. In the inverse-pullback convention its weight is `-⟨·,e⟩`. -/
theorem schofieldDet_smul_left (τ : AIdx d e ≃ VIdx d e)
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k))
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    schofieldDet τ (g • A) B = χ_left e g * schofieldDet τ A B := by
  have hg := schofieldDet_gauge τ g 1 A B
  simpa [χ_left, det_arrowChange, det_familyChange, mul_comm, mul_left_comm, mul_assoc,
    det_inverse_equiv, inv_pow, Finset.prod_inv_distrib] using hg

/-- Target semi-invariance. In the inverse-pullback convention its weight is `⟨d,·⟩`. -/
theorem schofieldDet_smul_right (τ : AIdx d e ≃ VIdx d e)
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k))
    (A : CoordRep k Q d) (B : CoordRep k Q e) :
    schofieldDet τ A (h • B) = χ_right d h * schofieldDet τ A B := by
  have hh := schofieldDet_gauge τ 1 h A B
  simpa [χ_right, det_arrowChange, det_familyChange, mul_comm, mul_left_comm, mul_assoc,
    det_inverse_equiv, inv_pow, Finset.prod_inv_distrib] using hh

/-- The source character is a product of determinant powers with signed integer exponents. -/
theorem χ_left_eq_prod_zpow
    (g : GaugeGroup k Q (fun i ↦ Fin (d i) → k)) :
    χ_left e g = ↑(∏ i, LinearEquiv.det (g i) ^
      ((e i : ℤ) - ∑ j, (Fintype.card (i ⟶ j) : ℤ) * e j)) := by
  classical
  unfold χ_left
  congr 1
  simp only [← Nat.cast_mul, ← Nat.cast_sum, zpow_sub, zpow_natCast,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    inv_pow, Finset.prod_inv_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

/-- The target exponent at a vertex is incoming source dimension minus source dimension. -/
theorem χ_right_eq_prod_zpow
    (h : GaugeGroup k Q (fun i ↦ Fin (e i) → k)) :
    χ_right d h = ↑(∏ j, LinearEquiv.det (h j) ^
      ((∑ i, (Fintype.card (i ⟶ j) : ℤ) * d i) - d j)) := by
  classical
  unfold χ_right
  congr 1
  rw [Finset.prod_comm]
  simp only [← Nat.cast_mul, ← Nat.cast_sum, zpow_sub, zpow_natCast,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    inv_pow, Finset.prod_inv_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

end Gauge

end Quiver.RepSpace
