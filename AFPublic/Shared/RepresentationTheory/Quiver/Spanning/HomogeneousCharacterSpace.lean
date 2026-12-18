/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.HomogeneousGaugeBlocks
public import AFPublic.Shared.RepresentationTheory.GL.ArmCharacterHom
import Mathlib.Tactic

/-! # The complete semi-invariant space in one finite arrow multidegree -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Spanning

open MvPolynomial
open scoped TensorProduct

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- The vertex determinant character on the matrix presentation of the gauge group. -/
def matrixWeightCharacter (theta : Q → ℤ) :
    (∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ) →* ℂˣ where
  toFun U := ∏ v, Matrix.GeneralLinearGroup.det (U v) ^ theta v
  map_one' := by simp
  map_mul' U V := by
    simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Matrix gauges and linear gauges give the same determinant character. -/
theorem matrixWeightCharacter_eq (theta : Q → ℤ)
    (U : ∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ) :
    matrixWeightCharacter a theta U = weightCharacter theta (linearGaugeOfMatrices (α := a) U) := by
  simp only [matrixWeightCharacter, MonoidHom.coe_mk, OneHom.coe_mk, weightCharacter,
    det_linearGaugeOfMatrices]

/-- The simultaneous gauge action on all finite homogeneous arrow factors. -/
abbrev arrowTensorRep (d : ArrowIndex Q → ℕ) :
    Representation ℂ (∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
      (⨂[ℂ] e : ArrowIndex Q,
        homogeneousSubmodule (Fin (a e.2.1) × Fin (a e.1)) ℂ (d e)) :=
  Representation.piTensorProduct (arrowHomogeneousRep a d)

/-- A block-coordinate equivalence compatible with the gauge action restricts to the
complete semi-invariant space in its fixed multidegree. -/
def semiInvariantCharacterEquiv_of_blockEquiv (theta : Q → ℤ) (d : ArrowIndex Q → ℕ)
    (hdeg : semiInvariants ℂ a theta ≤
      weightedHomogeneousSubmodule ℂ sigmaBlockWeight (blockDegree d))
    (E : (⨂[ℂ] e : ArrowIndex Q,
      homogeneousSubmodule (Fin (a e.2.1) × Fin (a e.1)) ℂ (d e)) ≃ₗ[ℂ]
      weightedHomogeneousSubmodule ℂ
        (sigmaBlockWeight (J := fun e : ArrowIndex Q ↦ Fin (a e.2.1) × Fin (a e.1)))
        (blockDegree d))
    (hmap : ∀ (U : ∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
      (z : ⨂[ℂ] e : ArrowIndex Q,
        homogeneousSubmodule (Fin (a e.2.1) × Fin (a e.1)) ℂ (d e)),
      (E (arrowTensorRep a d U z) : MvPolynomial (RepVar a) ℂ) =
        matrixGaugePullback (α := a) U (E z)) :
    semiInvariants ℂ a theta ≃ₗ[ℂ]
      Representation.linearCharacterSpace (arrowTensorRep a d)
        (matrixWeightCharacter a theta) := by
  have hforward (p : semiInvariants ℂ a theta) :
      E.symm ⟨p.val, hdeg p.property⟩ ∈
        Representation.linearCharacterSpace (arrowTensorRep a d)
        (matrixWeightCharacter a theta) := by
    intro U
    refine E.injective (Subtype.ext ?_)
    rw [hmap, map_smul]
    simp only [LinearEquiv.apply_symm_apply, Submodule.coe_smul]
    change matrixGaugePullback (α := a) U p.val = (matrixWeightCharacter a theta U : ℂ) • p.val
    rw [matrixGaugePullback_eq_polynomialGaugePullback, matrixWeightCharacter_eq]
    exact p.property (linearGaugeOfMatrices (α := a) U)
  have hbackward (z : Representation.linearCharacterSpace (arrowTensorRep a d)
      (matrixWeightCharacter a theta)) : (E z : MvPolynomial (RepVar a) ℂ) ∈
        semiInvariants ℂ a theta := by
    intro g
    let U := matricesOfLinearGauge (α := a) g
    have he := congrArg (fun x ↦ (E x : MvPolynomial (RepVar a) ℂ)) (z.property U)
    rw [hmap] at he
    simp only [map_smul, Submodule.coe_smul] at he
    rw [matrixGaugePullback_eq_polynomialGaugePullback, matrixWeightCharacter_eq,
      linearGaugeOfMatrices_matricesOfLinearGauge] at he
    exact he
  exact
    { toFun p := ⟨E.symm ⟨p.val, hdeg p.property⟩, hforward p⟩
      invFun z := ⟨E z, hbackward z⟩
      map_add' p q := Subtype.ext
        (map_add E.symm ⟨p.val, hdeg p.property⟩ ⟨q.val, hdeg q.property⟩)
      map_smul' c p := Subtype.ext (map_smul E.symm c ⟨p.val, hdeg p.property⟩)
      left_inv p := Subtype.ext <|
        congrArg (fun q : weightedHomogeneousSubmodule ℂ
          (sigmaBlockWeight (J := fun e : ArrowIndex Q ↦ Fin (a e.2.1) × Fin (a e.1)))
            (blockDegree d) ↦ q.val) (E.apply_symm_apply ⟨p.val, hdeg p.property⟩)
      right_inv z := Subtype.ext (E.symm_apply_apply z.val) }

/-- The actual tensor-coordinate map identifies the full semi-invariant space with
its tensor character space, provided the scalar-gauge degree constraint is supplied. -/
def homogeneousTensorSemiInvariantEquiv (theta : Q → ℤ) (d : ArrowIndex Q → ℕ)
    (hdeg : semiInvariants ℂ a theta ≤
      weightedHomogeneousSubmodule ℂ sigmaBlockWeight (blockDegree d)) :
    semiInvariants ℂ a theta ≃ₗ[ℂ]
      Representation.linearCharacterSpace (arrowTensorRep a d) (matrixWeightCharacter a theta) :=
  semiInvariantCharacterEquiv_of_blockEquiv a theta d hdeg
    (multihomogeneousTensorEquiv (k := ℂ)
      (J := fun e : ArrowIndex Q ↦ Fin (a e.2.1) × Fin (a e.1)) d)
    (fun U z ↦ by
      change (multihomogeneousTensorEquiv d
        (Representation.piTensorProduct (arrowHomogeneousRep a d) U z) :
          MvPolynomial (RepVar a) ℂ) = _
      rw [Representation.piTensorProduct_apply]
      exact multihomogeneousTensorEquiv_gauge a d U z)

end Quiver.RepSpace.Spanning
