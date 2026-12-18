/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.GL.HomogeneousCauchy
public import AFPublic.Shared.RepresentationTheory.GL.SymmetricPolynomialCoordinates
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Tactic

/-! # Cauchy decomposition on the matrix-polynomial coordinate space -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix MvPolynomial
open scoped TensorProduct

namespace TauCeti

/-- The basis of matrix entries in the external standard tensor. -/
abbrev matrixEntryBasis (m n : ℕ) :=
  (Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))

/-- Homogeneous matrix polynomials with the external standard tensor action. -/
abbrev matrixPolynomialRep (m n d : ℕ) :=
  homogeneousPolynomialRep (matrixEntryBasis m n)
    ((stdRep ℂ m).externalTensor (stdRep ℂ n)) d

/-- The substitution `Z ↦ gᵀ Z h`, written on the actual matrix-coordinate variables. -/
def matrixPolynomialSubstitution (m n : ℕ) (g : GL (Fin m) ℂ) (h : GL (Fin n) ℂ) :
    MvPolynomial (Fin m × Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m × Fin n) ℂ :=
  aeval fun p ↦ ∑ i : Fin m, ∑ j : Fin n, C ((g : Matrix _ _ ℂ) i p.1 *
    (h : Matrix _ _ ℂ) j p.2) * X (i, j)

/-- The basis-coordinate action is the stated matrix-variable substitution. -/
theorem matrixPolynomialSubstitution_eq (m n : ℕ) (g : GL (Fin m) ℂ) (h : GL (Fin n) ℂ) :
    basisPolynomialSubstitution (matrixEntryBasis m n)
      (((stdRep ℂ m).externalTensor (stdRep ℂ n)) (g, h)) =
        matrixPolynomialSubstitution m n g h := by
  ext ⟨a, b⟩
  simp only [basisPolynomialSubstitution, matrixPolynomialSubstitution, aeval_X,
    Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, matrixEntryBasis,
    Module.Basis.tensorProduct_apply',
    Representation.externalTensor_apply_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, stdRep_apply_apply, Pi.basisFun_apply, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.col_apply, smul_eq_mul, smul_eq_C_mul,
    Fintype.sum_prod_type, mul_comm]

/-- The representation acts on the actual polynomial by the actual substitution. -/
theorem coe_matrixPolynomialRep_apply (m n d : ℕ) (g : GL (Fin m) ℂ)
    (h : GL (Fin n) ℂ) (p : homogeneousSubmodule (Fin m × Fin n) ℂ d) :
    (matrixPolynomialRep m n d (g, h) p : MvPolynomial (Fin m × Fin n) ℂ) =
      matrixPolynomialSubstitution m n g h p := by
  rw [coe_homogeneousPolynomialRep_apply, matrixPolynomialSubstitution_eq]

/-- The abstract homogeneous Cauchy theorem on the actual matrix-coordinate space. -/
theorem matrixPolynomialCauchyDecomposition (m n d : ℕ) :
    Nonempty ((matrixPolynomialRep m n d).Equiv
      (Representation.directSum fun lam : d.Partition ↦ cauchyShapeRep m n lam)) := by
  obtain ⟨e⟩ := homogeneousCauchyDecomposition m n d
  exact ⟨(symmetricPolynomialRepEquiv (matrixEntryBasis m n)
    ((stdRep ℂ m).externalTensor (stdRep ℂ n)) d).symm.trans e⟩

/-- The inverse-transpose automorphism of the general linear group. -/
def inverseTransposeGL (n : ℕ) : GL (Fin n) ℂ ≃* GL (Fin n) ℂ :=
  (MulEquiv.inv' _).trans (GeneralLinearGroup.transposeMulEquiv (Fin n)).symm

@[simp] theorem coe_inverseTransposeGL (n : ℕ) (g : GL (Fin n) ℂ) :
    (inverseTransposeGL n g : Matrix (Fin n) (Fin n) ℂ) =
      ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ := rfl

/-- Restricting the first GL factor to inverse transpose gives inverse gauge substitution. -/
def matrixInverseGaugeHom (m n : ℕ) :
    GL (Fin m) ℂ × GL (Fin n) ℂ →* GL (Fin m) ℂ × GL (Fin n) ℂ :=
  MonoidHom.prodMap (inverseTransposeGL m).toMonoidHom (MonoidHom.id _)

/-- The actual matrix-polynomial representation in the inverse gauge convention. -/
abbrev matrixInverseGaugeRep (m n d : ℕ) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ)
      (homogeneousSubmodule (Fin m × Fin n) ℂ d) :=
  (matrixPolynomialRep m n d).comp (matrixInverseGaugeHom m n)

/-- On each coordinate the head factor acts by its inverse, with no transpose remaining. -/
theorem matrixInverseGaugeSubstitution_X (m n : ℕ) (g : GL (Fin m) ℂ)
    (h : GL (Fin n) ℂ) (a : Fin m) (b : Fin n) :
    matrixPolynomialSubstitution m n (inverseTransposeGL m g) h (X (a, b)) =
      ∑ i : Fin m, ∑ j : Fin n,
        C (((g⁻¹ : GL (Fin m) ℂ) : Matrix _ _ ℂ) a i *
          (h : Matrix _ _ ℂ) j b) * X (i, j) := by
  simp only [matrixPolynomialSubstitution, aeval_X, coe_inverseTransposeGL, transpose_apply]

/-- Restriction of Cauchy to the exact inverse gauge action on an arrow.
The first Weyl factor is restricted along inverse transpose. -/
theorem matrixInverseGaugeCauchyDecomposition (m n d : ℕ) :
    Nonempty ((matrixInverseGaugeRep m n d).Equiv
      ((Representation.directSum fun lam : d.Partition ↦ cauchyShapeRep m n lam).comp
        (matrixInverseGaugeHom m n))) := by
  obtain ⟨e⟩ := matrixPolynomialCauchyDecomposition m n d
  exact ⟨.mk e.toLinearEquiv (fun g ↦ e.isIntertwining' (matrixInverseGaugeHom m n g))⟩

end TauCeti
