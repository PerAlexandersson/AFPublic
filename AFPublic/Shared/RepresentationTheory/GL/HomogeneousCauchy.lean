/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.GL.ProductCharacter
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Equivariant homogeneous Cauchy decomposition

## Main declarations

* `TauCeti.matrixSymmetricRep`: the symmetric power of the external standard tensor.
* `TauCeti.homogeneousCauchyDecomposition`: its decomposition into equal-shape external
  Weyl modules for the two general linear groups.

Source: companion `prelim-the-three-arm-calculation`, revision `6b849680`.
The proof uses the degree-wise Schur Cauchy identity and the product-group unitary
character comparison. All imported Tau Ceti APIs are from the pinned `d91980bd`
dependency. No newer Tau Ceti source is copied or re-vendored.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open Matrix MvPolynomial
open scoped TensorProduct

namespace TauCeti

/-- The homogeneous degree-`d` representation on a rectangular tensor space. -/
abbrev matrixSymmetricRep (m n d : ℕ) :=
  ((stdRep ℂ m).externalTensor (stdRep ℂ n)).symmetricPower d

/-- One equal-shape summand in the homogeneous Cauchy decomposition. -/
abbrev cauchyShapeRep (m n : ℕ) {d : ℕ} (lam : d.Partition) :=
  (weylRepOfShape ℂ m (YoungDiagram.ofPartition lam)).externalTensor
    (weylRepOfShape ℂ n (YoungDiagram.ofPartition lam))

private theorem polynomial_trivial (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] : IsPolynomialRep (Representation.trivial ℂ (GL (Fin n) ℂ) V) := by
  classical
  let b := Module.finBasis ℂ V
  apply (isPolynomialRep_iff_forall_mem_polynomialFunctions b).mpr
  intro i j
  refine Matrix.GeneralLinearGroup.mem_polynomialFunctions.mpr ⟨C (if i = j then 1 else 0), ?_⟩
  intro g
  simp [Representation.trivial, LinearMap.toMatrix_apply, b,
    Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

private theorem symmetricPower_comp {G H V : Type*} [Monoid G] [Monoid H]
    [AddCommGroup V] [Module ℂ V] (rho : Representation ℂ G V) (f : H →* G) (d : ℕ) :
    (rho.symmetricPower d).comp f = Representation.symmetricPower (rho.comp f) d := by
  ext g : 1
  simp only [MonoidHom.comp_apply, Representation.symmetricPower_apply]

private theorem matrixSymmetricRep_rational_left (m n d : ℕ) :
    IsRationalRep ((matrixSymmetricRep m n d).comp (MonoidHom.inl _ _)) := by
  have h := ((isPolynomialRep_stdRep m).tprod
    (polynomial_trivial m (Fin n → ℂ))).symmetricPower d
  rw [matrixSymmetricRep, symmetricPower_comp, Representation.externalTensor_comp_inl]
  exact h.isRationalRep

private theorem matrixSymmetricRep_rational_right (m n d : ℕ) :
    IsRationalRep ((matrixSymmetricRep m n d).comp (MonoidHom.inr _ _)) := by
  have h := ((polynomial_trivial n (Fin m → ℂ)).tprod
    (isPolynomialRep_stdRep n)).symmetricPower d
  rw [matrixSymmetricRep, symmetricPower_comp, Representation.externalTensor_comp_inr]
  exact h.isRationalRep

private theorem cauchyShapeRep_rational_left (m n : ℕ) {d : ℕ} (lam : d.Partition) :
    IsRationalRep ((cauchyShapeRep m n lam).comp (MonoidHom.inl _ _)) := by
  rw [cauchyShapeRep, Representation.externalTensor_comp_inl]
  exact ((isPolynomialRep_weylRepOfShape m _).tprod (polynomial_trivial m _)).isRationalRep

private theorem cauchyShapeRep_rational_right (m n : ℕ) {d : ℕ} (lam : d.Partition) :
    IsRationalRep ((cauchyShapeRep m n lam).comp (MonoidHom.inr _ _)) := by
  rw [cauchyShapeRep, Representation.externalTensor_comp_inr]
  exact ((polynomial_trivial n _).tprod (isPolynomialRep_weylRepOfShape n _)).isRationalRep

/-- The rectangular symmetric-power character is the complete homogeneous polynomial
in the pairwise products of diagonal entries. -/
theorem char_matrixSymmetricRep_diagonal (m n d : ℕ)
    (s : Fin m → ℂˣ) (t : Fin n → ℂˣ) :
    (matrixSymmetricRep m n d).character (diagGL s, diagGL t) =
      eval (fun p : Fin m × Fin n ↦ (s p.1 : ℂ) * t p.2)
        (hsymm (Fin m × Fin n) ℂ d) := by
  let b := (Pi.basisFun ℂ (Fin m)).tensorProduct (Pi.basisFun ℂ (Fin n))
  have he (p : Fin m × Fin n) :
      ((stdRep ℂ m).externalTensor (stdRep ℂ n)) (diagGL s, diagGL t) (b p) =
        ((s p.1 : ℂ) * t p.2) • b p := by
    simp only [b, Module.Basis.tensorProduct_apply', Representation.externalTensor_apply_tmul,
      stdRep_diagGL_apply_basisFun, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, mul_comm]
  rw [matrixSymmetricRep, Representation.character, Representation.symmetricPower_apply,
    Module.Basis.trace_map_symmetricPower_of_apply b _ _ d he]
  rw [eval_hsymm]

/-- The equivariant homogeneous Cauchy decomposition, valid also for zero endpoint
rank or degree zero. Shapes beyond either row bound contribute zero summands. -/
theorem homogeneousCauchyDecomposition (m n d : ℕ) :
    Nonempty ((matrixSymmetricRep m n d).Equiv
      (Representation.directSum (fun lam : d.Partition ↦ cauchyShapeRep m n lam))) := by
  let _ (lam : d.Partition) : AddCommGroup
      ((weylModuleOfShape ℂ m (YoungDiagram.ofPartition lam)).toSubmodule ⊗[ℂ]
        (weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule) :=
    TensorProduct.addCommGroup
  apply nonempty_equiv_of_character_diagGL_product_eq
    (σ := Representation.directSum (fun lam : d.Partition ↦ cauchyShapeRep m n lam))
    (matrixSymmetricRep_rational_left m n d) (matrixSymmetricRep_rational_right m n d)
  · change IsRationalRep (Representation.directSum
      (fun lam : d.Partition ↦ (cauchyShapeRep m n lam).comp (MonoidHom.inl _ _)))
    exact IsRationalRep.directSum (fun lam ↦ cauchyShapeRep_rational_left m n lam)
  · change IsRationalRep (Representation.directSum
      (fun lam : d.Partition ↦ (cauchyShapeRep m n lam).comp (MonoidHom.inr _ _)))
    exact IsRationalRep.directSum (fun lam ↦ cauchyShapeRep_rational_right m n lam)
  · intro s t
    rw [char_matrixSymmetricRep_diagonal, Representation.char_directSum]
    simp only [cauchyShapeRep, Representation.char_externalTensor,
      char_weylRepOfShape_ofPartition_diagonal]
    exact (sum_aeval_schurPoly_mul_aeval_schurPoly
      (R := ℂ) (fun i ↦ (s i : ℂ)) (fun j ↦ (t j : ℂ)) d).symm

end TauCeti
