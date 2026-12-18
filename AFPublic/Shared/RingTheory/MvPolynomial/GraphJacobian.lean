/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphSmooth
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! # Selected polynomial-map Jacobians and actual localized flatness -/

public section

noncomputable section

namespace MvPolynomial

variable {k α β : Type*} [CommRing k] [Fintype α] [DecidableEq α] [Finite β]

/-- The selected Jacobian, with rows indexed by selected input variables. -/
@[expose] def polynomialJacobianMinor (f : α → MvPolynomial β k) (e : α → β) :
    MvPolynomial β k := (Matrix.of fun i j => pderiv (e i) (f j)).det

/-- Add the selected variables to the complete graph presentation. -/
@[expose] def polynomialGraphPrePresentation (f : α → MvPolynomial β k) (e : α ↪ β) :
    let _ := polynomialMapAlgebra f
    Algebra.PreSubmersivePresentation (MvPolynomial α k) (MvPolynomial β k) β α := by
  let _ := polynomialMapAlgebra f
  exact { polynomialGraphPresentation f with map := e, map_inj := e.injective }

omit [Finite β] in
/-- Each relation has the negative selected differential of the original polynomial map. -/
theorem polynomialGraphPrePresentation_jacobian (f : α → MvPolynomial β k) (e : α ↪ β) :
    let _ := polynomialMapAlgebra f
    (polynomialGraphPrePresentation f e).jacobian =
      (-1) ^ Fintype.card α * polynomialJacobianMinor f e := by
  let _ := polynomialMapAlgebra f
  let P := polynomialGraphPrePresentation f e
  rw [P.jacobian_eq_jacobiMatrix_det]
  change polynomialGraphEval f P.jacobiMatrix.det = _
  have he : (P.jacobiMatrix.map (polynomialGraphEval f)) =
      -(Matrix.of fun i j => pderiv (e i) (f j)) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      P, polynomialGraphPrePresentation, polynomialGraphPresentation,
      polynomialGraphRelation, map_sub, pderiv_C, pderiv_map, zero_sub,
      map_neg, polynomialGraphEval_map_C, Matrix.neg_apply, Matrix.of_apply]
  have hd : polynomialGraphEval f P.jacobiMatrix.det =
      (P.jacobiMatrix.map (polynomialGraphEval f)).det :=
    (polynomialGraphEval f).map_det P.jacobiMatrix
  rw [hd, he, Matrix.det_neg]
  rfl

/-- A selected minor made invertible in an actual localization gives flatness
for the actual polynomial coordinate map over the full source ring. -/
theorem polynomialMap_flat_of_localized_minor (f : α → MvPolynomial β k) (e : α ↪ β)
    {L : Type*} [CommRing L] [Algebra (MvPolynomial β k) L]
    (r : MvPolynomial β k) [IsLocalization.Away r L]
    (hminor : IsUnit (algebraMap (MvPolynomial β k) L (polynomialJacobianMinor f e))) :
    ((algebraMap (MvPolynomial β k) L).comp (eval₂Hom C f)).Flat := by
  let _ := polynomialMapAlgebra f
  let _ : Algebra (MvPolynomial α k) L :=
    ((algebraMap (MvPolynomial β k) L).comp (eval₂Hom C f)).toAlgebra
  let _ : IsScalarTower (MvPolynomial α k) (MvPolynomial β k) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Module.Flat (MvPolynomial α k) L
  apply Algebra.PreSubmersivePresentation.flat_localizeWithUnitJacobian
    (polynomialGraphPrePresentation f e) r
  rw [polynomialGraphPrePresentation_jacobian, map_mul, map_pow, map_neg, map_one]
  exact (isUnit_one.neg : IsUnit (-1 : L)).pow _ |>.mul hminor

end MvPolynomial
