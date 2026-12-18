/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MultihomogeneousTensor
public import AFPublic.Shared.RepresentationTheory.GL.MatrixPolynomialCauchy
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.Polarization

/-! # Actual homogeneous arrow blocks and the gauge action -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Spanning

open MvPolynomial TauCeti
open scoped TensorProduct

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)

/-- The two endpoint gauges of one actual arrow. -/
def arrowGaugeHom (e : ArrowIndex Q) :
    (∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ) →*
      Matrix.GeneralLinearGroup (Fin (a e.2.1)) ℂ ×
        Matrix.GeneralLinearGroup (Fin (a e.1)) ℂ where
  toFun U := (U e.2.1, U e.1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The degree-`d e` polynomial space on an actual arrow, with the full vertex gauge action. -/
abbrev arrowHomogeneousRep (d : ArrowIndex Q → ℕ) (e : ArrowIndex Q) :
    Representation ℂ (∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
      (homogeneousSubmodule (Fin (a e.2.1) × Fin (a e.1)) ℂ (d e)) :=
  (matrixInverseGaugeRep (a e.2.1) (a e.1) (d e)).comp (arrowGaugeHom a e)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The factor representation acts by the corresponding inverse gauge substitution. -/
theorem coe_arrowHomogeneousRep (d : ArrowIndex Q → ℕ) (e : ArrowIndex Q)
    (U : ∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
    (p : homogeneousSubmodule (Fin (a e.2.1) × Fin (a e.1)) ℂ (d e)) :
    (arrowHomogeneousRep a d e U p : MvPolynomial (Fin (a e.2.1) × Fin (a e.1)) ℂ) =
      matrixPolynomialSubstitution (a e.2.1) (a e.1)
        (inverseTransposeGL (a e.2.1) (U e.2.1)) (U e.1) p := by
  exact coe_matrixPolynomialRep_apply _ _ _ _ _ _

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Including one arrow block commutes with the full inverse gauge pullback. -/
theorem rename_arrowMatrixSubstitution (e : ArrowIndex Q)
    (U : ∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
    (p : MvPolynomial (Fin (a e.2.1) × Fin (a e.1)) ℂ) :
    rename (Sigma.mk e) (matrixPolynomialSubstitution (a e.2.1) (a e.1)
      (inverseTransposeGL (a e.2.1) (U e.2.1)) (U e.1) p) =
        matrixGaugePullback U (rename (Sigma.mk e) p) := by
  have he : (rename (Sigma.mk e)).comp
      (matrixPolynomialSubstitution (a e.2.1) (a e.1)
        (inverseTransposeGL (a e.2.1) (U e.2.1)) (U e.1)) =
      (matrixGaugePullback U).comp (rename (Sigma.mk e)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨r, c⟩
    simp only [AlgHom.comp_apply, rename_X, matrixInverseGaugeSubstitution_X,
      map_sum, map_mul, rename_C, matrixGaugePullback, aeval_X,
      Matrix.mul_apply, Matrix.map_apply, representationMatrix, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact AlgHom.congr_fun he p

/-- The tensor-coordinate equivalence intertwines the actual gauge action, with
all dependent arrow-entry index types retained. -/
theorem multihomogeneousTensorEquiv_gauge (d : ArrowIndex Q → ℕ)
    (U : ∀ v, Matrix.GeneralLinearGroup (Fin (a v)) ℂ)
    (z : ⨂[ℂ] e : ArrowIndex Q,
      homogeneousSubmodule (Fin (a e.2.1) × Fin (a e.1)) ℂ (d e)) :
    (multihomogeneousTensorEquiv d
      (PiTensorProduct.map (fun e ↦ arrowHomogeneousRep a d e U) z) :
        MvPolynomial (RepVar a) ℂ) =
      matrixGaugePullback U (multihomogeneousTensorEquiv d z) := by
  apply multihomogeneousTensorEquiv_map
  intro e p
  rw [coe_arrowHomogeneousRep]
  exact rename_arrowMatrixSubstitution a e U p

end Quiver.RepSpace.Spanning
