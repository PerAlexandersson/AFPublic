/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.GraphPresentation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Tactic

/-! # Localizing a polynomial graph presentation at its actual Jacobian -/

public section

noncomputable section

namespace Algebra.PreSubmersivePresentation

variable {R S T ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  [Finite ι] [Finite σ]

/-- The selected graph minor becomes a unit after adjoining its inverse. -/
def localizeJacobian (P : PreSubmersivePresentation R S ι σ)
    [IsLocalization.Away P.jacobian T] : SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) where
  __ := (SubmersivePresentation.localizationAway T P.jacobian).toPreSubmersivePresentation.comp P
  jacobian_isUnit := by
    rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
    exact (IsLocalization.map_units T (⟨P.jacobian, 1, by simp⟩ : Submonoid.powers P.jacobian)).mul
      (SubmersivePresentation.localizationAway T P.jacobian).jacobian_isUnit

/-- Localize at any polynomial making the original Jacobian a unit. -/
def localizeWithUnitJacobian (P : PreSubmersivePresentation R S ι σ) (r : S)
    [IsLocalization.Away r T] (hP : IsUnit (algebraMap S T P.jacobian)) :
    SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) where
  __ := (SubmersivePresentation.localizationAway T r).toPreSubmersivePresentation.comp P
  jacobian_isUnit := by
    rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
    exact hP.mul (SubmersivePresentation.localizationAway T r).jacobian_isUnit

/-- The selected localized presentation proves flatness over the original base. -/
theorem flat_localizeWithUnitJacobian (P : PreSubmersivePresentation R S ι σ) (r : S)
    [IsLocalization.Away r T] (hP : IsUnit (algebraMap S T P.jacobian)) : Module.Flat R T := by
  have : IsStandardSmooth R T := (P.localizeWithUnitJacobian (T := T) r hP).isStandardSmooth
  infer_instance

/-- This is flatness over the original source ring, not only over the diagonal ring. -/
theorem flat_localizeJacobian (P : PreSubmersivePresentation R S ι σ)
    [IsLocalization.Away P.jacobian T] : Module.Flat R T := by
  have : IsStandardSmooth R T := (P.localizeJacobian (T := T)).isStandardSmooth
  infer_instance

end Algebra.PreSubmersivePresentation
