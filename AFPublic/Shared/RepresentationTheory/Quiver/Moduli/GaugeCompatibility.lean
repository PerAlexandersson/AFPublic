/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.GaugeAction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveGaugeTwist
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-!
# Compatibility of matrix gauges with AF's linear gauges

## Main declarations

* `linearGaugeEquiv`: the group equivalence between matrix and AF gauge conventions.
* `toMatrix_linearGauge`: its exact matrix formula, without a transpose or inverse.
* `linearGauge_det`: agreement of the two unit-valued determinants.
* `gaugeAct_eq_arrowCoords`: agreement of the forward representation actions.
* `linearGauge_scalar`, `linearGauge_character`, `linearGauge_normalize`: compatibility
  with AF's scalar subgroup, determinant character and neutralization.

Source: King fine-model roadmap, Step 3. This is the AF compatibility layer; the
underlying vertex equivalences are Mathlib's standard matrix/linear equivalences.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Moduli

variable {k Q : Type} [Field k] [Quiver.{0} Q] (b : Q → ℕ)

/-- The canonical vertexwise matrix/linear gauge equivalence, in the forward convention. -/
@[expose] def linearGaugeEquiv : GaugePoints b k ≃*
    GaugeGroup k Q (fun i ↦ Fin (b i) → k) where
  toFun g i := (LinearMap.GeneralLinearGroup.generalLinearEquiv k _)
    (Matrix.GeneralLinearGroup.toLin (g i))
  invFun g i := Matrix.GeneralLinearGroup.toLin.symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm (g i))
  left_inv g := by funext i; simp
  right_inv g := by funext i; simp
  map_mul' g h := by funext i; simp only [Pi.mul_apply, map_mul]

omit [Quiver Q] in
/-- The matrix of a transported vertex map is the original matrix itself. -/
@[simp] theorem toMatrix_linearGauge (g : GaugePoints b k) (i : Q) :
    LinearMap.toMatrix' (linearGaugeEquiv b g i).toLinearMap = (g i).val := by
  change LinearMap.toMatrix' (Matrix.toLin' (g i).val) = _
  exact LinearMap.toMatrix'_toLin' _

omit [Quiver Q] in
/-- The inverse vertex matrices agree as well. -/
@[simp] theorem toMatrix_linearGauge_symm (g : GaugePoints b k) (i : Q) :
    LinearMap.toMatrix' (linearGaugeEquiv b g i).symm.toLinearMap = ((g i)⁻¹).val := by
  change LinearMap.toMatrix' (Matrix.toLin' ((g i)⁻¹).val) = _
  exact LinearMap.toMatrix'_toLin' _

omit [Quiver Q] in
/-- Compatibility includes the determinant as a unit, not just its underlying scalar. -/
@[simp] theorem linearGauge_det (g : GaugePoints b k) (i : Q) :
    LinearEquiv.det (linearGaugeEquiv b g i) = Matrix.GeneralLinearGroup.det (g i) := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', toMatrix_linearGauge]
  rfl

/-- The matrix-coordinate arrow action is exactly AF's forward gauge action. -/
theorem gaugeAct_eq_arrowCoords (g : GaugePoints b k) (A : CoordRep k Q b) :
    gaugeAct g (arrowCoords b b k A) = arrowCoords b b k (linearGaugeEquiv b g • A) := by
  funext v
  rcases v with ⟨⟨i, j, a⟩, r, s⟩
  change ((g j).val * representationMatrix (arrowCoords b b k A) i j a *
    ((g i)⁻¹).val) r s = _
  change _ = LinearMap.toMatrix'
    ((linearGaugeEquiv b g j).toLinearMap.comp
      ((A i j a).comp (linearGaugeEquiv b g i).symm.toLinearMap)) r s
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
    toMatrix_linearGauge, toMatrix_linearGauge_symm, Matrix.mul_assoc]
  rfl

omit [Quiver Q] in
/-- Simultaneous scalar matrices are the existing AF scalar gauges. -/
@[simp] theorem linearGauge_scalar (c : kˣ) :
    linearGaugeEquiv b (scalarPoints b k c) = Reduction.scalarGauge b c := by
  funext i
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.toMatrix'.injective
  rw [toMatrix_linearGauge]
  ext r s
  simp [scalarPoints, Reduction.scalarGauge, LinearMap.toMatrix'_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, Pi.single_apply]

variable [Fintype Q] (r : Q → ℤ)

omit [Quiver Q] in
/-- The determinant characters agree with the original AF labels. -/
@[simp] theorem linearGauge_character (g : GaugePoints b k) :
    Reduction.determinantCharacter b r (linearGaugeEquiv b g) = framingCharacter b r g := by
  change (∏ i, LinearEquiv.det (linearGaugeEquiv b g i) ^ r i) =
    ∏ i, Matrix.GeneralLinearGroup.det (g i) ^ r i
  simp only [linearGauge_det]

omit [Quiver Q] in
/-- The normalized group acts through the same neutral gauges used in the AF geometry. -/
theorem linearGauge_normalize (hr : ∑ i, r i * (b i : ℤ) = 1) (g : GaugePoints b k) :
    linearGaugeEquiv b (normalize b r hr g).val =
      Reduction.neutralGauge b r (linearGaugeEquiv b g) := by
  change linearGaugeEquiv b (scalarPoints b k (framingCharacter b r g)⁻¹ * g) = _
  rw [map_mul, linearGauge_scalar]
  change _ = Reduction.scalarGauge b
    (Reduction.determinantCharacter b r (linearGaugeEquiv b g))⁻¹ * linearGaugeEquiv b g
  rw [linearGauge_character]

end Quiver.RepSpace.Moduli
