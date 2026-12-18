/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Moduli.NormalizedGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import Mathlib.Tactic

/-!
# Change of frames on representation coordinates over arbitrary algebras

## Main declarations

* `representationMatrix`: matrices read from the existing AF representation coordinates.
* `gaugeAct`: the vertexwise conjugation action over any commutative ring.
* `gaugeAct_one`, `gaugeAct_mul`: the action identities.
* `gaugeAct_scalar`: simultaneous scalars fix every arrow block.
* `gaugeAct_map`: naturality along arbitrary ring homomorphisms.
* `gaugeAct_normalize`: normalization preserves the representation-space action.

Source: fine-model roadmap, Step 2. Unlike the field-only linear representation-space
API, these formulas apply to every commutative value algebra, including nonreduced ones.
The indexing and matrix orientation are those of AF's `RepVar` and `matrixDifferential`.
-/

public section

namespace Quiver.RepSpace.Moduli

variable {Q : Type} [Quiver.{0} Q] {b : Q → ℕ}
variable {R S : Type} [CommRing R] [CommRing S]

/-- Read an arrow block from the existing AF matrix-entry indexing. -/
@[expose] def representationMatrix (x : RepVar b → R) (i j : Q) (a : i ⟶ j) :
    Matrix (Fin (b j)) (Fin (b i)) R := fun r s ↦ x ⟨⟨i, j, a⟩, r, s⟩

/-- Change of frames on coordinates, valid over arbitrary commutative rings. -/
@[expose] def gaugeAct (g : GaugePoints b R) (x : RepVar b → R) : RepVar b → R :=
  fun v ↦ ((g v.1.2.1).val * representationMatrix x v.1.1 v.1.2.1 v.1.2.2 *
    ((g v.1.1)⁻¹).val) v.2.1 v.2.2

/-- The arrow block of the action is exactly matrix conjugation. -/
theorem representationMatrix_gaugeAct (g : GaugePoints b R) (x : RepVar b → R)
    (i j : Q) (a : i ⟶ j) :
    representationMatrix (gaugeAct g x) i j a =
      (g j).val * representationMatrix x i j a * ((g i)⁻¹).val := rfl

@[simp] theorem gaugeAct_one (x : RepVar b → R) : gaugeAct (1 : GaugePoints b R) x = x := by
  funext v
  rcases v with ⟨⟨i, j, a⟩, r, s⟩
  change ((1 : Matrix (Fin (b j)) (Fin (b j)) R) * representationMatrix x i j a *
    (1 : Matrix (Fin (b i)) (Fin (b i)) R)) r s = _
  simp only [Matrix.one_mul, Matrix.mul_one]
  rfl

/-- Composition of arbitrary-ring gauge changes is the group action law. -/
theorem gaugeAct_mul (g h : GaugePoints b R) (x : RepVar b → R) :
    gaugeAct (g * h) x = gaugeAct g (gaugeAct h x) := by
  funext v
  rcases v with ⟨⟨i, j, a⟩, r, s⟩
  change (((g j * h j).val * representationMatrix x i j a *
    ((g i * h i)⁻¹).val) r s) =
      ((g j).val * representationMatrix (gaugeAct h x) i j a * ((g i)⁻¹).val) r s
  rw [representationMatrix_gaugeAct]
  simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

/-- The common scalar subgroup fixes every arrow block, over all commutative rings. -/
theorem gaugeAct_scalar (c : Rˣ) (x : RepVar b → R) : gaugeAct (scalarPoints b R c) x = x := by
  funext v
  rcases v with ⟨⟨i, j, a⟩, r, s⟩
  have hi : ((scalarPoints b R c) i)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin (b i)) c⁻¹ :=
    (map_inv (Matrix.GeneralLinearGroup.scalar (Fin (b i))) c).symm
  change (((Matrix.GeneralLinearGroup.scalar (Fin (b j)) c).val *
    representationMatrix x i j a * (((scalarPoints b R c) i)⁻¹).val) r s) = _
  rw [hi, Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (c : R) * x ⟨⟨i, j, a⟩, r, s⟩ * (c⁻¹ : Rˣ) = _
  calc
    _ = ((c : R) * (c⁻¹ : Rˣ)) * x ⟨⟨i, j, a⟩, r, s⟩ := by ring
    _ = _ := by simp

/-- Arbitrary base change commutes with the arrow action, also for nonreduced rings. -/
theorem gaugeAct_map (f : R →+* S) (g : GaugePoints b R) (x : RepVar b → R) :
    (fun v ↦ f (gaugeAct g x v)) = gaugeAct (gaugeMap b f g) (fun v ↦ f (x v)) := by
  funext v
  rcases v with ⟨⟨i, j, a⟩, r, s⟩
  change (((g j).val * representationMatrix x i j a * ((g i)⁻¹).val).map f) r s = _
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

variable [Fintype Q] (r : Q → ℤ) (hr : ∑ i, r i * (b i : ℤ) = 1)

/-- The full gauge action factors through the normalized group retraction. -/
theorem gaugeAct_normalize (g : GaugePoints b R) (x : RepVar b → R) :
    gaugeAct (normalize b r hr g).val x = gaugeAct g x := by
  change gaugeAct (scalarPoints b R (framingCharacter b r g)⁻¹ * g) x = _
  rw [gaugeAct_mul, gaugeAct_scalar]

end Quiver.RepSpace.Moduli
