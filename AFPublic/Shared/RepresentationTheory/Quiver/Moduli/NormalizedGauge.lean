/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Normalized gauge groups over arbitrary commutative rings

## Main declarations

* `GaugePoints`: the product of general linear groups over a commutative ring.
* `framingCharacter_scalar`: the determinant character restricts to the identity on scalars
  when the framing has weighted sum one.
* `splitGauge`: the product decomposition into scalars and the character kernel.
* `splitGauge_natural`: the decomposition commutes with every ring homomorphism.

Source: King, Proposition 5.3; fine-model roadmap, Step 2. Unlike the field-only
`Reduction.PrimitiveGaugeTwist`, these constructions also apply to nonreduced algebras.
No characteristic, sincerity, acyclicity or algebraic-closedness hypothesis is needed.
-/

public section

namespace Quiver.RepSpace.Moduli

universe u v w

variable {Q : Type u} [Fintype Q] (b : Q → ℕ)
variable (R : Type v) [CommRing R]

/-- The points of the product of the vertex general linear groups. -/
abbrev GaugePoints := ∀ i : Q, GL (Fin (b i)) R

/-- Simultaneous scalar matrices over an arbitrary commutative ring. -/
@[expose] def scalarPoints : Rˣ →* GaugePoints b R where
  toFun c i := Matrix.GeneralLinearGroup.scalar (Fin (b i)) c
  map_one' := by funext i; exact map_one _
  map_mul' c d := by funext i; exact map_mul _ c d

variable {R}

omit [Fintype Q] in
/-- Scalar changes of frame are central, also over nonreduced rings. -/
theorem scalarPoints_commute (c : Rˣ) (g : GaugePoints b R) :
    Commute (scalarPoints b R c) g := by
  funext i
  exact Matrix.GeneralLinearGroup.scalar_commute c (g i)

/-- The integral determinant character used to normalize the frames. -/
@[expose] def framingCharacter (r : Q → ℤ) : GaugePoints b R →* Rˣ where
  toFun g := ∏ i, Matrix.GeneralLinearGroup.det (g i) ^ r i
  map_one' := by simp
  map_mul' g h := by simp [mul_zpow, Finset.prod_mul_distrib]

/-- The character on simultaneous scalars is its dimension-weighted power. -/
theorem framingCharacter_scalar (r : Q → ℤ) (c : Rˣ) :
    framingCharacter b r (scalarPoints b R c) = c ^ (∑ i, r i * (b i : ℤ)) := by
  simp only [framingCharacter, MonoidHom.coe_mk, OneHom.coe_mk, scalarPoints,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  simp_rw [← zpow_natCast, ← zpow_mul, mul_comm (b _ : ℤ)]
  classical
  induction Finset.univ (α := Q) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

/-- The normalized group is the actual kernel subgroup. -/
abbrev NormalizedPoints (r : Q → ℤ) := (framingCharacter (R := R) b r).ker

variable (r : Q → ℤ) (hr : ∑ i, r i * (b i : ℤ) = 1)

/-- Multiplication by the inverse framing character gives a group retraction. -/
@[expose] def normalize : GaugePoints b R →* NormalizedPoints (R := R) b r where
  toFun g := ⟨scalarPoints b R (framingCharacter b r g)⁻¹ * g, by
    change framingCharacter b r (scalarPoints b R (framingCharacter b r g)⁻¹ * g) = 1
    rw [map_mul, framingCharacter_scalar, hr, zpow_one, inv_mul_cancel]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    change scalarPoints b R (framingCharacter b r (g * h))⁻¹ * (g * h) = _
    rw [map_mul, mul_inv, map_mul]
    exact (scalarPoints_commute b ((framingCharacter b r h)⁻¹) g).mul_mul_mul_comm _ _

/-- Normalization fixes exactly the character kernel. -/
@[simp] theorem normalize_coe (g : NormalizedPoints (R := R) b r) :
    normalize b r hr (g : GaugePoints b R) = g := by
  apply Subtype.ext
  change scalarPoints b R (framingCharacter b r (g : GaugePoints b R))⁻¹ * g.val = g.val
  rw [g.property]
  simp

/-- The product splitting is valid on every commutative ring of points. -/
@[expose] def splitGauge : GaugePoints b R ≃* Rˣ × NormalizedPoints (R := R) b r where
  toFun g := (framingCharacter b r g, normalize b r hr g)
  invFun ch := scalarPoints b R ch.1 * ch.2.val
  left_inv g := by
    change scalarPoints b R (framingCharacter b r g) *
      (scalarPoints b R (framingCharacter b r g)⁻¹ * g) = g
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  right_inv ch := by
    apply Prod.ext
    · change framingCharacter b r (scalarPoints b R ch.1 * ch.2.val) = ch.1
      rw [map_mul, framingCharacter_scalar, hr, zpow_one, ch.2.property, mul_one]
    · apply Subtype.ext
      change scalarPoints b R
        (framingCharacter b r (scalarPoints b R ch.1 * ch.2.val))⁻¹ *
          (scalarPoints b R ch.1 * ch.2.val) = ch.2.val
      rw [map_mul, framingCharacter_scalar, hr, zpow_one, ch.2.property, mul_one,
        ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  map_mul' g h := Prod.ext (map_mul _ g h) (map_mul _ g h)

variable {S : Type w} [CommRing S]

/-- Base change of matrices, along any ring map. -/
@[expose] def gaugeMap (f : R →+* S) : GaugePoints b R →* GaugePoints b S where
  toFun g i := Matrix.GeneralLinearGroup.map f (g i)
  map_one' := by funext i; exact map_one _
  map_mul' g h := by funext i; exact map_mul _ (g i) (h i)

omit [Fintype Q] in
@[simp] theorem gaugeMap_scalar (f : R →+* S) (c : Rˣ) :
    gaugeMap b f (scalarPoints b R c) = scalarPoints b S (Units.map f c) := by
  funext i
  apply Units.ext
  ext j l
  by_cases h : j = l <;>
    simp [gaugeMap, scalarPoints, Matrix.GeneralLinearGroup.map, Matrix.scalar_apply,
      h]

/-- The character is natural on all algebras, without a reducedness assumption. -/
@[simp] theorem framingCharacter_map (f : R →+* S) (g : GaugePoints b R) :
    framingCharacter b r (gaugeMap b f g) = Units.map f (framingCharacter b r g) := by
  simp [framingCharacter, gaugeMap, Matrix.GeneralLinearGroup.map_det]

/-- Base change preserves the character kernel. -/
@[expose] def normalizedMap (f : R →+* S) :
    NormalizedPoints (R := R) b r →* NormalizedPoints (R := S) b r where
  toFun g := ⟨gaugeMap b f g.val, by
    change framingCharacter b r (gaugeMap b f g.val) = 1
    rw [framingCharacter_map, g.property, map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' g h := by apply Subtype.ext; exact map_mul _ g.val h.val

/-- Normalization commutes with arbitrary base change. -/
@[simp] theorem normalize_map (f : R →+* S) (g : GaugePoints b R) :
    normalize b r hr (gaugeMap b f g) = normalizedMap b r f (normalize b r hr g) := by
  apply Subtype.ext
  change scalarPoints b S (framingCharacter b r (gaugeMap b f g))⁻¹ * gaugeMap b f g =
    gaugeMap b f (scalarPoints b R (framingCharacter b r g)⁻¹ * g)
  simp only [map_mul, gaugeMap_scalar, framingCharacter_map, map_inv]

/-- The splitting is natural on all commutative algebras, including nonreduced ones. -/
theorem splitGauge_natural (f : R →+* S) (g : GaugePoints b R) :
    splitGauge b r hr (gaugeMap b f g) =
      (Units.map f (splitGauge b r hr g).1,
        normalizedMap b r f (splitGauge b r hr g).2) := by
  exact Prod.ext (framingCharacter_map b r f g) (normalize_map b r hr f g)

end Quiver.RepSpace.Moduli
