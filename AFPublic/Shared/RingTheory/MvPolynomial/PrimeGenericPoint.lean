/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Prime

/-!
# The explicit field-valued generic point of a polynomial prime

## Main declarations

* `MvPolynomial.primeGenericPointHom`: quotient followed by passage to the fraction field.
* `MvPolynomial.primeGenericPoint_eq_zero_iff`: its kernel is exactly the prime ideal.
* `MvPolynomial.primeGenericPoint_avoids`: every prescribed nonzero residue survives.

Source: companion `local-extension-blocks-and-residues`, generic points of moving
codimension-two support components. No closed-point or scheme genericity premise is used.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ : Type*} [Field k]

/-- The function field of the affine prime component. -/
abbrev PrimeFunctionField (I : Ideal (MvPolynomial σ k)) :=
  FractionRing (MvPolynomial σ k ⧸ I)

/-- The canonical generic point is an explicit homomorphism, with no choice of coordinates. -/
def primeGenericPointHom (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    MvPolynomial σ k →+* PrimeFunctionField I :=
  (algebraMap (MvPolynomial σ k ⧸ I) (PrimeFunctionField I)).comp (Ideal.Quotient.mk I)

/-- Coordinate values of the generic point. -/
def primeGenericPoint (I : Ideal (MvPolynomial σ k)) [I.IsPrime] : σ → PrimeFunctionField I :=
  fun a ↦ primeGenericPointHom I (X a)

/-- Polynomial evaluation at the generic point is the canonical quotient-field map. -/
theorem eval₂_primeGenericPoint (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    (P : MvPolynomial σ k) :
    eval₂Hom ((primeGenericPointHom I).comp C) (primeGenericPoint I) P =
      primeGenericPointHom I P := by
  have he : eval₂Hom ((primeGenericPointHom I).comp C) (primeGenericPoint I) =
      primeGenericPointHom I := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro a
      simp [primeGenericPoint]
  exact RingHom.congr_fun he P

/-- The generic-point map has precisely the prescribed prime as its kernel. -/
theorem primeGenericPoint_eq_zero_iff (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    (P : MvPolynomial σ k) : primeGenericPointHom I P = 0 ↔ P ∈ I := by
  change algebraMap (MvPolynomial σ k ⧸ I) (PrimeFunctionField I) (Ideal.Quotient.mk I P) =
    0 ↔ P ∈ I
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

/-- Every function outside the prime is nonzero at its generic point. -/
theorem primeGenericPoint_avoids (I : Ideal (MvPolynomial σ k)) [I.IsPrime]
    {P : MvPolynomial σ k} (hP : P ∉ I) : primeGenericPointHom I P ≠ 0 :=
  mt (primeGenericPoint_eq_zero_iff I P).mp hP

end MvPolynomial
