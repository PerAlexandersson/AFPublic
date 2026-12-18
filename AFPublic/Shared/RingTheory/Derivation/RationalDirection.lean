/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Algebraic.Integral
import AFPublic.Shared.RingTheory.Derivation.AlgebraicCoordinates

/-! # Derivations over a field with one rational parameter -/

public section

namespace Derivation

open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def asRelative (D : Derivation ℤ K K)
    (hd : ∀ a : k, D (algebraMap k K a) = 0) : Derivation k K K where
  toLinearMap :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun a x ↦ by
        change D (a • x) = a • D x
        rw [Algebra.smul_def a x, D.leibniz, hd a, smul_zero, add_zero,
          smul_eq_mul, Algebra.smul_def a (D x)] }
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- A derivation killing the base field differentiates polynomial evaluation by the chain rule. -/
theorem map_aeval_of_relative (D : Derivation ℤ K K)
    (hd : ∀ a : k, D (algebraMap k K a) = 0) (t : K) (p : k[X]) :
    D (aeval t p) = aeval t (derivative p) * D t :=
  (asRelative D hd).map_aeval p t

/-- A base-relative derivation is determined by its value at a rational parameter
over which the extension is finite. -/
theorem eq_smul_of_relative [CharZero k] (t : K)
    [FiniteDimensional (IntermediateField.adjoin k ({t} : Set K)) K]
    {D X : Derivation ℤ K K} (hd : ∀ a : k, D (algebraMap k K a) = 0)
    (hx : ∀ a : k, X (algebraMap k K a) = 0) (ht : X t = 1) : D = D t • X := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let f : Unit → K := fun _ ↦ t
  have hf : Set.range f = {t} := Set.range_const
  let : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range f)) K := by
    rw [hf]
    infer_instance
  have he : asRelative D hd = D t • asRelative X hx := by
    apply coordinateValues_injective_of_algebraic_field (k := k) f
    funext j
    change D t = D t * X t
    rw [ht, mul_one]
  exact Derivation.ext fun a ↦ Derivation.congr_fun he a

end Derivation
