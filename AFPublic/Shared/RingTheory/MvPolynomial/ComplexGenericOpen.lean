/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Finite.Defs
public import AFPublic.Shared.RingTheory.MvPolynomial.IndependentOpen
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.ComplexEmbedding

/-! # Rationally independent complex points in polynomial open sets -/

public section

namespace MvPolynomial

/-- Every nonzero complex polynomial is nonzero at some tuple
algebraically independent over the rationals. -/
theorem exists_independent_complex_of_ne_zero {σ : Type} [Finite σ]
    {f : MvPolynomial σ ℂ} (hf : f ≠ 0) :
    ∃ x : σ → ℂ, AlgebraicIndependent ℚ x ∧ eval x f ≠ 0 := by
  let P := MvPolynomial σ ℂ
  let K := FractionRing P
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := nonempty_fractionRing_to_complex σ
  let x : σ → K := algebraMap P K ∘ X
  have hx : AlgebraicIndependent ℂ x :=
    (algebraicIndependent_X σ ℂ).map' (f := IsScalarTower.toAlgHom ℂ P K)
      (IsFractionRing.injective P K)
  have hx' : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ ℂ).injective hx
  have hφ : AlgebraicIndependent ℚ (φ.toRatAlgHom ∘ x) :=
    hx'.map' (f := φ.toRatAlgHom) φ.injective
  have hg : Generically ℂ (fun y : σ → ℂ ↦ eval y f ≠ 0) := ⟨f, hf, fun _ h ↦ h⟩
  exact hg.exists_independent hφ

end MvPolynomial
