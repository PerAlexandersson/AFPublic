/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-! # Derivations of the coefficients of multivariate polynomials -/

public section

namespace MvPolynomial

/-- A derivation on the coefficient field extends to the polynomial ring
with derivative zero on the variables. -/
theorem exists_coefficient_derivation {σ k : Type} [Field k] (D : Derivation ℤ k k) :
    ∃ δ : Derivation ℤ (MvPolynomial σ k) (MvPolynomial σ k),
      (∀ x, δ (C x) = C (D x)) ∧ ∀ i, δ (X i) = 0 := by
  let P := MvPolynomial σ k
  let dP : Derivation ℤ k P := (Algebra.linearMap k P).compDer D
  let ψ : k →ₐ[ℤ] TrivSqZeroExt P P :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℤ k P dP).val
  let x (i : σ) : TrivSqZeroExt P P := TrivSqZeroExt.inl (X i)
  let φ : P →ₐ[ℤ] TrivSqZeroExt P P :=
    { toRingHom := eval₂Hom ψ.toRingHom x
      commutes' := fun a ↦ by
        change eval₂Hom ψ.toRingHom x (algebraMap ℤ P a) = _
        rw [IsScalarTower.algebraMap_apply ℤ k P, MvPolynomial.algebraMap_eq, eval₂Hom_C]
        exact ψ.commutes a }
  have hC (a : k) : φ (C a) = ψ a := eval₂Hom_C _ _ a
  have hX (i : σ) : φ (X i) = x i := eval₂Hom_X' _ _ i
  have hφ : (TrivSqZeroExt.fstHom ℤ P P).comp φ = IsScalarTower.toAlgHom ℤ P P := by
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro a
      change (φ (C a)).fst = C a
      rw [hC]
      exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst dP a
    · intro i
      change (φ (X i)).fst = X i
      rw [hX]
      exact TrivSqZeroExt.fst_inl P (X i : P)
  let δ : Derivation ℤ P P :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℤ P P).symm ⟨φ, hφ⟩
  have hδ (p : P) : δ p = (φ p).snd :=
    TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨φ, hφ⟩ p
  refine ⟨δ, ?_, ?_⟩
  · intro a
    rw [hδ, hC]
    exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd dP a
  · intro i
    rw [hδ, hX]
    exact TrivSqZeroExt.snd_inl P (X i : P)

end MvPolynomial
