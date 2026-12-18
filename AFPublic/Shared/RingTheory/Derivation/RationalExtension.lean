/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Derivations of purely transcendental extensions

A derivation on the coefficient field and arbitrary values on the variables determine a
derivation of the rational function field. Evaluation into a trivial square-zero extension
combines the coefficient and variable data on the polynomial ring, then localization
extends the resulting derivation to fractions.
-/

public section

namespace Derivation

open MvPolynomial

section

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

local notation "P" => MvPolynomial σ K
local notation "L" => FractionRing P
local notation "ι" => algebraMap P L

/-- A derivation of the coefficient field extends to the rational function field with any
prescribed values on the variables. -/
theorem exists_rational_extension (d : Derivation k K K) (v : σ → L) :
    ∃ D : Derivation k L L, (∀ a, D (ι (C a)) = ι (C (d a))) ∧
      (∀ i, D (ι (X i)) = v i) := by
  let dL : Derivation k K L := (Algebra.linearMap K L).compDer d
  let ψ : K →ₐ[k] TrivSqZeroExt L L :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift k K L dL).val
  let x (i : σ) : TrivSqZeroExt L L := TrivSqZeroExt.inl (ι (X i)) + TrivSqZeroExt.inr (v i)
  let φ : P →ₐ[k] TrivSqZeroExt L L :=
    { toRingHom := eval₂Hom ψ.toRingHom x
      commutes' := fun a ↦ by
        change eval₂Hom ψ.toRingHom x (algebraMap k P a) = _
        rw [IsScalarTower.algebraMap_apply k K P, MvPolynomial.algebraMap_eq, eval₂Hom_C]
        exact ψ.commutes a }
  have hφC (a : K) : φ (C a) = ψ a := eval₂Hom_C _ _ a
  have hφX (i : σ) : φ (X i) = x i := eval₂Hom_X' _ _ i
  have hφ : (TrivSqZeroExt.fstHom k L L).comp φ = IsScalarTower.toAlgHom k P L := by
    refine AlgHom.toRingHom_injective (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_)
    · change (φ (C a)).fst = ι (C a)
      calc
        (φ (C a)).fst = algebraMap K L a := by
          rw [hφC]
          exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst dL a
        _ = ι (C a) := by rw [IsScalarTower.algebraMap_apply K P L, MvPolynomial.algebraMap_eq]
    · change (φ (X i)).fst = ι (X i)
      rw [hφX]
      simp [x]
  let dP : Derivation k P L := (TauCeti.derivationToTrivSqZeroExtEquivLift k P L).symm ⟨φ, hφ⟩
  let D : Derivation k L L := dP.extendOfIsLocalization (nonZeroDivisors P)
  have hD (p : P) : D (ι p) = (φ p).snd :=
    (Derivation.extendOfIsLocalization_algebraMap (T := L) (nonZeroDivisors P) dP p).trans
      (TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨φ, hφ⟩ p)
  refine ⟨D, fun a ↦ ?_, fun i ↦ ?_⟩
  · rw [hD, hφC]
    calc
      (ψ a).snd = dL a := TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd dL a
      _ = ι (C (d a)) := by
        change algebraMap K L (d a) = _
        rw [IsScalarTower.algebraMap_apply K P L, MvPolynomial.algebraMap_eq]
  · rw [hD, hφX]
    simp [x]

end

/-- The variables of a rational function field can be assigned arbitrary derivative values. -/
theorem exists_rational_derivation {k σ : Type*} [Field k]
    (v : σ → FractionRing (MvPolynomial σ k)) :
    ∃ D : Derivation k (FractionRing (MvPolynomial σ k)) (FractionRing (MvPolynomial σ k)),
      ∀ i, D (algebraMap (MvPolynomial σ k) _ (X i)) = v i := by
  obtain ⟨D, _, hD⟩ := exists_rational_extension (0 : Derivation k k k) v
  exact ⟨D, hD⟩

end Derivation
