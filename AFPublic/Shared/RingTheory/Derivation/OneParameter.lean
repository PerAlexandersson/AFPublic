/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-! # Coefficient derivations for a rational parameter -/

public section

namespace Derivation

open Polynomial

/-- The extension of a coefficient derivation fixing a rational parameter preserves
polynomials and commutes with evaluation at zero. -/
theorem exists_one_parameter {L K : Type} [Field L] [Field K] [Algebra L K] {t : K}
    (ht : Transcendental L t) (hg : IntermediateField.adjoin L ({t} : Set K) = ⊤)
    (X : Derivation ℤ L L) :
    ∃ Y : Derivation ℤ K K, (∀ a, Y (algebraMap L K a) = algebraMap L K (X a)) ∧
      ∀ p : L[X], ∃ q : L[X], Y (aeval t p) = aeval t q ∧ q.eval 0 = X (p.eval 0) := by
  let e : L[X] →ₐ[ℤ] K := (aeval t).toRingHom.toIntAlgHom
  let : Algebra L[X] K := e.toRingHom.toAlgebra
  let : IsScalarTower ℤ L[X] K := IsScalarTower.of_algHom e
  let : FaithfulSMul L[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (transcendental_iff_injective.mp ht)
  let : IsFractionRing L[X] K := IsFractionRing.of_field _ _ fun z ↦
    (IntermediateField.mem_adjoin_simple_iff L z).mp (by rw [hg]; exact IntermediateField.mem_top)
  let d : Derivation ℤ L K := (Algebra.linearMap L K).compDer X
  let ψ : L →ₐ[ℤ] TrivSqZeroExt K K :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℤ L K d).val
  let φ : L[X] →ₐ[ℤ] TrivSqZeroExt K K :=
    eval₂AlgHom ψ (TrivSqZeroExt.inl t) (fun _ ↦ Commute.all _ _)
  have hφC (a : L) : φ (C a) = ψ a := eval₂_C _ _
  have hφX : φ Polynomial.X = TrivSqZeroExt.inl t := eval₂_X _ _
  have hφ : (TrivSqZeroExt.fstHom ℤ K K).comp φ = IsScalarTower.toAlgHom ℤ L[X] K := by
    refine AlgHom.toRingHom_injective (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
    · change (φ (C a)).fst = aeval t (C a)
      rw [hφC, aeval_C]
      exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst d a
    · change (φ Polynomial.X).fst = aeval t (Polynomial.X : L[X])
      simp only [hφX, aeval_X, TrivSqZeroExt.fst_inl]
  let dP : Derivation ℤ L[X] K :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℤ L[X] K).symm ⟨φ, hφ⟩
  let Y : Derivation ℤ K K := dP.extendOfIsLocalization (nonZeroDivisors L[X])
  have hY (p : L[X]) : Y (aeval t p) = (φ p).snd :=
    (Derivation.extendOfIsLocalization_algebraMap (T := K) (nonZeroDivisors L[X]) dP p).trans
      (TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply ⟨φ, hφ⟩ p)
  have hYC (a : L) : Y (aeval t (C a)) = algebraMap L K (X a) := by
    rw [hY, hφC]
    exact TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd d a
  have hYX : Y t = 0 := by
    rw [← aeval_X (R := L) t, hY, hφX, TrivSqZeroExt.snd_inl]
  refine ⟨Y, fun a ↦ ?_, fun p ↦ ?_⟩
  · simpa only [aeval_C] using hYC a
  · induction p using Polynomial.induction_on with
    | C a =>
      exact ⟨C (X a), (hYC a).trans (aeval_C t (X a)).symm, by simp only [eval_C]⟩
    | add p r hp hr =>
      obtain ⟨q, hq, hq0⟩ := hp
      obtain ⟨s, hs, hs0⟩ := hr
      exact ⟨q + s, by simp only [_root_.map_add, hq, hs],
        by simp only [eval_add, hq0, hs0, _root_.map_add]⟩
    | monomial n a ih =>
      obtain ⟨q, hq, _⟩ := ih
      refine ⟨q * Polynomial.X, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Y.leibniz, hYX, smul_zero,
          zero_add, hq, map_mul, aeval_X, smul_eq_mul, mul_comm]
      · rw [pow_succ, ← mul_assoc]
        simp only [eval_mul, eval_X, mul_zero, map_zero]

end Derivation
