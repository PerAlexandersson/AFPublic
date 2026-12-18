/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
public import AFPublic.Shared.RingTheory.MvPolynomial.CoprimeSections
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic

/-! # Coprime complete evaluation systems of mixed primes -/

public section

noncomputable section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k] [Infinite k]

/-- A common prime of every source specialization is already a pure source factor. -/
theorem rename_inl_dvd_of_forall_specializeRight
    (P : MvPolynomial (σ ⊕ τ) k) (p : MvPolynomial σ k) (hp : Prime p)
    (hall : ∀ y : τ → k, p ∣ specializeRight y P) : rename Sum.inl p ∣ P := by
  classical
  let R := MvPolynomial σ k
  let I : Ideal R := Ideal.span {p}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let S := R ⧸ I
  let ρ := Ideal.Quotient.mk I
  let E : MvPolynomial (σ ⊕ τ) k ≃ₐ[k] MvPolynomial τ R :=
    (renameEquiv k (Equiv.sumComm σ τ)).trans (sumAlgEquiv k τ σ)
  have he (y : τ → k) :
      (eval₂Hom ρ (fun j => ρ (C (y j)))).comp E.toRingHom =
        ρ.comp (specializeRight y) := by
    apply ringHom_ext
    · intro c
      simp [E, R, specializeRight, renameEquiv]
    · intro i
      cases i <;> simp [E, R, specializeRight, renameEquiv]
  have hz : map ρ (E P) = 0 := by
    apply MvPolynomial.funext_set (fun _ : τ => Set.range (ρ.comp C))
      (fun _ => Set.infinite_range_of_injective (RingHom.injective (ρ.comp C)))
    intro x hx
    choose y hy using fun j => hx j (Set.mem_univ j)
    have hx' : x = fun j => ρ (C (y j)) := by funext j; exact (hy j).symm
    rw [hx', eval_map, map_zero]
    change (eval₂Hom ρ (fun j => ρ (C (y j)))).comp E.toRingHom P = 0
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hall y))
  have hdiv : C p ∣ E P := by
    apply (C_dvd_iff_map_hom_eq_zero ρ p (fun r => by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]) (E P)).mpr
    exact hz
  have heC : E (rename Sum.inl p) = C p := by
    have he : E.toRingHom.comp (rename Sum.inl).toRingHom = C := by
      apply ringHom_ext
      · intro c
        simp [E, R, renameEquiv]
      · intro i
        simp [E, R, renameEquiv]
    exact DFunLike.congr_fun he p
  rw [← heC] at hdiv
  have hh := map_dvd E.symm hdiv
  simpa only [AlgEquiv.symm_apply_apply] using hh

/-- A joint prime that remains irreducible on the other generic side admits no
common source prime in its complete evaluation system. -/
theorem source_evaluation_gcdOne_of_mixed_prime
    (P : MvPolynomial (σ ⊕ τ) k) (hP : Irreducible P)
    (hflip : Irreducible (genericRight (rename Sum.swap P)))
    (p : MvPolynomial σ k) (hp : Irreducible p) :
    ∃ y : τ → k, ¬p ∣ specializeRight y P := by
  by_contra hn
  push Not at hn
  obtain ⟨q, hq⟩ := rename_inl_dvd_of_forall_specializeRight P p hp.prime hn
  have hpu : ¬IsUnit (rename Sum.inl p : MvPolynomial (σ ⊕ τ) k) := by
    intro hu
    exact hp.not_isUnit (by simpa only [specializeRight_rename_inl] using
      (hu.map (specializeRight (fun _ : τ => 0))))
  have hqu : IsUnit q := (hP.isUnit_or_isUnit hq).resolve_left hpu
  apply hflip.not_isUnit
  rw [hq, map_mul, map_mul]
  apply IsUnit.mul _ ((hqu.map (rename Sum.swap)).map genericRight)
  have he : rename Sum.swap (rename Sum.inl p : MvPolynomial (σ ⊕ τ) k) =
      rename Sum.inr p := by simp only [rename_rename, Function.comp_def, Sum.swap_inl]
  rw [he, genericRight_rename_inr]
  apply IsUnit.map C
  exact isUnit_iff_ne_zero.mpr (fun hz => hp.ne_zero
    ((IsFractionRing.injective _ _) (hz.trans (map_zero _).symm)))

end MvPolynomial
