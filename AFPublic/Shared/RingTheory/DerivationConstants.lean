/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Etale.Field
import Mathlib.Tactic
public import Mathlib.RingTheory.Derivation.Basic

/-! # Scalar constants of all derivations in characteristic zero -/

@[expose] public section

noncomputable section

open scoped IntermediateField.algebraAdjoinAdjoin

/-- A coordinate derivative detects every transcendental element in characteristic zero. -/
theorem isAlgebraic_of_forall_derivation_eq_zero {k L : Type*} [Field k] [Field L]
    [Algebra k L] [CharZero k] [CharZero L] {x : L}
    (hx : ∀ δ : Derivation k L L, δ x = 0) : IsAlgebraic k x := by
  classical
  by_contra ht
  have hs : AlgebraicIndepOn k id ({x} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨x, by simp⟩ : ({x} : Set L))).mpr ht
  obtain ⟨t, hxt, hb⟩ := exists_isTranscendenceBasis_superset hs
  let b : t → L := Subtype.val
  let i : t := ⟨x, hxt (by simp)⟩
  let A := Algebra.adjoin k (Set.range b)
  let F := IntermediateField.adjoin k (Set.range b)
  let e : MvPolynomial t k ≃ₐ[k] A := hb.1.aevalEquiv
  have hEval (a : A) : MvPolynomial.aeval b (e.symm a) = (a : L) := by
    have he := hb.1.algebraMap_aevalEquiv (e.symm a)
    simpa only [e, b, AlgEquiv.apply_symm_apply, Subalgebra.algebraMap_apply] using he.symm
  let δ : Derivation k A L := {
    toFun := fun a ↦ MvPolynomial.aeval b (MvPolynomial.pderiv i (e.symm a))
    map_add' := by intro a c; simp
    map_smul' := by intro r a; simp
    map_one_eq_zero' := by simp
    leibniz' a c := by
      change MvPolynomial.aeval b (MvPolynomial.pderiv i (e.symm (a * c))) =
        (a : L) * MvPolynomial.aeval b (MvPolynomial.pderiv i (e.symm c)) +
          (c : L) * MvPolynomial.aeval b (MvPolynomial.pderiv i (e.symm a))
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hEval]
  }
  let δF : Derivation k F L :=
    δ.extendOfIsLocalization (nonZeroDivisors A)
  let : Algebra.IsAlgebraic F L := hb.isAlgebraic_field
  let : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let δL : Derivation k L L := δF.extendOfFormallyEtale L
  let a : A := e (MvPolynomial.X i)
  have ha : (a : L) = x := by
    change algebraMap A L (hb.1.aevalEquiv (MvPolynomial.X i)) = x
    rw [hb.1.algebraMap_aevalEquiv]
    simp [i]
  have hmap : algebraMap F L (algebraMap A F a) = x := by
    change algebraMap A L a = x at ha
    exact (IsScalarTower.algebraMap_apply A F L a).symm.trans ha
  have hd : δ a = 1 := by
    change MvPolynomial.aeval b (MvPolynomial.pderiv i (e.symm (e (MvPolynomial.X i)))) = 1
    simp
  have hh := hx δL
  rw [← hmap, Derivation.extendOfFormallyEtale_algebraMap,
    Derivation.extendOfIsLocalization_algebraMap, hd] at hh
  exact one_ne_zero hh

/-- The algebraically closed base contains all algebraic constants. -/
theorem exists_ground_of_forall_derivation_eq_zero {k L : Type*} [Field k] [Field L]
    [Algebra k L] [CharZero k] [CharZero L] [IsAlgClosed k] {x : L}
    (hx : ∀ δ : Derivation k L L, δ x = 0) : ∃ a : k, algebraMap k L a = x := by
  have h := isAlgebraic_of_forall_derivation_eq_zero hx
  let F := IntermediateField.adjoin k ({x} : Set L)
  let : Algebra.IsAlgebraic k F := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have he : F = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic F
  have hm : x ∈ F := IntermediateField.subset_adjoin k _ (by simp)
  rwa [he, IntermediateField.mem_bot] at hm
