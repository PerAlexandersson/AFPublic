/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant

/-! # Cancelling source denominators of primitive joint polynomials -/

public section

noncomputable section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- A prime which survives target localization contracts its divisibility exactly. -/
theorem dvd_of_genericRight_dvd_prime {P Q : MvPolynomial (σ ⊕ τ) k}
    (hP : Prime P) (hu : ¬ IsUnit (genericRight P))
    (hdiv : genericRight P ∣ genericRight Q) : P ∣ Q := by
  let R := MvPolynomial τ k
  let F := FractionRing R
  let := algebraMvPolynomial (σ := σ) (R := R) (S := F)
  let f := IsLocalization.toLocalizationMap ((nonZeroDivisors R).map (C (σ := σ)))
    (MvPolynomial σ F)
  have he (q : MvPolynomial σ R) : f q = map (algebraMap R F) q := by
    simp only [f, IsLocalization.toLocalizationMap_apply, algebraMap_def]
  have hd : f (sumAlgEquiv k σ τ P) ∣ f (sumAlgEquiv k σ τ Q) := hdiv
  obtain ⟨s, hs, hd⟩ := f.map_dvd_map.mp hd
  have hp : Prime (sumAlgEquiv k σ τ P) :=
    ((MulEquiv.prime_iff (sumAlgEquiv k σ τ).toMulEquiv).mpr hP)
  rcases hp.dvd_or_dvd hd with hps | hpq
  · exact (hu (isUnit_of_dvd_unit (map_dvd f hps) (f.map_units ⟨s, hs⟩))).elim
  · have hh := map_dvd (sumAlgEquiv k σ τ).symm.toRingHom hpq
    change (sumAlgEquiv k σ τ).symm (sumAlgEquiv k σ τ P) ∣
      (sumAlgEquiv k σ τ).symm (sumAlgEquiv k σ τ Q) at hh
    simpa only [AlgEquiv.symm_apply_apply] using hh

set_option backward.isDefEq.respectTransparency false in
/-- Primitivity in the target variables removes every possible pure source denominator.
The result is over the target function field, before any algebraic closure. -/
theorem isRelPrime_genericRight_map_of_primitive {P : MvPolynomial (σ ⊕ τ) k}
    (hprim : ∀ r : MvPolynomial σ k, rename Sum.inl r ∣ P → IsUnit r)
    {d : MvPolynomial σ k} (hd : d ≠ 0) :
    IsRelPrime (genericRight P)
      (map (algebraMap k (FractionRing (MvPolynomial τ k))) d) := by
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hd rfl).elim
  | unit d hunit =>
    exact (hunit.map (map (algebraMap k (FractionRing (MvPolynomial τ k))))).isRelPrime_right
  | mul d q hd0 hq ih =>
    rw [map_mul]
    apply IsRelPrime.mul_right ?_ (ih hd0)
    have hq' : Irreducible
        (map (algebraMap k (FractionRing (MvPolynomial τ k))) q) := by
      simpa only [IsScalarTower.algebraMap_eq k (MvPolynomial τ k)
        (FractionRing (MvPolynomial τ k)), MvPolynomial.algebraMap_eq] using
        irreducible_map_localization (nonZeroDivisors (MvPolynomial τ k))
          (IsFractionRing.injective _ _) hq
    refine (hq'.isRelPrime_iff_not_dvd.mpr fun hdiv ↦ ?_).symm
    have hj : Prime (rename Sum.inl q : MvPolynomial (σ ⊕ τ) k) :=
      (irreducible_rename_of_injective Sum.inl Sum.inl_injective hq).prime
    have hu : ¬ IsUnit (genericRight
        (rename Sum.inl q : MvPolynomial (σ ⊕ τ) k)) := by
      rw [genericRight_rename_inl]
      exact hq'.not_isUnit
    exact hq.not_isUnit (hprim q (dvd_of_genericRight_dvd_prime hj hu
      (by simpa only [genericRight_rename_inl] using hdiv)))

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible generic polynomial comes from a surviving irreducible joint factor. -/
theorem exists_irreducible_joint_factor_of_irreducible_genericRight
    {P : MvPolynomial (σ ⊕ τ) k} (hP : Irreducible (genericRight P)) :
    ∃ F : MvPolynomial (σ ⊕ τ) k, Irreducible F ∧ F ∣ P ∧
      Associated (genericRight F) (genericRight P) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP.ne_zero (map_zero _)).elim
  | unit P hu => exact (hP.not_isUnit (hu.map genericRight)).elim
  | mul P q hP0 hq ih =>
    by_cases hqu : IsUnit (genericRight q)
    · have ha : Associated (genericRight P) (genericRight (q * P)) := by
        rw [map_mul]
        exact associated_unit_mul_right _ _ hqu
      obtain ⟨F, hF, hFP, hFa⟩ := ih ((ha.irreducible_iff).mpr hP)
      exact ⟨F, hF, hFP.trans (dvd_mul_left P q), hFa.trans ha⟩
    · have hd : genericRight q ∣ genericRight (q * P) :=
        map_dvd genericRight (dvd_mul_right q P)
      exact ⟨q, hq, dvd_mul_right q P,
        ((hP.dvd_iff.mp hd).resolve_left hqu).symm⟩

/-- Target localization commutes with an arbitrary renaming of source variables. -/
theorem genericRight_rename_source {υ : Type*} (f : σ → υ)
    (P : MvPolynomial (σ ⊕ τ) k) :
    genericRight (rename (Sum.map f id) P) = rename f (genericRight P) := by
  have he : (genericRight (k := k) (σ := υ) (τ := τ)).comp
      (rename (R := k) (Sum.map f (id : τ → τ))).toRingHom =
      (rename (R := FractionRing (MvPolynomial τ k)) f).toRingHom.comp
        (genericRight (k := k) (σ := σ) (τ := τ)) :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp [genericRight])
      fun a ↦ by cases a <;> simp [genericRight]
  exact RingHom.congr_fun he P

/-- Relative primality survives passage to the rational function field
in the right variables. Each prime either survives or becomes a unit. -/
theorem isRelPrime_genericRight {P Q : MvPolynomial (σ ⊕ τ) k}
    (h : IsRelPrime P Q) : IsRelPrime (genericRight P) (genericRight Q) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ((h (dvd_zero Q) dvd_rfl).map genericRight).isRelPrime_right
  | unit P hu => exact (hu.map genericRight).isRelPrime_left
  | mul P q _ hq ih =>
    rw [map_mul]
    apply IsRelPrime.mul_left _ (ih h.of_mul_left_right)
    by_cases hu : IsUnit (genericRight q)
    · exact hu.isRelPrime_left
    exact (irreducible_genericRight hq hu).isRelPrime_iff_not_dvd.mpr fun hd ↦
      hq.not_isUnit (h (dvd_mul_right q P) (dvd_of_genericRight_dvd_prime hq.prime hu hd))

/-- Make the outer variables generic while retaining polynomial dependence
on the inner variables. -/
@[expose] def genericOuter : MvPolynomial σ (MvPolynomial τ k) →+*
    MvPolynomial τ (FractionRing (MvPolynomial σ k)) :=
  genericRight.comp ((sumAlgEquiv k σ τ).symm.trans
    (renameEquiv k (Equiv.sumComm σ τ))).toRingHom

theorem genericOuter_injective : Function.Injective (genericOuter (k := k) (σ := σ) (τ := τ)) :=
  genericRight_injective.comp
    ((sumAlgEquiv k σ τ).symm.trans (renameEquiv k (Equiv.sumComm σ τ))).injective

/-- In particular, relative primality over a joint polynomial ring suffices
for relative primality over the field of the outer variables. -/
theorem isRelPrime_genericOuter {P Q : MvPolynomial σ (MvPolynomial τ k)}
    (h : IsRelPrime P Q) : IsRelPrime (genericOuter P) (genericOuter Q) := by
  let e := (sumAlgEquiv k σ τ).symm.trans (renameEquiv k (Equiv.sumComm σ τ))
  change IsRelPrime (genericRight (e P)) (genericRight (e Q))
  apply isRelPrime_genericRight
  intro f hf hg
  have hp : e.symm f ∣ P := by simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hf
  have hq : e.symm f ∣ Q := by simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hg
  simpa only [AlgEquiv.apply_symm_apply] using (h hp hq).map e

end MvPolynomial
