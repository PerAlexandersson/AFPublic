/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AsSubring

/-! # Localizing a finitely generated Dedekind domain at a nonunit -/

public section

namespace Derivation

open IsLocalRing

/-- A nonzero nonunit lies in the maximal ideal of a discrete valuation overring
whose elements have representatives with denominators invertible in that overring. -/
theorem exists_local_pole {k K : Type} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [IsDedekindDomain A] [IsFractionRing A K]
    (hA : A.FG) {t : A} (ht : t ≠ 0) (hn : ¬ IsUnit t) :
    ∃ (S : Subalgebra k K) (_ : IsDiscreteValuationRing S) (_ : IsFractionRing S K)
      (_ : Algebra.IsAlgebraic k (ResidueField S)) (ha : A ≤ S),
      ¬ IsUnit (⟨t.val, ha t.property⟩ : S) ∧
      ∀ x : S, ∃ a b : A, IsUnit (⟨b.val, ha b.property⟩ : S) ∧ x.val * b.val = a.val := by
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span {t})
    (fun h ↦ hn (Ideal.span_singleton_eq_top.mp h))
  let : P.IsMaximal := hP
  let : P.IsPrime := hP.isPrime
  have htP : t ∈ P := hle (Ideal.mem_span_singleton_self t)
  have hP₀ : P ≠ ⊥ := fun h ↦ ht (Ideal.mem_bot.mp (h ▸ htP))
  let U := Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors
  let S := U.restrictScalars k
  let : Algebra A S := U.algebra
  let : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsLocalization.AtPrime S P := inferInstanceAs (IsLocalization P.primeCompl U)
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP₀ S
  let : IsFractionRing S K := inferInstanceAs (IsFractionRing U K)
  have hAS : A ≤ S := fun x hx ↦ U.algebraMap_mem ⟨x, hx⟩
  have hsurj : Function.Surjective (algebraMap A (ResidueField S)) := by
    intro z
    let e := IsLocalization.AtPrime.equivQuotMaximalIdeal P S
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm z)
    refine ⟨a, ?_⟩
    have he : e (Ideal.Quotient.mk P a) = z := (congrArg e ha).trans (e.apply_symm_apply z)
    rw [IsScalarTower.algebraMap_apply A S (ResidueField S), ResidueField.algebraMap_eq]
    change Ideal.Quotient.mk (maximalIdeal S) (algebraMap A S a) = z
    simpa only [e, IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk] using he
  let : Algebra.FiniteType k A := (A.fg_iff_finiteType).mp hA
  let : Algebra.FiniteType k (ResidueField S) :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k A (ResidueField S)) hsurj
  let : Module.Finite k (ResidueField S) := finite_of_finite_type_of_isJacobsonRing k _
  refine ⟨S, inferInstance, inferInstance, inferInstance, hAS, ?_, fun x ↦ ?_⟩
  · change ¬ IsUnit (algebraMap A S t)
    intro hu
    exact (Ideal.mem_primeCompl_iff.mp ((IsLocalization.AtPrime.isUnit_to_map_iff S P t).mp hu))
      htP
  · obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj P.primeCompl x
    exact ⟨a, b.val, IsLocalization.map_units S b, congrArg Subtype.val hb⟩

end Derivation
