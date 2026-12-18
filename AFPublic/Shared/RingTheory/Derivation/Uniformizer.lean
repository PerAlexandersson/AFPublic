/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.FieldTheory.Perfect
import TauCeti.RingTheory.Derivation.Quotient

/-! # Derivations at a discrete valuation ring -/

public section

namespace Derivation

open IsLocalRing

/-- A derivation with a uniformizer-power denominator preserves the valuation ring
if it is integral on the uniformizer and the base field, and the residue field is algebraic
over the base. -/
theorem mem_of_bounded_uniformizer {k K : Type} [Field k] [CharZero k]
    [Field K] [Algebra k K] (S : Subalgebra k K) [IsDiscreteValuationRing S]
    [Algebra.IsAlgebraic k (ResidueField S)] {π : S} (hp : Irreducible π)
    (D : Derivation ℤ K K) (hk : ∀ a : k, D (algebraMap k K a) ∈ S)
    (hd : D π.val ∈ S) (hb : ∃ n : ℕ, ∀ a : S, π.val ^ n * D a.val ∈ S) :
    ∀ a : S, D a.val ∈ S := by
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hp
  have hpmax : π ∈ maximalIdeal S := hmax.symm ▸ Ideal.mem_span_singleton_self π
  have hp0 : π.val ≠ 0 := fun h ↦ hp.ne_zero (Subtype.ext h)
  obtain ⟨n, hn⟩ := hb
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hn
  | succ n ih =>
    apply ih
    let E : Derivation ℤ K K := π.val ^ (n + 1) • D
    let d : Derivation ℤ S S :=
      { toFun := fun a ↦ ⟨E a.val, hn a⟩
        map_add' := fun a b ↦ Subtype.ext (E.map_add a.val b.val)
        map_smul' := fun c a ↦ Subtype.ext (E.map_smul c a.val)
        map_one_eq_zero' := Subtype.ext E.map_one_eq_zero
        leibniz' := fun a b ↦ Subtype.ext (E.leibniz a.val b.val) }
    have hdiv (a : S) (ha : D a.val ∈ S) : d a ∈ maximalIdeal S := by
      rw [hmax, Ideal.mem_span_singleton]
      refine ⟨⟨π.val ^ n * D a.val, S.mul_mem (S.pow_mem π.property n) ha⟩,
        Subtype.ext ?_⟩
      change π.val ^ (n + 1) * D a.val = π.val * (π.val ^ n * D a.val)
      rw [pow_succ', mul_assoc]
    have hπ := hdiv π hd
    have hpres (a : S) (ha : a ∈ maximalIdeal S) : d a ∈ maximalIdeal S := by
      rw [hmax, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      rw [d.leibniz, smul_eq_mul, smul_eq_mul]
      exact (maximalIdeal S).add_mem ((maximalIdeal S).mul_mem_right _ hpmax)
        ((maximalIdeal S).mul_mem_left _ hπ)
    let dr : Derivation ℤ S (ResidueField S) := (Algebra.linearMap S _).compDer d
    have hquot (a : S) (ha : a ∈ maximalIdeal S) : dr a = 0 :=
      (residue_eq_zero_iff _).mpr (hpres a ha)
    let : Module (S ⧸ maximalIdeal S) (ResidueField S) :=
      inferInstanceAs (Module (S ⧸ maximalIdeal S) (S ⧸ maximalIdeal S))
    let : IsScalarTower S (S ⧸ maximalIdeal S) (ResidueField S) :=
      inferInstanceAs (IsScalarTower S (S ⧸ maximalIdeal S) (S ⧸ maximalIdeal S))
    let δZ : Derivation ℤ (ResidueField S) (ResidueField S) :=
      dr.liftQuotient (maximalIdeal S) hquot
    have hbase (c : k) : δZ (algebraMap k (ResidueField S) c) = 0 := by
      rw [IsScalarTower.algebraMap_apply k S (ResidueField S)]
      exact (dr.liftQuotient_mk (maximalIdeal S) hquot _).trans
        ((residue_eq_zero_iff _).mpr (hdiv (algebraMap k S c) (hk c)))
    let δ : Derivation k (ResidueField S) (ResidueField S) :=
      { toFun := δZ
        map_add' := δZ.map_add
        map_smul' := fun c x ↦ by
          change δZ (c • x) = c • δZ x
          rw [Algebra.smul_def c x, δZ.leibniz, hbase, smul_zero, add_zero,
            smul_eq_mul, Algebra.smul_def c (δZ x)]
        map_one_eq_zero' := δZ.map_one_eq_zero
        leibniz' := δZ.leibniz }
    intro a
    let x := residue S a
    have hr := δ.map_aeval (minpoly k x) x
    rw [minpoly.aeval, map_zero, smul_eq_mul] at hr
    have hsep : (minpoly k x).Separable := Algebra.IsSeparable.isSeparable k x
    have hz : δ x = 0 :=
      (mul_eq_zero.mp hr.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval k x))
    rw [show δ x = dr a from dr.liftQuotient_mk (maximalIdeal S) hquot a] at hz
    have hm : d a ∈ maximalIdeal S := (residue_eq_zero_iff _).mp hz
    rw [hmax, Ideal.mem_span_singleton] at hm
    obtain ⟨b, hb⟩ := hm
    have he : π.val ^ (n + 1) * D a.val = π.val * b.val := congrArg Subtype.val hb
    rw [pow_succ', mul_assoc] at he
    rw [mul_left_cancel₀ hp0 he]
    exact b.property

/-- The uniformizer test applies in particular to derivations vanishing on the base field. -/
theorem mem_subalgebra_of_bounded_uniformizer {k K : Type} [Field k] [CharZero k]
    [Field K] [Algebra k K] (S : Subalgebra k K) [IsDiscreteValuationRing S]
    [Algebra.IsAlgebraic k (ResidueField S)] {π : S} (hp : Irreducible π)
    (D : Derivation ℤ K K) (hk : ∀ a : k, D (algebraMap k K a) = 0)
    (hd : D π.val ∈ S) (hb : ∃ n : ℕ, ∀ a : S, π.val ^ n * D a.val ∈ S) :
    ∀ a : S, D a.val ∈ S :=
  mem_of_bounded_uniformizer S hp D (fun a ↦ (hk a).symm ▸ S.zero_mem) hd hb

end Derivation
