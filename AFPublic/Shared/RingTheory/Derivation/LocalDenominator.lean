/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Nonunits

/-! # A common denominator for derivations on a localized algebra -/

public section

namespace Derivation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem exists_pow_mul_mem (S : Subalgebra k K) [IsDiscreteValuationRing S]
    [IsFractionRing S K] {π : S} (hp : Irreducible π) (z : K) :
    ∃ n : ℕ, π.val ^ n * z ∈ S := by
  obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective S z
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (mem_nonZeroDivisors_iff_ne_zero.mp hb) hp
  have hp₀ : π.val ≠ 0 := fun h ↦ hp.ne_zero (Subtype.ext h)
  have he : b.val = (u : S).val * π.val ^ n := by
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow] using congrArg Subtype.val hu
  change a.val / b.val = z at hz
  refine ⟨n, ?_⟩
  rw [← hz, he, mul_comm (u : S).val, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ hp₀), div_eq_mul_inv]
  exact S.mul_mem a.property (Submonoid.inv_mem_of_isUnit u.isUnit)

/-- A derivation of the fraction field of a DVR that is a localization of a finitely
generated algebra has a uniformizer-power denominator on the whole ring. -/
theorem exists_local_denominator_of_mem (S : Subalgebra k K) [IsDiscreteValuationRing S]
    [IsFractionRing S K] {π : S} (hp : Irreducible π) (D : Derivation ℤ K K)
    (hk : ∀ a : k, D (algebraMap k K a) ∈ S)
    (A : Subalgebra k K) (hA : A.FG) (ha : A ≤ S)
    (hl : ∀ x : S, ∃ a b : A,
      IsUnit (⟨b.val, ha b.property⟩ : S) ∧ x.val * b.val = a.val) :
    ∃ n : ℕ, ∀ a : S, π.val ^ n * D a.val ∈ S := by
  obtain ⟨t, ht⟩ := hA
  let m (x : K) := Classical.choose (exists_pow_mul_mem S hp (D x))
  have hm (x : K) : π.val ^ m x * D x ∈ S :=
    Classical.choose_spec (exists_pow_mul_mem S hp (D x))
  let n := t.sup m
  let E : Derivation ℤ K K := π.val ^ n • D
  have hE (x : K) : E x = π.val ^ n * D x := rfl
  have hgen (x : K) (hx : x ∈ t) : E x ∈ S := by
    have hle : m x ≤ n := Finset.le_sup hx
    rw [hE, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact S.mul_mem (S.pow_mem π.property _) (hm x)
  have hEA (x : K) (hx : x ∈ A) : E x ∈ S := by
    rw [← ht] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap a =>
      rw [hE]
      exact S.mul_mem (S.pow_mem π.property _) (hk a)
    | add x y _ _ hx hy =>
      rw [map_add]
      exact S.add_mem hx hy
    | mul x y hx hy hx' hy' =>
      simp only [E.leibniz, smul_eq_mul]
      exact S.add_mem (S.mul_mem (ha (ht ▸ hx)) hy') (S.mul_mem (ha (ht ▸ hy)) hx')
  refine ⟨n, fun x ↦ ?_⟩
  change E x.val ∈ S
  obtain ⟨a, b, hb, hab⟩ := hl x
  have he := congrArg E hab
  simp only [E.leibniz, smul_eq_mul] at he
  have hb₀ : b.val ≠ 0 := (hb.map (algebraMap S K)).ne_zero
  have he' : E x.val = (E a.val - x.val * E b.val) * b.val⁻¹ := by
    rw [← he, add_sub_cancel_left, mul_comm b.val, mul_assoc, mul_inv_cancel₀ hb₀, mul_one]
  rw [he']
  exact S.mul_mem (S.sub_mem (hEA a.val a.property) (S.mul_mem x.property (hEA b.val b.property)))
    (Submonoid.inv_mem_of_isUnit hb)

/-- A derivation vanishing on the base field has a uniformizer-power denominator. -/
theorem exists_local_denominator (S : Subalgebra k K) [IsDiscreteValuationRing S]
    [IsFractionRing S K] {π : S} (hp : Irreducible π) (D : Derivation ℤ K K)
    (hk : ∀ a : k, D (algebraMap k K a) = 0)
    (A : Subalgebra k K) (hA : A.FG) (ha : A ≤ S)
    (hl : ∀ x : S, ∃ a b : A,
      IsUnit (⟨b.val, ha b.property⟩ : S) ∧ x.val * b.val = a.val) :
    ∃ n : ℕ, ∀ a : S, π.val ^ n * D a.val ∈ S :=
  exists_local_denominator_of_mem S hp D (fun a ↦ (hk a).symm ▸ S.zero_mem) A hA ha hl

end Derivation
