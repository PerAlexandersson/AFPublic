/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Regular.Flat
import Mathlib.Tactic

/-! # Relative primeness under a flat map of domains -/

public section

open scoped Pointwise

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem mem_smul_top_dvd (f x : R) :
    x ∈ f • (⊤ : Submodule R R) ↔ f ∣ x := by
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    smul_eq_mul]
  exact exists_congr fun _ => eq_comm

/-- Relative primeness gives regularity modulo the first principal ideal. -/
theorem IsRelPrime.weaklyRegular_pair [UniqueFactorizationMonoid R] {f g : R}
    (h : IsRelPrime f g) (hf : f ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular R [f, g] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  constructor
  · apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (mul_eq_zero.mp hx).resolve_left hf
  · apply (isSMulRegular_quotient_iff_mem_of_smul_mem (f • (⊤ : Submodule R R)) g).mpr
    intro x hx
    rw [mem_smul_top_dvd] at hx ⊢
    exact h.dvd_of_dvd_mul_left hx

/-- In a domain, a weakly regular pair has no nonunit common divisor. -/
theorem isRelPrime_of_weaklyRegular_pair {f g : R}
    (h : RingTheory.Sequence.IsWeaklyRegular R [f, g]) : IsRelPrime f g := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at h
  have hf : f ≠ 0 := by
    intro hz
    have he := (isSMulRegular_iff_right_eq_zero_of_smul.mp h.1) 1 (by simp [hz])
    exact one_ne_zero he
  intro d hd hg
  obtain ⟨a, ha⟩ := hd
  have ha0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ hf)
  have hdiv : f ∣ g * a := by
    obtain ⟨b, hb⟩ := hg
    refine ⟨b, ?_⟩
    rw [ha, hb]
    ring
  have hmem : a ∈ f • (⊤ : Submodule R R) :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem _ g).mp h.2 a
      ((mem_smul_top_dvd f (g * a)).mpr hdiv)
  obtain ⟨b, hb⟩ := (mem_smul_top_dvd f a).mp hmem
  have he : d * b = 1 := by
    apply mul_left_cancel₀ ha0
    calc
      a * (d * b) = f * b := by rw [ha]; ring
      _ = a := hb.symm
      _ = a * 1 := (mul_one a).symm
  exact isUnit_of_dvd_one ⟨b, he.symm⟩

end Domain

/-- Flatness preserves the two-term regular sequence and hence coprimeness in
another domain. Faithful flatness and generation of the unit ideal are unnecessary. -/
theorem IsRelPrime.map_of_flat {R S : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing S] [IsDomain S] [Algebra R S] [Module.Flat R S]
    {f g : R} (h : IsRelPrime f g) (hf : f ≠ 0) :
    IsRelPrime (algebraMap R S f) (algebraMap R S g) := by
  apply isRelPrime_of_weaklyRegular_pair
  simpa only [List.map_cons, List.map_nil] using (h.weaklyRegular_pair hf).of_flat (S := S)
