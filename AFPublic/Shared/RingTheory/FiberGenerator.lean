/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.ValuationContraction
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Nakayama

/-! # Lifting a generator from a valuation fiber -/

public section

namespace ValuationRing

/-- A generator of a saturated ideal on the fiber at a maximal ideal generates the original
ideal after localizing at a single element outside the maximal ideal. -/
theorem exists_generator_of_fiber {R S : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing S] [Algebra R S] (I : Ideal S) (hfg : I.FG)
    (hs : ∀ a : R, a ≠ 0 → ∀ x : S, a • x ∈ I → x ∈ I)
    (m : Ideal S) [m.IsMaximal] (x : S) (hx : x ∈ I)
    (hf : ∀ y ∈ I, ∃ s ∉ m, s * y ∈
      Ideal.span {x} ⊔ Ideal.map (algebraMap R S) (m.comap (algebraMap R S))) :
    ∃ d ∉ m, ∀ y ∈ I, d * y ∈ Ideal.span {x} := by
  let P : Ideal S := Ideal.span {x}
  let q := m.comap (algebraMap R S)
  let Q := Ideal.map (algebraMap R S) q
  have hP : P ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx
  have hQ : Q ≤ m := Ideal.map_comap_le
  have hle : I ≤ P ⊔ m * I := by
    intro y hy
    obtain ⟨s, hs', hsy⟩ := hf y hy
    have hsy' : s * y ∈ (P ⊔ Q) ⊓ I := ⟨hsy, I.mul_mem_left s hy⟩
    rw [sup_inf_assoc_of_le Q hP] at hsy'
    change s * y ∈ P ⊔ Ideal.map (algebraMap R S) q ⊓ I at hsy'
    rw [inf_map_eq_mul_of_saturated q I hs] at hsy'
    have hsy'' : s * y ∈ P ⊔ m * I :=
      sup_le_sup (le_refl P) (Ideal.mul_mono_left hQ) hsy'
    obtain ⟨t, z, hz, htz⟩ := (‹m.IsMaximal›).exists_inv hs'
    have he : t * (s * y) + z * y = y := by rw [← mul_assoc, ← add_mul, htz, one_mul]
    rw [← he]
    exact (P ⊔ m * I).add_mem ((P ⊔ m * I).mul_mem_left t hsy'')
      (Ideal.mem_sup_right (Ideal.mul_mem_mul hz hy))
  rw [← Ideal.smul_eq_mul] at hle
  obtain ⟨d, hd, hdI⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl hle
  refine ⟨d, ?_, fun y hy ↦ hdI (Submodule.smul_mem_pointwise_smul y d I hy)⟩
  intro hm
  have hone : (1 : S) ∈ m := by simpa only [sub_sub_cancel] using m.sub_mem hm hd
  exact (‹m.IsMaximal›).ne_top ((Ideal.eq_top_iff_one m).mpr hone)

end ValuationRing
