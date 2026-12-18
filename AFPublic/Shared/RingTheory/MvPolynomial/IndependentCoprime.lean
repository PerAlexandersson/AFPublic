/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic

/-! # Common factors in separate variable blocks -/

public section

namespace MvPolynomial

variable {R σ τ : Type*} [CommRing R] [IsDomain R]

/-- A nonzero multiple contains every variable of its divisor. -/
theorem vars_subset_of_dvd_nonzero {p q : MvPolynomial σ R} (hq : q ≠ 0) (h : p ∣ q) :
    p.vars ⊆ q.vars := by
  classical
  obtain ⟨r, rfl⟩ := h
  have hp := left_ne_zero_of_mul hq
  have hr := right_ne_zero_of_mul hq
  simp only [vars_def, degrees_mul_eq hp hr, Multiset.toFinset_add]
  exact Finset.subset_union_left

/-- A common divisor of two nonzero polynomials in disjoint variable blocks has
no variables at all. The coefficient ring may itself be a target polynomial ring. -/
theorem common_divisor_independent_is_constant
    {f : MvPolynomial σ R} {g : MvPolynomial τ R}
    (hf : f ≠ 0) (hg : g ≠ 0) (p : MvPolynomial (σ ⊕ τ) R)
    (hpf : p ∣ rename Sum.inl f) (hpg : p ∣ rename Sum.inr g) :
    p = C (p.coeff 0) := by
  classical
  apply vars_eq_empty_iff_eq_C.mp
  refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  have hl := vars_subset_of_dvd_nonzero
    ((rename_injective _ Sum.inl_injective).ne hf) hpf ha
  have hr := vars_subset_of_dvd_nonzero
    ((rename_injective _ Sum.inr_injective).ne hg) hpg ha
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename Sum.inl f hl)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (vars_rename Sum.inr g hr)
  exact Sum.inl_ne_inr (hi.trans hj.symm)

/-- No common nonunit coefficient factor implies relative primality after separating
source variables. This is not a claim that the two polynomials generate the unit ideal. -/
theorem isRelPrime_independent_of_primitive
    (f : MvPolynomial σ R) (g : MvPolynomial τ R) (hf : f ≠ 0) (hg : g ≠ 0)
    (hprim : ∀ c : R, C c ∣ f → IsUnit c) :
    IsRelPrime (rename Sum.inl f) (rename Sum.inr g) := by
  intro p hpf hpg
  have he := common_divisor_independent_is_constant hf hg p hpf hpg
  rw [he] at hpf ⊢
  have hd := map_dvd (eval₂Hom (C : R →+* MvPolynomial σ R)
    (Sum.elim X (fun _ ↦ 0))) hpf
  have hd' : C (p.coeff 0) ∣ f := by
    simpa only [eval₂Hom_C, eval₂Hom_rename, Sum.elim_comp_inl,
      coe_eval₂Hom, eval₂_eta] using hd
  exact (hprim _ hd').map C

end MvPolynomial
