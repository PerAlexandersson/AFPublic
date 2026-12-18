/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Flat.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.FlatCoprimeSections

/-!
# Coefficient primitivity under flat base change

The absence of factors in one variable block is reflected in the coefficient
span. Flat base change preserves this property for constant divisors.
-/

public section

namespace MvPolynomial

/-- A factor from the coefficient ring of a primitive two-block polynomial is
a unit after flat base change to a domain. -/
theorem isUnit_of_C_dvd_map_of_flat {k σ τ S : Type} [Field k] [Infinite k] [CommRing S]
    [IsDomain S] [Algebra (MvPolynomial σ k) S] [Module.Flat (MvPolynomial σ k) S]
    {P : MvPolynomial (σ ⊕ τ) k} (hn : P ≠ 0)
    (hprim : ∀ r : MvPolynomial σ k, rename Sum.inl r ∣ P → IsUnit r)
    (d : S) (hd : C d ∣ map (algebraMap (MvPolynomial σ k) S)
      (sumAlgEquiv k τ σ (rename Sum.swap P))) : IsUnit d := by
  classical
  let e := (renameEquiv k (Equiv.sumComm σ τ)).trans (sumAlgEquiv k τ σ)
  let q := sumAlgEquiv k τ σ (rename Sum.swap P)
  have hq : e P = q := rfl
  have hq₀ : q ≠ 0 := by
    rw [← hq]
    intro hz
    exact hn (e.injective (hz.trans (map_zero e).symm))
  have he (r : MvPolynomial σ k) : e (rename Sum.inl r) = C r := by
    change sumAlgEquiv k τ σ (rename Sum.swap (rename Sum.inl r)) = C r
    rw [rename_rename, show (Sum.swap ∘ Sum.inl : σ → τ ⊕ σ) = Sum.inr from rfl]
    exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr k τ σ) r
  let V := Submodule.span k (Set.range q.coeff)
  have hcoeff (m : τ →₀ ℕ) : q.coeff m ∈ V :=
    Submodule.subset_span (Set.mem_range_self m)
  refine common_divisor_isUnit_of_flat V ?_ ?_ d ?_
  · intro hV
    apply hq₀
    refine MvPolynomial.eq_zero_iff.mpr fun m ↦ ?_
    have hm := hcoeff m
    rwa [hV, Submodule.mem_bot] at hm
  · intro r hr
    by_contra h
    have hdiv : C r ∣ q := by
      refine (C_dvd_iff_dvd_coeff r q).mpr fun m ↦ ?_
      by_contra hm
      exact h ⟨q.coeff m, hcoeff m, hm⟩
    have hpre : e (rename Sum.inl r) ∣ e P := by
      rw [he, hq]
      exact hdiv
    apply hr.not_isUnit
    apply hprim r
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hpre
  · intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m, rfl⟩
      have hm := (C_dvd_iff_dvd_coeff d (map (algebraMap (MvPolynomial σ k) S) q)).mp hd m
      simpa only [coeff_map] using hm
    · rw [map_zero]
      exact dvd_zero d
    · intro f g _ _ hf hg
      rw [map_add]
      exact hf.add hg
    · intro c f _ hf
      rw [smul_eq_C_mul, map_mul]
      exact dvd_mul_of_dvd_right hf _

end MvPolynomial
