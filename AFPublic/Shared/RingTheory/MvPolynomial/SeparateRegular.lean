/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Regular.Flat

/-!
# Regular sequences in distinct polynomial variables

After splitting off a variable, the earlier equations remain in the coefficient ring.
The new equation then has a monic associate even after imposing the earlier equations.
-/

open scoped Pointwise Polynomial

open RingTheory.Sequence

private theorem weaklyRegular_map_C_append {K R : Type} [Field K] [CommRing R]
    (φ : K →+* R) (rs : List R) (hrs : IsWeaklyRegular R rs)
    {p : Polynomial K} (hp : p ≠ 0) :
    IsWeaklyRegular R[X] (rs.map Polynomial.C ++ [p.map φ]) := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
  refine ⟨hrs.of_flat (S := R[X]), ?_⟩
  rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList]
  let I := Ideal.ofList rs
  let J := I.map (Polynomial.C : R →+* R[X])
  let e := I.polynomialQuotientEquivQuotientPolynomial.symm
  let ψ := (Ideal.Quotient.mk I).comp φ
  have he (q : R[X]) : e (Ideal.Quotient.mk J q) = q.map (Ideal.Quotient.mk I) :=
    Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk I q
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem J (p.map φ)).mpr fun q hq ↦ ?_
  have hzero : (p.map ψ) * (q.map (Ideal.Quotient.mk I)) = 0 := by
    have h := congrArg e (Ideal.Quotient.eq_zero_iff_mem.mpr hq)
    change e (Ideal.Quotient.mk J (p.map φ * q)) = e 0 at h
    simpa only [he, Polynomial.map_mul, Polynomial.map_map, map_zero, ψ] using h
  let c := Polynomial.C p.leadingCoeff⁻¹
  have hmonic : (p * c).Monic := Polynomial.monic_mul_leadingCoeff_inv hp
  have hzero' : q.map (Ideal.Quotient.mk I) = 0 := by
    apply (hmonic.map ψ).mul_right_eq_zero_iff.mp
    rw [Polynomial.map_mul, mul_right_comm (p.map ψ) (c.map ψ), hzero, zero_mul]
  refine Ideal.Quotient.eq_zero_iff_mem.mp (e.injective ?_)
  simpa only [he, map_zero] using hzero'

namespace MvPolynomial

private theorem weaklyRegular_separate_append {K σ : Type} [Field K] (i : σ)
    (rs : List (MvPolynomial {j : σ // j ≠ i} K))
    (hrs : IsWeaklyRegular (MvPolynomial {j : σ // j ≠ i} K) rs)
    {p : Polynomial K} (hp : p ≠ 0) :
    IsWeaklyRegular (MvPolynomial σ K)
      (rs.map (rename Subtype.val) ++ [Polynomial.aeval (X i) p]) := by
  classical
  let R := MvPolynomial {j : σ // j ≠ i} K
  let e : MvPolynomial σ K ≃ₐ[K] R[X] :=
    (renameEquiv K (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft K _)
  have hC : e.symm.toAlgHom.comp Polynomial.CAlgHom = rename Subtype.val := by
    ext j
    simp [e, R]
  have he (q : R) : e (rename Subtype.val q) = Polynomial.C q := by
    apply e.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (DFunLike.congr_fun hC q).symm
  have hp' : e (Polynomial.aeval (X i) p) = p.map C := by
    have hi : e.toAlgHom (X i) = Polynomial.X := by
      change optionEquivLeft K {j : σ // j ≠ i}
        (renameEquiv K (Equiv.optionSubtypeNe i).symm (X i)) = Polynomial.X
      rw [renameEquiv_apply, rename_X, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none]
    change e.toAlgHom (Polynomial.aeval (X i) p) = p.map (algebraMap K R)
    rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom, hi, Polynomial.aeval_X_left_eq_map]
  let ts := rs.map (rename Subtype.val) ++ [Polynomial.aeval (X i) p]
  have hmap : List.Forall₂ (fun (r : MvPolynomial σ K) (s : R[X]) ↦
      ∀ x, e.toAddEquiv (r • x) = s • e.toAddEquiv x) ts (ts.map e) := by
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x ↦ e.map_mul r x)
  apply (e.toAddEquiv.isWeaklyRegular_congr hmap).mpr
  simpa only [ts, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
    he, hp'] using weaklyRegular_map_C_append (C (σ := {j : σ // j ≠ i})) rs hrs hp

private theorem rename_aeval_variable {K σ τ : Type} [Field K] (u : σ → τ)
    (i : σ) (f : Polynomial K) :
    rename u (Polynomial.aeval (X (R := K) i) f) = Polynomial.aeval (X (R := K) (u i)) f := by
  rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom, rename_X]

private theorem weaklyRegular_separate_pair {K σ : Type} [Field K] {i j : σ} (hij : i ≠ j)
    {f g : Polynomial K} (hf : f ≠ 0) (hg : g ≠ 0) :
    IsWeaklyRegular (MvPolynomial σ K)
      [Polynomial.aeval (X (R := K) i) f, Polynomial.aeval (X (R := K) j) g] := by
  let R := MvPolynomial {s : σ // s ≠ j} K
  let i' : {s : σ // s ≠ j} := ⟨i, hij⟩
  have hi : IsWeaklyRegular R [Polynomial.aeval (X (R := K) i') f] := by
    simpa only [List.map_nil, List.nil_append] using
      weaklyRegular_separate_append i' [] (IsWeaklyRegular.nil _ _) hf
  simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    rename_aeval_variable, i'] using weaklyRegular_separate_append j [_] hi hg

/-- Nonzero univariate polynomials in three distinct variables form a weakly regular
sequence in the multivariate polynomial ring. -/
public theorem weaklyRegular_of_separate {K σ : Type} [Field K] {i j l : σ}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {f g h : Polynomial K}
    (hf : f ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) :
    IsWeaklyRegular (MvPolynomial σ K)
      [Polynomial.aeval (X (R := K) i) f, Polynomial.aeval (X (R := K) j) g,
        Polynomial.aeval (X (R := K) l) h] := by
  let i' : {s : σ // s ≠ l} := ⟨i, hil⟩
  let j' : {s : σ // s ≠ l} := ⟨j, hjl⟩
  have hij' : i' ≠ j' := fun he ↦ hij (congrArg Subtype.val he)
  have hreg := weaklyRegular_separate_pair hij' hf hg
  simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    rename_aeval_variable, i', j'] using weaklyRegular_separate_append l [_, _] hreg hh

end MvPolynomial
