/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
import AFPublic.Shared.RingTheory.MvPolynomial.SingleEquation
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Implicit differentiation over a polynomial subalgebra

The derivative of the defining equation gives a common nonzero denominator for
the gradient of an additional polynomial in a full independent family.
-/

public section

namespace MvPolynomial

open scoped BigOperators

variable {k σ ι : Type} [Field k] [CharZero k]

/-- A nonzero relation must involve the extra coordinate. -/
private theorem pderiv_none_ne_zero_of_relation (P : ι → MvPolynomial σ k)
    (hP : AlgebraicIndependent k P) (f : MvPolynomial σ k) {q : MvPolynomial (Option ι) k}
    (hq : q ≠ 0) (hz : aeval (fun i : Option ι ↦ i.elim f P) q = 0) :
    pderiv none q ≠ 0 := by
  classical
  intro hn
  have hnot : none ∉ q.vars := by
    intro h
    obtain ⟨b, hb, hbn⟩ := (mem_vars_iff_mem_support none).mp h
    let a := b - Finsupp.single none 1
    have hab : a + Finsupp.single none 1 = b := tsub_add_cancel_of_le <|
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hbn))
    have hc := congrArg (fun r : MvPolynomial (Option ι) k ↦ r.coeff a) hn
    rw [coeff_pderiv, hab] at hc
    have ha : (↑(a none) : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a none)
    exact (mem_support_iff.mp hb) ((mul_eq_zero.mp hc).resolve_right ha)
  have hsub : (q.vars : Set (Option ι)) ⊆ Set.range Option.some := by
    rintro (_ | i) hi
    · exact (hnot hi).elim
    · exact ⟨i, rfl⟩
  obtain ⟨r, hr⟩ := exists_rename_eq_of_vars_subset_range q Option.some
    (Option.some_injective ι) hsub
  have hrel : aeval P r = 0 := by rwa [← hr, aeval_rename] at hz
  exact hq (by rw [← hr, hP.eq_zero_of_aeval_eq_zero r hrel, map_zero])

omit [CharZero k] in
/-- One additional polynomial over a full independent family has
a single irreducible defining equation. -/
theorem exists_implicit_equation [Finite ι] (P : ι → MvPolynomial σ k)
    (e : ι ≃ σ) (hP : AlgebraicIndependent k P) (f : MvPolynomial σ k) :
    ∃ q : MvPolynomial (Option ι) k, Irreducible q ∧
      ∀ r, aeval (fun i : Option ι ↦ i.elim f P) r = 0 ↔ q ∣ r := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofEquiv ι e
  let R := MvPolynomial σ k
  let L := FractionRing R
  let φ : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  have hφ : Function.Injective φ := IsFractionRing.injective R L
  let y (i : Option ι) := i.elim f P
  let z := φ ∘ y
  have hy : ¬ AlgebraicIndependent k y := by
    intro h
    have hc : Cardinal.mk (Option ι) ≤ Algebra.trdeg k R := h.cardinalMk_le_trdeg
    rw [trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Fintype.card_option, Fintype.card_congr e] at hc
    have hcard : Fintype.card σ + 1 ≤ Fintype.card σ := by exact_mod_cast hc
    lia
  have hz : ¬ AlgebraicIndependent k z := fun h ↦
    hy ((φ.algebraicIndependent_iff hφ).mp h)
  let s : ι ≃ {j : Option ι // j ≠ none} := Equiv.ofBijective
    (fun i ↦ ⟨some i, Option.some_ne_none i⟩)
    ⟨fun _ _ h ↦ Option.some_injective ι (congrArg Subtype.val h), by
      rintro ⟨_ | i, hj⟩
      · exact (hj rfl).elim
      · exact ⟨i, rfl⟩⟩
  have hs : (fun j : {j : Option ι // j ≠ none} ↦ z j) = (φ ∘ P) ∘ s.symm := by
    funext j
    have hj : some (s.symm j) = j.val := congrArg Subtype.val (s.apply_symm_apply j)
    change z j.val = z (some (s.symm j))
    rw [hj]
  have hi : AlgebraicIndependent k (fun j : {j : Option ι // j ≠ none} ↦ z j) := by
    rw [hs]
    exact (hP.map' (f := φ) hφ).comp s.symm s.symm.injective
  obtain ⟨q, hq, hker⟩ := exists_single_equation z hz ⟨none, hi⟩
  have hrel (r : MvPolynomial (Option ι) k) : aeval y r = 0 ↔ q ∣ r := by
    have he : aeval z r = φ (aeval y r) := (comp_aeval_apply (f := y) φ r).symm
    rw [← hker r, he, map_eq_zero_iff φ hφ]
  exact ⟨q, hq, hrel⟩

/-- A full independent family spans the gradient of every polynomial after
multiplication by a nonzero denominator from the generated subalgebra. -/
theorem exists_implicit_gradient [Fintype ι] (P : ι → MvPolynomial σ k)
    (e : ι ≃ σ) (hP : AlgebraicIndependent k P) (f : MvPolynomial σ k) :
    ∃ (d : MvPolynomial σ k) (g : ι → MvPolynomial σ k), d ≠ 0 ∧
      d ∈ Algebra.adjoin k (Set.range (fun i : Option ι ↦ i.elim f P)) ∧
      (∀ i, g i ∈ Algebra.adjoin k (Set.range (fun j : Option ι ↦ j.elim f P))) ∧
      ∀ j, d * pderiv j f = ∑ i, g i * pderiv j (P i) := by
  classical
  let y (i : Option ι) := i.elim f P
  obtain ⟨q, hq, hrel⟩ := exists_implicit_equation P e hP f
  have hzero : aeval y q = 0 := (hrel q).mpr dvd_rfl
  have hp := pderiv_none_ne_zero_of_relation P hP f hq.ne_zero hzero
  let d := aeval y (pderiv none q)
  let g (i : ι) := -aeval y (pderiv (some i) q)
  have hd : d ≠ 0 := fun h ↦ not_dvd_pderiv_of_ne_zero none hp ((hrel _).mp h)
  have hm (r : MvPolynomial (Option ι) k) : aeval y r ∈ Algebra.adjoin k (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨r, rfl⟩
  refine ⟨d, g, hd, hm _, fun i ↦ (Algebra.adjoin k (Set.range y)).neg_mem (hm _), fun j ↦ ?_⟩
  have hj := pderiv_aeval y j q
  rw [hzero, map_zero, Fintype.sum_option] at hj
  change 0 = d * pderiv j f + ∑ i, aeval y (pderiv (some i) q) * pderiv j (P i) at hj
  simpa only [g, neg_mul, Finset.sum_neg_distrib] using eq_neg_iff_add_eq_zero.mpr hj.symm

end MvPolynomial
