/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Valuation normalization, reduction, and simple-root lifting

We formalize the algebraic normalization and lifting steps of the companion's
`core-lemma-2`. The root-lifting reference is Stacks, Tag 04GE.

## Main declarations

* `MvPolynomial.exists_integral_factorization`: a factorization over the fraction field
  of a DVR can be normalized to an integral factorization with nonzero reductions.
* `MvPolynomial.IsWeightedHomogeneous.of_map_eq_smul`: weighted homogeneity descends
  through an injective coefficient map after nonzero scalar normalization.
* `PowerSeries.exists_eval_eq_zero_of_simple_root`: a simple root of a polynomial's
  constant-coefficient reduction lifts to a power-series root, without a monicity assumption.

The nonmonic complete-ring Newton argument adapts
`IsAdicComplete.henselianRing` in Mathlib's `RingTheory/Henselian.lean`
(Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`).
-/

public section

namespace MvPolynomial

variable {σ R K : Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]

private theorem exists_normalized (G : MvPolynomial σ K) (hG : G ≠ 0) :
    ∃ (G' : MvPolynomial σ R) (c : Kˣ),
      map (algebraMap R K) G' = c • G ∧
      map (IsLocalRing.residue R) G' ≠ 0 := by
  classical
  obtain ⟨i, hi, hmax⟩ := G.support.exists_max_image
    (fun j ↦ ValuationRing.valuation R K (G.coeff j))
    (support_nonempty.mpr hG)
  have hi0 : G.coeff i ≠ 0 := mem_support_iff.mp hi
  let c : Kˣ := Units.mk0 (G.coeff i)⁻¹ (inv_ne_zero hi0)
  have hc : ∀ j, ∃ a : R, algebraMap R K a = (c : K) * G.coeff j := by
    intro j
    by_cases hj : j ∈ G.support
    · obtain ⟨a, ha⟩ := hmax j hj
      refine ⟨a, ?_⟩
      change a • G.coeff i = G.coeff j at ha
      rw [Algebra.smul_def] at ha
      dsimp [c]
      apply (mul_right_cancel₀ hi0)
      rw [ha]
      field_simp
    · exact ⟨0, by simp [notMem_support_iff.mp hj]⟩
  have hrange : c • G ∈ Set.range (map (algebraMap R K)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨j, _, rfl⟩ := mem_coeffs_iff.mp ha
    simpa [Units.smul_def, coeff_smul] using hc j
  obtain ⟨G', hG'⟩ := hrange
  refine ⟨G', c, hG', ?_⟩
  have hci : G'.coeff i = 1 := by
    apply IsFractionRing.injective R K
    have he := congrArg (fun p : MvPolynomial σ K ↦ p.coeff i) hG'
    simpa [coeff_map, Units.smul_def, coeff_smul, c, hi0] using he
  intro hz
  have he := congrArg (fun p : MvPolynomial σ (IsLocalRing.ResidueField R) ↦ p.coeff i) hz
  simp [coeff_map, hci] at he

private theorem exists_unit_coeff (P : MvPolynomial σ R)
    (hP : map (IsLocalRing.residue R) P ≠ 0) : ∃ i, IsUnit (P.coeff i) := by
  obtain ⟨i, hi⟩ := exists_coeff_ne_zero hP
  refine ⟨i, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  simpa only [coeff_map] using hi

private theorem exists_scalar_of_map_eq_smul (P U : MvPolynomial σ R)
    (hP : map (IsLocalRing.residue R) P ≠ 0) (t : K)
    (ht : map (algebraMap R K) U = t • map (algebraMap R K) P) :
    ∃ r : R, algebraMap R K r = t ∧ U = C r * P := by
  obtain ⟨i, hi⟩ := exists_unit_coeff P hP
  obtain ⟨u, hu⟩ := hi
  let r : R := ↑u⁻¹ * U.coeff i
  have he : algebraMap R K (U.coeff i) = t * algebraMap R K (P.coeff i) := by
    simpa only [coeff_map, coeff_smul, smul_eq_mul] using
      congrArg (fun p : MvPolynomial σ K ↦ p.coeff i) ht
  have hr : algebraMap R K r = t := by
    dsimp [r]
    rw [map_mul, he, ← hu, mul_left_comm, ← map_mul, Units.inv_mul, map_one, mul_one]
  refine ⟨r, hr, map_injective _ (IsFractionRing.injective R K) ?_⟩
  rw [map_mul, map_C, hr, C_mul']
  exact ht

/-- We normalize both fraction-field factors of a polynomial with nonzero reduction.
This is the minimum-coefficient-valuation step in the companion's `core-lemma-2`. -/
theorem exists_integral_factorization
    (P : MvPolynomial σ R) (hP : map (IsLocalRing.residue R) P ≠ 0)
    (G H : MvPolynomial σ K) (h : map (algebraMap R K) P = G * H) :
    ∃ (G' H' : MvPolynomial σ R) (c d : Kˣ),
      map (algebraMap R K) G' = c • G ∧
      map (algebraMap R K) H' = d • H ∧ P = G' * H' ∧
      map (IsLocalRing.residue R) G' ≠ 0 ∧
      map (IsLocalRing.residue R) H' ≠ 0 := by
  have hP0 : P ≠ 0 := fun hz ↦ hP (by rw [hz, map_zero])
  have hprod : G * H ≠ 0 := by
    rw [← h]
    exact fun hz ↦ hP0 (map_injective _ (IsFractionRing.injective R K)
      (hz.trans (map_zero _).symm))
  obtain ⟨G', c, hc, hG'⟩ := exists_normalized (R := R) G (left_ne_zero_of_mul hprod)
  obtain ⟨H', d, hd, hH'⟩ := exists_normalized (R := R) H (right_ne_zero_of_mul hprod)
  have hred : map (IsLocalRing.residue R) (G' * H') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hG' hH'
  have ht : map (algebraMap R K) (G' * H') =
      ((c : K) * (d : K)) • map (algebraMap R K) P := by
    rw [map_mul, hc, hd, h]
    simp only [Units.smul_def, smul_eq_C_mul, map_mul]
    ring
  obtain ⟨r, _, hr⟩ := exists_scalar_of_map_eq_smul P (G' * H') hP _ ht
  have hrunit : IsUnit r := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit r).mp
    intro hz
    apply hred
    rw [hr, map_mul, map_C, hz, C_0, zero_mul]
  obtain ⟨u, hu⟩ := hrunit
  let G'' : MvPolynomial σ R := C (↑u⁻¹ : R) * G'
  have hfactor : P = G'' * H' := by
    dsimp [G'']
    rw [mul_assoc, hr, ← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  refine ⟨G'', H', Units.map (algebraMap R K).toMonoidHom u⁻¹ * c, d, ?_, hd,
    hfactor, ?_, hH'⟩
  · dsimp [G'']
    rw [map_mul, map_C, hc]
    simp only [Units.smul_def, Units.val_mul, Units.coe_map, smul_eq_C_mul, map_mul,
      mul_assoc]
    rfl
  · intro hz
    apply hP
    rw [hfactor, map_mul, hz, zero_mul]

end MvPolynomial

namespace MvPolynomial.IsWeightedHomogeneous

variable {σ R S M : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
  {w : σ → M} {m : M} {P : MvPolynomial σ R}

/-- Coefficient specialization preserves weighted homogeneity, including reduction. -/
theorem map (hP : P.IsWeightedHomogeneous w m) (f : R →+* S) :
    (MvPolynomial.map f P).IsWeightedHomogeneous w m := by
  intro i hi
  exact hP fun hz ↦ hi (by simp [coeff_map, hz])

/-- Weighted homogeneity descends through an injective coefficient map. -/
theorem of_map (f : R →+* S) (hf : Function.Injective f)
    (hP : (MvPolynomial.map f P).IsWeightedHomogeneous w m) :
    P.IsWeightedHomogeneous w m := by
  intro i hi
  apply hP
  simpa only [coeff_map, map_ne_zero_iff f hf] using hi

/-- We can descend weighted homogeneity after normalizing by a unit scalar.
Together with `map`, this gives its preservation under normalization and reduction
in the companion's `core-lemma-2`. -/
theorem of_map_eq_smul {G : MvPolynomial σ S} (hG : G.IsWeightedHomogeneous w m)
    (f : R →+* S) (hf : Function.Injective f) (c : Sˣ)
    (h : MvPolynomial.map f P = c • G) : P.IsWeightedHomogeneous w m := by
  apply of_map f hf
  rw [h, Units.smul_def, smul_eq_C_mul]
  exact hG.C_mul _

end MvPolynomial.IsWeightedHomogeneous

namespace PowerSeries

open Polynomial
open scoped Ring

/-- The complete-ring Newton argument does not require the polynomial to be monic.
Adapted from Mathlib's `IsAdicComplete.henselianRing`. -/
private theorem exists_root_of_isAdicComplete {A : Type*} [CommRing A]
    (I : Ideal A) [IsAdicComplete I A] (f : Polynomial A) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : A, f.IsRoot a ∧ a - a₀ ∈ I := by
  classical
  let f' := derivative f
  let c : ℕ → A := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := fun _ ↦ rfl
  have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => ?_
    rw [hc, sub_eq_add_neg, ← add_zero a₀]
    refine ih.add ?_
    rw [SModEq.zero, Ideal.neg_mem_iff]
    refine I.mul_mem_right _ ?_
    rw [← SModEq.zero] at h₁ ⊢
    exact (ih.eval f).trans h₁
  have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
    intro n
    have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    convert h₂ using 1
    exact SModEq.def.mp ((hc_mod n).eval _)
  have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
    | succ n ih => ?_
    rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
      add_neg_cancel_comm]
    rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
      Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
    swap
    · intro i
      rw [zero_mul]
    refine Ideal.add_mem _ ?_ ?_
    · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
        mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
      exact Ideal.zero_mem _
    · refine Submodule.sum_mem _ ?_
      simp only [Finset.mem_Ico]
      rintro i ⟨h2i, _⟩
      have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
      refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
      rw [pow_mul']
      exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal A)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => rw [add_zero]
    | succ k ih => ?_
    rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
    refine ih.add ?_
    symm
    rw [SModEq.zero, Ideal.neg_mem_iff]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
    rw [add_assoc]
    exact le_self_add
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
  refine ⟨a, ?_, ?_⟩
  · show f.IsRoot a
    suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal A)] by exact IsHausdorff.haus' _ this
    intro n
    specialize ha n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
    refine (ha.symm.eval f).trans ?_
    rw [SModEq.zero]
    exact Ideal.pow_le_pow_right le_self_add (hfcI _)
  · show a - a₀ ∈ I
    specialize ha (0 + 1)
    rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
    rw [← SModEq.sub_mem, ← add_zero a₀]
    refine ha.symm.trans (SModEq.rfl.add ?_)
    rw [SModEq.zero, Ideal.neg_mem_iff]
    exact Ideal.mul_mem_right _ _ h₁

/-- A simple root of the constant-coefficient reduction lifts to a power-series root.
This is the simple-root lifting step of the companion's `core-lemma-2`
(Stacks, Tag 04GE); the polynomial need not be monic. -/
theorem exists_eval_eq_zero_of_simple_root {H : Type*} [Field H]
    (q : Polynomial (PowerSeries H)) (u₀ : H)
    (h0 : (q.map (constantCoeff (R := H))).eval u₀ = 0)
    (h1 : (q.map (constantCoeff (R := H))).derivative.eval u₀ ≠ 0) :
    ∃ u : PowerSeries H, q.eval u = 0 ∧ constantCoeff u = u₀ := by
  have he (p : Polynomial (PowerSeries H)) :
      constantCoeff (p.eval (C u₀)) = (p.map constantCoeff).eval u₀ := by
    simpa only [constantCoeff_C] using
      (Polynomial.eval_map_apply (p := p) constantCoeff (C u₀)).symm
  have hroot : q.eval (C u₀) ∈ (Ideal.span {X} : Ideal (PowerSeries H)) := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, he]
    exact h0
  have hderiv : IsUnit (q.derivative.eval (C u₀)) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, he, ← Polynomial.derivative_map]
    exact h1
  obtain ⟨u, hu, hu₀⟩ := exists_root_of_isAdicComplete
    (Ideal.span {X}) q (C u₀) hroot (hderiv.map (Ideal.Quotient.mk _))
  refine ⟨u, hu, ?_⟩
  rwa [Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C, sub_eq_zero] at hu₀

end PowerSeries
