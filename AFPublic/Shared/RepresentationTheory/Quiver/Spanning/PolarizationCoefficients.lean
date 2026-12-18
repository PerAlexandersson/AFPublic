/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Coeff
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.Polarization
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.Fintype.Defs

/-!
# Coefficients used in arrow polarization

## Main declarations

* `taggedSubstitution_coeff`: a block tag records precisely the block homogeneous component.
* `coeff_prod_rename_sigma`: coefficients of products in disjoint variable blocks factor.
* `coeff_squarefree_sum_pow`: the squarefree coefficient of the indicated power is a factorial.

These are the coefficient calculations in worksheet A2, Schofield--Van den Bergh,
arXiv:math/9907174v1, proof of Theorem 2.3. We keep all copy variables independent.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {R σ I : Type*} [CommSemiring R]

/-- Record the block of each variable by an independent outer variable. -/
def taggedSubstitution (block : σ → I) :
    MvPolynomial σ R →+* MvPolynomial I (MvPolynomial σ R) :=
  eval₂Hom (C.comp C) (fun x ↦ monomial (Finsupp.single (block x) 1) (X x))

/-- The tag of a monomial is its block multidegree. -/
theorem taggedSubstitution_monomial (block : σ → I) (e : σ →₀ ℕ) (c : R) :
    taggedSubstitution block (monomial e c) = monomial (e.mapDomain block) (monomial e c) := by
  classical
  rw [taggedSubstitution, eval₂Hom_monomial]
  simp only [RingHom.comp_apply, monomial_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.prod, ← monomial_sum_prod]
  change C (C c) * monomial (e.mapDomain block) (∏ x ∈ e.support, X x ^ e x) = _
  rw [C_mul_monomial, prod_X_pow_eq_monomial, C_mul_monomial, mul_one]

/-- The ordinary pushforward of exponents is the weight associated to block labels. -/
theorem weight_single_labels (block : σ → I) (e : σ →₀ ℕ) :
    Finsupp.weight (fun x ↦ Finsupp.single (block x) 1) e = e.mapDomain block := by
  classical
  simp [Finsupp.weight_apply, Finsupp.mapDomain, Finsupp.smul_single, smul_eq_mul]

/-- Extracting a tag coefficient is projection to the corresponding block degree. -/
theorem taggedSubstitution_coeff (block : σ → I) (p : MvPolynomial σ R) (d : I →₀ ℕ) :
    (taggedSubstitution block p).coeff d =
      weightedHomogeneousComponent (fun x ↦ Finsupp.single (block x) 1) d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [taggedSubstitution_monomial]
    have he : (monomial e c).IsWeightedHomogeneous
        (fun x ↦ Finsupp.single (block x) 1) (e.mapDomain block) :=
      isWeightedHomogeneous_monomial _ _ _ (weight_single_labels block e)
    rw [weightedHomogeneousComponent_of_mem he, coeff_monomial]
    by_cases h : e.mapDomain block = d
    · subst d
      simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

section Disjoint

variable [Fintype I] {J : I → Type*}

/-- Combine exponent vectors on pairwise disjoint blocks. -/
def sigmaExponent (d : ∀ i, J i →₀ ℕ) : (Σ i, J i) →₀ ℕ :=
  ∑ i, (d i).mapDomain (Sigma.mk i)

@[simp] theorem sigmaExponent_apply (d : ∀ i, J i →₀ ℕ) (i : I) (x : J i) :
    sigmaExponent d ⟨i, x⟩ = d i x := by
  classical
  rw [sigmaExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.mapDomain_apply_of_injective (fun x y h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) _ _
  · intro j _ hji
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, hy⟩
    exact hji (congrArg Sigma.fst hy)
  · simp

/-- Combining the blocks is injective, including empty blocks. -/
theorem sigmaExponent_injective : Function.Injective (sigmaExponent (I := I) (J := J)) := by
  intro d e h
  exact funext fun i ↦ Finsupp.ext fun x ↦ by
    simpa only [sigmaExponent_apply] using congrArg (fun f ↦ f ⟨i, x⟩) h

/-- A coefficient of a product in disjoint blocks is the product of its block coefficients. -/
theorem coeff_prod_rename_sigma (p : ∀ i, MvPolynomial (J i) R) (d : ∀ i, J i →₀ ℕ) :
    (∏ i, rename (Sigma.mk i) (p i)).coeff (sigmaExponent d) = ∏ i, (p i).coeff (d i) := by
  classical
  have hp (i : I) : rename (Sigma.mk i) (p i) =
      ∑ e ∈ (p i).support, monomial (e.mapDomain (Sigma.mk i)) ((p i).coeff e) := by
    conv_lhs => rw [(p i).as_sum]
    simp only [map_sum, rename_monomial]
  simp_rw [hp]
  rw [Finset.prod_univ_sum, coeff_sum]
  simp only [← monomial_sum_prod, coeff_monomial]
  change (∑ e ∈ Fintype.piFinset (fun i ↦ (p i).support),
    if sigmaExponent e = sigmaExponent d then ∏ i, (p i).coeff (e i) else 0) = _
  simp only [sigmaExponent_injective.eq_iff]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ hed
    simp [hed]
  · intro hd
    obtain ⟨i, hi⟩ : ∃ i, (p i).coeff (d i) = 0 := by
      by_contra hn
      push Not at hn
      exact hd (by simpa only [Fintype.mem_piFinset, mem_support_iff] using hn)
    simpa using Finset.prod_eq_zero (f := fun i ↦ (p i).coeff (d i)) (Finset.mem_univ i) hi

end Disjoint

/-- The squarefree exponent on a finite variable set. -/
def squarefreeExponent (T : Type*) [Fintype T] : T →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)

@[simp] theorem squarefreeExponent_apply (T : Type*) [Fintype T] (x : T) :
    squarefreeExponent T x = 1 := rfl

/-- The top squarefree coefficient is the number of permutations of the variable set. -/
theorem coeff_squarefree_sum_pow (T : Type*) [Fintype T] (n : ℕ) :
    ((∑ x : T, X x : MvPolynomial T R) ^ n).coeff (squarefreeExponent T) =
      if Fintype.card T = n then (Fintype.card T).factorial else 0 := by
  classical
  rw [coeff_sum_X_pow_of_fintype]
  have hs : (squarefreeExponent T).sum (fun _ m ↦ m) = Fintype.card T := by
    rw [Finsupp.sum_fintype] <;> simp
  have hm : (squarefreeExponent T).multinomial = (Fintype.card T).factorial := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
    simp
  simp only [hs, hm]

/-- The simultaneous squarefree coefficient of independent copy blocks is a product
of factorials, and is zero for every other original block degree. -/
theorem coeff_copyBlockPowers [Fintype I] (δ n : I → ℕ) :
    (∏ i, (∑ j : Fin (δ i), X (⟨i, j⟩ : Σ i, Fin (δ i)) :
      MvPolynomial (Σ i, Fin (δ i)) R) ^ n i).coeff
        (sigmaExponent (fun i ↦ squarefreeExponent (Fin (δ i)))) =
      if n = δ then (∏ i, (δ i).factorial : ℕ) else 0 := by
  classical
  have hp (i : I) : (∑ j : Fin (δ i), X (⟨i, j⟩ : Σ i, Fin (δ i)) :
      MvPolynomial (Σ i, Fin (δ i)) R) ^ n i =
      rename (Sigma.mk i) ((∑ j : Fin (δ i), X j) ^ n i) := by simp
  simp_rw [hp]
  rw [coeff_prod_rename_sigma]
  simp only [coeff_squarefree_sum_pow, Fintype.card_fin]
  by_cases hn : n = δ
  · subst n
    simp [Nat.cast_prod]
  · obtain ⟨i, hi⟩ : ∃ i, δ i ≠ n i := by
      by_contra h
      push Not at h
      exact hn (funext fun i ↦ (h i).symm)
    rw [ite_eq_right hn]
    have hz := Finset.prod_eq_zero (f := fun i ↦
      if δ i = n i then ((δ i).factorial : R) else 0) (Finset.mem_univ i) (ite_eq_right hi)
    simpa only [apply_ite, Nat.cast_zero] using hz

end Quiver.RepSpace.Spanning
