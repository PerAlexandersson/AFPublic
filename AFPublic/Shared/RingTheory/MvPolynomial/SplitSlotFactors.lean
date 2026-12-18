/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Prime allocation in independent polynomial slots

## Main declarations

* `exists_joint_divisor_of_dvd_genericRight`: a genuine polynomial divisor lift.
* `slotEmbedding`, `slotPolynomial`: a common left block and independent right blocks.
* `exists_pure_left_of_dvd_distinct_slots`: a common divisor of distinct slots is pure left.
* `existsUnique_slot_of_prime_dvd_product`: primitive evaluation families allocate each
  prime divisor of the slot product to exactly one slot.
* `associated_slot_factors_of_permutation_invariance`: a divisor's symmetry preserves
  its allocated factors up to units.

Source: companion `core-lemma-1`, the UFD allocation step. The primitive-family hypothesis
states that every common divisor of the left evaluation family is a unit. Permutation
invariance of a proposed factor is a separate obligation, not a consequence of this lemma.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k σ τ I : Type*} [Field k]

/-- A factor over the right rational-function field is associated to the localization
of a genuine joint polynomial divisor. Clearing arbitrary denominators would not
ensure that the lift survives a prescribed specialization of the original polynomial. -/
theorem exists_joint_divisor_of_dvd_genericRight
    {P : MvPolynomial (σ ⊕ τ) k} (hP : P ≠ 0)
    {f : MvPolynomial σ (FractionRing (MvPolynomial τ k))} (hf : f ∣ genericRight P) :
    ∃ F : MvPolynomial (σ ⊕ τ) k, F ∣ P ∧ Associated (genericRight F) f := by
  induction P using WfDvdMonoid.induction_on_irreducible generalizing f with
  | zero => exact (hP rfl).elim
  | unit P hunit =>
    refine ⟨1, one_dvd _, ?_⟩
    rw [map_one]
    exact (associated_one_iff_isUnit.mpr
      (isUnit_of_dvd_unit hf (hunit.map genericRight))).symm
  | mul P q hP0 hq ih =>
    rw [map_mul] at hf
    by_cases hqu : IsUnit (genericRight q)
    · obtain ⟨F, hF, ha⟩ := ih hP0 (hqu.dvd_mul_left.mp hf)
      exact ⟨F, hF.trans (dvd_mul_left P q), ha⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hf
      obtain ⟨F, hF, hFb⟩ := ih hP0 hb
      rcases (irreducible_genericRight hq hqu).dvd_iff.mp ha with hau | haq
      · refine ⟨F, hF.trans (dvd_mul_left P q), ?_⟩
        rw [hab]
        exact hFb.trans (associated_unit_mul_left b a hau).symm
      · refine ⟨q * F, mul_dvd_mul_left q hF, ?_⟩
        rw [map_mul, hab]
        exact haq.mul_mul hFb

/-- Put the right variables in slot `i`, leaving the common left variables unchanged. -/
def slotEmbedding (i : I) : σ ⊕ τ → σ ⊕ (I × τ) :=
  Sum.elim Sum.inl (fun t ↦ Sum.inr (i, t))

theorem slotEmbedding_injective (i : I) : Function.Injective (slotEmbedding (σ := σ)
    (τ := τ) i) := by
  rintro (s | t) (s' | t') h <;> simp_all [slotEmbedding]

/-- A polynomial evaluated in a single independent right-variable slot. -/
def slotPolynomial (i : I) (p : MvPolynomial (σ ⊕ τ) k) :
    MvPolynomial (σ ⊕ (I × τ)) k := rename (slotEmbedding i) p

theorem slotPolynomial_ne_zero (i : I) {p : MvPolynomial (σ ⊕ τ) k} (hp : p ≠ 0) :
    slotPolynomial i p ≠ 0 := fun h ↦
  hp (rename_injective _ (slotEmbedding_injective i) (h.trans (map_zero _).symm))

/-- Over a domain, every variable of a divisor occurs in the nonzero dividend. -/
theorem vars_subset_of_dvd_of_ne_zero {R ν : Type*} [CommSemiring R] [NoZeroDivisors R]
    {p q : MvPolynomial ν R} (hpq : p ∣ q) (hq : q ≠ 0) : vars p ⊆ vars q := by
  obtain ⟨r, rfl⟩ := hpq
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hq
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hq
  intro v hv
  apply mem_vars_iff_degreeOf_ne_zero.mpr
  have hd := degreeOf_mul_eq (n := v) hp0 hr0
  have hv' := mem_vars_iff_degreeOf_ne_zero.mp hv
  lia

/-- A common divisor of two distinct independent slots has no right variables. -/
theorem exists_pure_left_of_dvd_distinct_slots {i j : I} (hij : i ≠ j)
    {p : MvPolynomial (σ ⊕ τ) k} (hp : p ≠ 0)
    {q : MvPolynomial (σ ⊕ (I × τ)) k}
    (hi : q ∣ slotPolynomial i p) (hj : q ∣ slotPolynomial j p) :
    ∃ r : MvPolynomial σ k, rename Sum.inl r = q := by
  apply exists_rename_eq_of_vars_subset_range q Sum.inl Sum.inl_injective
  intro v hv
  have hvi := vars_subset_of_dvd_of_ne_zero hi (slotPolynomial_ne_zero i hp) hv
  have hvj := vars_subset_of_dvd_of_ne_zero hj (slotPolynomial_ne_zero j hp) hv
  obtain ⟨u, _, hu⟩ := mem_vars_rename (slotEmbedding i) p hvi
  obtain ⟨w, _, hw⟩ := mem_vars_rename (slotEmbedding j) p hvj
  cases u with
  | inl s => exact ⟨s, hu⟩
  | inr t =>
    cases w with
    | inl s => simp [slotEmbedding] at hu hw; grind
    | inr t' =>
      have he : i = j := by
        have h := hu.trans hw.symm
        simp only [slotEmbedding, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at h
        exact h.1
      exact (hij he).elim

/-- Specialize every slot's right coordinates to the same constant point. -/
def specializeSlots (y : τ → k) :
    MvPolynomial (σ ⊕ (I × τ)) k →+* MvPolynomial σ k :=
  eval₂Hom C (Sum.elim X (fun t ↦ C (y t.2)))

@[simp] theorem specializeSlots_slotPolynomial (y : τ → k) (i : I)
    (p : MvPolynomial (σ ⊕ τ) k) :
    specializeSlots y (slotPolynomial i p) = specializeRight y p := by
  unfold specializeSlots slotPolynomial specializeRight
  rw [eval₂Hom_rename]
  apply congrArg (fun t : σ ⊕ τ → MvPolynomial σ k ↦ eval₂Hom C t p)
  ext (_ | _) <;> rfl

@[simp] theorem specializeSlots_rename_inl (y : τ → k) (p : MvPolynomial σ k) :
    specializeSlots (I := I) y (rename Sum.inl p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [specializeSlots]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, hp, rename_X]
    congr 1
    simp [specializeSlots]

/-- Distinct slots of a primitive evaluation family have no common nonunit divisor. -/
theorem isRelPrime_slotPolynomial {i j : I} (hij : i ≠ j)
    {p : MvPolynomial (σ ⊕ τ) k} (hp : p ≠ 0)
    (hprimitive : ∀ r : MvPolynomial σ k,
      (∀ y : τ → k, r ∣ specializeRight y p) → IsUnit r) :
    IsRelPrime (slotPolynomial i p) (slotPolynomial j p) := by
  intro q hi hj
  obtain ⟨r, hr⟩ := exists_pure_left_of_dvd_distinct_slots hij hp hi hj
  have hrdiv : ∀ y : τ → k, r ∣ specializeRight y p := fun y ↦ by
    simpa only [← hr, specializeSlots_rename_inl, specializeSlots_slotPolynomial] using
      map_dvd (specializeSlots y) hi
  exact hr ▸ (hprimitive r hrdiv).map (rename Sum.inl)

/-- In a primitive evaluation family, each prime divisor of the independent slot
product belongs to exactly one slot. Nonzero slot polynomials and the primitive
family hypothesis exclude the pure-left exception to disjoint-variable coprimality. -/
theorem existsUnique_slot_of_prime_dvd_product [Fintype I]
    {p : MvPolynomial (σ ⊕ τ) k} (hp : p ≠ 0)
    (hprimitive : ∀ r : MvPolynomial σ k,
      (∀ y : τ → k, r ∣ specializeRight y p) → IsUnit r)
    {q : MvPolynomial (σ ⊕ (I × τ)) k} (hq : Prime q)
    (hdiv : q ∣ ∏ i : I, slotPolynomial i p) :
    ∃! i : I, q ∣ slotPolynomial i p := by
  obtain ⟨i, _, hi⟩ := hq.exists_mem_finset_dvd hdiv
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact hq.not_isUnit ((isRelPrime_slotPolynomial hji hp hprimitive) hj hi)

/-- A divisor of a finite product can be allocated among divisors of its individual
factors. The factorization is up to a unit, including the empty-product case. -/
theorem exists_factors_of_dvd_product [Fintype I] {ν : Type*}
    (p : I → MvPolynomial ν k) {F : MvPolynomial ν k} (hF : F ∣ ∏ i, p i) :
    ∃ f : I → MvPolynomial ν k,
      (∀ i, f i ∣ p i) ∧ Associated F (∏ i, f i) := by
  classical
  have h (s : Finset I) : ∀ F : MvPolynomial ν k, F ∣ ∏ i ∈ s, p i →
      ∃ f : I → MvPolynomial ν k,
        (∀ i, f i ∣ p i) ∧ Associated F (∏ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro F hF
      refine ⟨fun _ ↦ 1, fun _ ↦ one_dvd _, ?_⟩
      simp only [Finset.prod_empty] at hF ⊢
      exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hF)
    | insert i s hi ih =>
      intro F hF
      rw [Finset.prod_insert hi] at hF
      obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hF
      obtain ⟨f, hf, hfb⟩ := ih b hb
      refine ⟨Function.update f i a, ?_, ?_⟩
      · intro j
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using ha
        · simpa only [Function.update_of_ne hji] using hf j
      · have hrest : (∏ j ∈ s, Function.update f i a j) = ∏ j ∈ s, f j := by
          exact Finset.prod_congr rfl fun j hj ↦ by
            simp only [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        rw [Finset.prod_insert hi, Function.update_self, hrest, hab]
        exact hfb.mul_left a
  exact h Finset.univ F hF

/-- Two factorizations with one divisor in each primitive slot agree in every slot,
up to units. Relative primality rules out transfer of factors between different slots. -/
theorem associated_slot_factors_of_associated_products [Fintype I]
    {p : MvPolynomial (σ ⊕ τ) k} (hp : p ≠ 0)
    (hprimitive : ∀ r : MvPolynomial σ k,
      (∀ y : τ → k, r ∣ specializeRight y p) → IsUnit r)
    (f g : I → MvPolynomial (σ ⊕ (I × τ)) k)
    (hf : ∀ i, f i ∣ slotPolynomial i p) (hg : ∀ i, g i ∣ slotPolynomial i p)
    (hprod : Associated (∏ i, f i) (∏ i, g i)) : ∀ i, Associated (f i) (g i) := by
  classical
  have hle (f g : I → MvPolynomial (σ ⊕ (I × τ)) k)
      (hf : ∀ i, f i ∣ slotPolynomial i p) (hg : ∀ i, g i ∣ slotPolynomial i p)
      (hprod : (∏ i, f i) ∣ ∏ i, g i) (i : I) : f i ∣ g i := by
    have hd := (Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans hprod
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)] at hd
    have hrel : IsRelPrime (f i) (∏ j ∈ Finset.univ.erase i, g j) := by
      refine IsRelPrime.prod_right fun j hj ↦ ?_
      exact ((isRelPrime_slotPolynomial (Ne.symm (Finset.mem_erase.mp hj).1) hp
        hprimitive).of_dvd_left (hf i)).of_dvd_right (hg j)
    exact hrel.dvd_of_dvd_mul_right hd
  exact fun i ↦
    associated_of_dvd_dvd (hle f g hf hg hprod.dvd i) (hle g f hg hf hprod.symm.dvd i)

/-- Reindex the independent right-variable slots. -/
def permuteSlots (π : Equiv.Perm I) :
    MvPolynomial (σ ⊕ (I × τ)) k ≃ₐ[k] MvPolynomial (σ ⊕ (I × τ)) k :=
  renameEquiv k (Equiv.sumCongr (Equiv.refl σ) (Equiv.prodCongr π (Equiv.refl τ)))

@[simp] theorem permuteSlots_slotPolynomial (π : Equiv.Perm I) (i : I)
    (p : MvPolynomial (σ ⊕ τ) k) :
    permuteSlots π (slotPolynomial i p) = slotPolynomial (π i) p := by
  change rename _ (rename _ p) = rename _ p
  rw [rename_rename]
  apply congrArg (fun t : σ ⊕ τ → σ ⊕ (I × τ) ↦ rename t p)
  ext (_ | _) <;> rfl

/-- Source specialization commutes with reindexing the independent right slots. -/
theorem specializeRight_permuteSlots (π : Equiv.Perm I) (y : I × τ → k)
    (p : MvPolynomial (σ ⊕ (I × τ)) k) :
    specializeRight y (permuteSlots π p) =
      specializeRight (fun t ↦ y (π t.1, t.2)) p := by
  change eval₂Hom C _ (rename _ p) = eval₂Hom C _ p
  rw [eval₂Hom_rename]
  apply congrArg (fun t : σ ⊕ (I × τ) → MvPolynomial σ k ↦ eval₂Hom C t p)
  ext (_ | _) <;> rfl

/-- If a divisor itself is preserved by a slot permutation, its allocation to slots
is preserved as well. Invariance of only the full slot product would not suffice. -/
theorem associated_slot_factors_of_permutation_invariance [Fintype I]
    {p : MvPolynomial (σ ⊕ τ) k} (hp : p ≠ 0)
    (hprimitive : ∀ r : MvPolynomial σ k,
      (∀ y : τ → k, r ∣ specializeRight y p) → IsUnit r)
    {F : MvPolynomial (σ ⊕ (I × τ)) k}
    (f : I → MvPolynomial (σ ⊕ (I × τ)) k)
    (hf : ∀ i, f i ∣ slotPolynomial i p) (hF : Associated F (∏ i, f i))
    (π : Equiv.Perm I) (hπ : Associated (permuteSlots π F) F) :
    ∀ i, Associated (permuteSlots π (f i)) (f (π i)) := by
  let g : I → MvPolynomial (σ ⊕ (I × τ)) k :=
    fun j ↦ permuteSlots π (f (π.symm j))
  have hg (j : I) : g j ∣ slotPolynomial j p := by
    have hd := map_dvd (permuteSlots (k := k) (σ := σ) (τ := τ) π).toRingEquiv.toRingHom
      (hf (π.symm j))
    change permuteSlots π (f (π.symm j)) ∣
      permuteSlots π (slotPolynomial (π.symm j) p) at hd
    simpa only [permuteSlots_slotPolynomial, Equiv.apply_symm_apply] using hd
  have hprodg : (∏ j, g j) = permuteSlots π (∏ i, f i) := by
    rw [map_prod]
    exact Equiv.prod_comp π.symm (fun i ↦ permuteSlots π (f i))
  have hprod : Associated (∏ i, f i) (∏ j, g j) := by
    rw [hprodg]
    exact hF.symm.trans (hπ.symm.trans (hF.map (permuteSlots π).toRingEquiv.toRingHom))
  have hall := associated_slot_factors_of_associated_products hp hprimitive f g hf hg hprod
  intro i
  simpa only [g, Equiv.symm_apply_apply] using (hall (π i)).symm

end MvPolynomial
