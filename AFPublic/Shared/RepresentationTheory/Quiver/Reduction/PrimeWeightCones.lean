/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SemiInvariantPrimePresentation
import AFPublic.Shared.LinearAlgebra.FiniteIntegralConeInequalities
import Mathlib.Tactic
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation

/-! # Actual finite generator cones and boundary separating certificates -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction.SemiInvariantPrimePresentation

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {b : Q → ℕ}
variable (F : SemiInvariantPrimePresentation (k := k) b)

/-- The actual weight monoid of generator products avoiding the distinguished prime. -/
def withoutPrimeMonoid (i : Fin F.count) : AddSubmonoid (Q → ℤ) :=
  AddSubmonoid.closure (F.character '' {j | j ≠ i})

/-- Every weight in this monoid has a literal product avoiding the prime. -/
theorem exists_exponents_without_prime (i : Fin F.count) {eta : Q → ℤ}
    (heta : eta ∈ F.withoutPrimeMonoid i) :
    ∃ a : Fin F.count → ℕ, a i = 0 ∧ ∑ j, a j • F.character j = eta := by
  classical
  induction heta using AddSubmonoid.closure_induction with
  | mem eta h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · simp [Ne.symm hj]
    · simp [Pi.single_apply]
  | zero => exact ⟨0, rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, hai, ha⟩ := hx
    obtain ⟨c, hci, hc⟩ := hy
    refine ⟨a + c, by simp only [Pi.add_apply, hai, hci, add_zero], ?_⟩
    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, ha, hc]

/-- Pairwise nonassociate prime generators give an actual product not divisible by the
distinguished prime whenever its exponent is zero. -/
theorem not_dvd_monomial_without_prime (i : Fin F.count) (a : Fin F.count → ℕ)
    (hai : a i = 0) : ¬ F.generator i ∣ ∏ j, F.generator j ^ a j := by
  classical
  have hprod (s : Finset (Fin F.count)) : ¬ F.generator i ∣ ∏ j ∈ s, F.generator j ^ a j := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (F.prime i).not_dvd_one
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      intro hd
      rcases (F.prime i).dvd_or_dvd hd with hd | hd
      · by_cases hji : j = i
        · subst j
          rw [hai, pow_zero] at hd
          exact (F.prime i).not_dvd_one hd
        · exact F.nonassociated i j (Ne.symm hji)
            ((F.prime i).associated_of_dvd (F.prime j) ((F.prime i).dvd_of_dvd_pow hd))
      · exact ih hd
  exact hprod Finset.univ

/-- Every actual generator product belongs to the complete space at its actual weight. -/
theorem monomial_mem (a : Fin F.count → ℕ) :
    (∏ j, F.generator j ^ a j) ∈ semiInvariants k b (∑ j, a j • F.character j) := by
  rw [F.complete]
  exact Submodule.subset_span ⟨a, rfl, rfl⟩

/-- Divisibility of the complete presenting ray excludes the character from the cone
of products avoiding that prime. -/
theorem boundary_not_mem_saturation (i : Fin F.count) (χ : Q → ℤ)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • χ), F.generator i ∣ s) :
    χ ∉ (F.withoutPrimeMonoid i).nsmulSaturation := by
  intro hχ
  obtain ⟨N, hN, hNχ⟩ := AddSubmonoid.mem_nsmulSaturation.mp hχ
  obtain ⟨a, hai, ha⟩ := F.exists_exponents_without_prime i hNχ
  have hm := F.monomial_mem a
  rw [ha] at hm
  exact F.not_dvd_monomial_without_prime i a hai (hdiv N hN _ hm)

/-- Each generator-omission cone has a finite list of integral defining inequalities. -/
theorem exists_finite_cone_inequalities (i : Fin F.count) :
    ∃ T : Finset ((Q → ℤ) →+ ℤ), ∀ χ : Q → ℤ,
      χ ∈ (F.withoutPrimeMonoid i).nsmulSaturation ↔ ∀ ell ∈ T, 0 ≤ ell χ := by
  classical
  let s := (Finset.univ.erase i).image F.character
  have hs : (s : Set (Q → ℤ)) = F.character '' {j | j ≠ i} := by
    ext x
    simp [s]
  obtain ⟨T, hT⟩ := AddSubmonoid.exists_finite_integral_inequalities s
  refine ⟨T, fun χ ↦ ?_⟩
  simpa only [hs, withoutPrimeMonoid] using hT χ

/-- A nonzero complete homogeneous space contains at least one generator monomial of its weight. -/
theorem exists_exponents_of_effective {eta : Q → ℤ} (he : semiInvariants k b eta ≠ ⊥) :
    ∃ a : Fin F.count → ℕ, ∑ j, a j • F.character j = eta := by
  classical
  by_contra hn
  push Not at hn
  apply he
  rw [F.complete]
  have hz : {a : Fin F.count → ℕ | ∑ j, a j • F.character j = eta} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hn a
  rw [hz, Set.image_empty, Submodule.span_empty]

/-- A finite defining list provides the full separating certificate for every omitted prime. -/
theorem exists_boundary_separator (i : Fin F.count) (χ : Q → ℤ)
    (T : Finset ((Q → ℤ) →+ ℤ))
    (hT : ∀ x : Q → ℤ, x ∈ (F.withoutPrimeMonoid i).nsmulSaturation ↔
      ∀ ell ∈ T, 0 ≤ ell x)
    (heff : ∃ N : ℕ, 0 < N ∧ semiInvariants k b (N • χ) ≠ ⊥)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • χ), F.generator i ∣ s) :
    ∃ ell ∈ T, ell χ < 0 ∧ (∀ j, j ≠ i → 0 ≤ ell (F.character j)) ∧
      ell (F.character i) < 0 := by
  classical
  have hn := F.boundary_not_mem_saturation i χ hdiv
  rw [hT] at hn
  push Not at hn
  obtain ⟨ell, hell, hχ⟩ := hn
  have hoff (j : Fin F.count) (hj : j ≠ i) : 0 ≤ ell (F.character j) := by
    have hmem : F.character j ∈ (F.withoutPrimeMonoid i).nsmulSaturation :=
      (F.withoutPrimeMonoid i).le_nsmulSaturation
        (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩)
    exact (hT _).mp hmem ell hell
  refine ⟨ell, hell, hχ, hoff, ?_⟩
  by_contra hi
  have hall (j : Fin F.count) : 0 ≤ ell (F.character j) := by
    by_cases hj : j = i
    · subst j
      lia
    · exact hoff j hj
  obtain ⟨N, hN, hEff⟩ := heff
  obtain ⟨a, ha⟩ := F.exists_exponents_of_effective hEff
  have hsum : 0 ≤ ell (∑ j, a j • F.character j) := by
    rw [map_sum]
    apply Finset.sum_nonneg
    intro j _
    rw [map_nsmul]
    exact nsmul_nonneg (hall j) _
  rw [ha, map_nsmul] at hsum
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  change 0 ≤ (N : ℤ) * ell χ at hsum
  exact (not_lt_of_ge hsum) (mul_neg_of_pos_of_neg hN' hχ)

end Quiver.RepSpace.Reduction.SemiInvariantPrimePresentation
