/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.BoundaryMultiplicationPerturbation
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SeparatingCharacterMultiplication

/-! # Exact multiplication for every actual omitted prime -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] {b : Q → ℕ}

/-- Associated nonzero semi-invariants have the same weight on sincere support. -/
theorem weight_eq_of_associated_semiInvariants [Infinite k] (hb : ∀ v, 0 < b v)
    {p q : MvPolynomial (RepVar b) k} {ε η : Q → ℤ}
    (hp : p ∈ semiInvariants k b ε) (hp0 : p ≠ 0)
    (hq : q ∈ semiInvariants k b η) (hassoc : Associated p q) : ε = η := by
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hc0 : c ≠ 0 := hc.ne_zero
  have hm : p * (u : MvPolynomial (RepVar b) k) ∈
      semiInvariants k b (ε + (η - ε)) := by
    have heq : ε + (η - ε) = η := by abel
    rw [heq, hu]
    exact hq
  have hz := eq_zero_of_C_mem_semiInvariants hc0
    (huc ▸ semiInvariants_of_mul_mem hp hp0 hm) hb
  exact (sub_eq_zero.mp hz).symm

namespace SemiInvariantPrimePresentation

variable (F : SemiInvariantPrimePresentation (k := k) b)

/-- A prime divisor of a generator monomial divides one of its actual generators. -/
theorem associated_generator_of_dvd_monomial {p : MvPolynomial (RepVar b) k}
    (hp : Prime p) (a : Fin F.count → ℕ) (hd : p ∣ ∏ j, F.generator j ^ a j) :
    ∃ i : Fin F.count, Associated p (F.generator i) := by
  classical
  have hprod (s : Finset (Fin F.count)) :
      p ∣ ∏ j ∈ s, F.generator j ^ a j → ∃ i ∈ s, Associated p (F.generator i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using fun h ↦ (hp.not_dvd_one h).elim
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      intro h
      rcases hp.dvd_or_dvd h with hd | hd
      · exact ⟨j, Finset.mem_insert_self _ _,
          hp.associated_of_dvd (F.prime j) (hp.dvd_of_dvd_pow hd)⟩
      · obtain ⟨i, hi, hpi⟩ := ih hd
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
  obtain ⟨i, _, hi⟩ := hprod Finset.univ hd
  exact ⟨i, hi⟩

/-- Every omitted prime is on the finite generator list up to a scalar unit. -/
theorem associated_generator_of_boundary {p : MvPolynomial (RepVar b) k}
    (hp : Prime p) (χ : Q → ℤ)
    (heff : ∃ N : ℕ, 0 < N ∧ semiInvariants k b (N • χ) ≠ ⊥)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • χ), p ∣ s) :
    ∃ i : Fin F.count, Associated p (F.generator i) := by
  obtain ⟨N, hN, he⟩ := heff
  obtain ⟨a, ha⟩ := F.exists_exponents_of_effective he
  have hm := F.monomial_mem a
  rw [ha] at hm
  exact F.associated_generator_of_dvd_monomial hp a (hdiv N hN _ hm)

end SemiInvariantPrimePresentation

namespace EffectiveBoundaryCharacter

variable [Infinite k] {a : Q → ℕ} {F : SemiInvariantPrimePresentation (k := k) b}
variable (C : EffectiveBoundaryCharacter a b F)

/-- Exact multiplication uses the specified boundary polynomial itself, including its weight. -/
@[expose] def omitted_prime_mul_pow_equiv (hb : ∀ v, 0 < b v)
    {p : MvPolynomial (RepVar b) k} {ε : Q → ℤ}
    (hp : Prime p) (hpε : p ∈ semiInvariants k b ε)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • C.character), p ∣ s)
    (M n : ℕ) :
    semiInvariants k b (M • coordLeftEulerWeight a) ≃ₗ[k]
      semiInvariants k b (M • coordLeftEulerWeight a + n • ε) := by
  classical
  let H := F.associated_generator_of_boundary hp C.character C.effective hdiv
  let i := H.choose
  have hi := H.choose_spec
  have hε : ε = F.character i :=
    weight_eq_of_associated_semiInvariants hb hpε hp.ne_zero (F.homogeneous i) hi
  have hdivi (N : ℕ) (hN : 0 < N) (s : MvPolynomial (RepVar b) k)
      (hs : s ∈ semiInvariants k b (N • C.character)) : F.generator i ∣ s :=
    hi.dvd'.trans (hdiv N hN s hs)
  let J := F.exists_boundary_separator i C.character
    (F.primeConeFunctionals i) (F.mem_withoutPrime_iff i) C.effective hdivi
  let ell := J.choose
  have hell := J.choose_spec.1
  have hχ := J.choose_spec.2.1
  have hoff := J.choose_spec.2.2.1
  have hei := J.choose_spec.2.2.2
  have hσ : ell (coordLeftEulerWeight a) ≤ 0 := by
    by_contra hn
    exact (not_lt_of_ge hχ.le)
      (C.cone_signs ell (F.mem_coneFunctionals i hell) (lt_of_not_ge hn))
  exact semiInvariants_mul_pow_equiv_of_separator ell hpε hp.ne_zero hσ
    (by rwa [hε]) (fun η hη q hq ↦ hi.dvd.trans
      (F.dvd_of_negative_weight i ell hoff η hη q hq)) M n

/-- The chosen separator changes no polynomial: the map is literally multiplication by p^n. -/
@[simp] theorem omitted_prime_mul_pow_equiv_apply (hb : ∀ v, 0 < b v)
    {p : MvPolynomial (RepVar b) k} {ε : Q → ℤ}
    (hp : Prime p) (hpε : p ∈ semiInvariants k b ε)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ s ∈ semiInvariants k b (N • C.character), p ∣ s)
    (M n : ℕ) (q : semiInvariants k b (M • coordLeftEulerWeight a)) :
    (C.omitted_prime_mul_pow_equiv hb hp hpε hdiv M n q :
      MvPolynomial (RepVar b) k) = p ^ n * q := rfl

end EffectiveBoundaryCharacter

end Quiver.RepSpace.Reduction
