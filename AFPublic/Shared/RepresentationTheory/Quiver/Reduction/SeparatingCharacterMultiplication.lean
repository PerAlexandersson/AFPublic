/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant

/-! # Exact multiplication from one separating character functional -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]
variable {b : Q → ℕ} {σ ε : Q → ℤ} {p : MvPolynomial (RepVar b) k}

/-- Successive division proves exact multiplication on every complete space.
Only one actual linear functional and its negative-weight divisibility are used. -/
theorem semiInvariants_eq_map_mul_pow_of_separator
    (ell : (Q → ℤ) →+ ℤ) (hp : p ∈ semiInvariants k b ε) (hp0 : p ≠ 0)
    (hσ : ell σ ≤ 0) (hε : ell ε < 0)
    (hdiv : ∀ η : Q → ℤ, ell η < 0 → ∀ q ∈ semiInvariants k b η, p ∣ q)
    (M n : ℕ) :
    semiInvariants k b (M • σ + n • ε) =
      (semiInvariants k b (M • σ)).map (LinearMap.mulLeft k (p ^ n)) := by
  have divide (n : ℕ) : ∀ q ∈ semiInvariants k b (M • σ + n • ε),
      ∃ t ∈ semiInvariants k b (M • σ), q = p ^ n * t := by
    induction n with
    | zero =>
      intro q hq
      exact ⟨q, by simpa only [zero_nsmul, add_zero] using hq, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      intro q hq
      have hneg : ell (M • σ + (n + 1) • ε) < 0 := by
        rw [map_add, map_nsmul, map_nsmul]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hM : (0 : ℤ) ≤ M := Int.natCast_nonneg M
        have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
        nlinarith
      obtain ⟨t, hqt⟩ := hdiv _ hneg q hq
      have ht : t ∈ semiInvariants k b (M • σ + n • ε) := by
        apply semiInvariants_of_mul_mem hp hp0
        have heq : ε + (M • σ + n • ε) = M • σ + (n + 1) • ε := by
          rw [add_nsmul, one_nsmul]
          abel
        rw [heq, ← hqt]
        exact hq
      obtain ⟨z, hz, htz⟩ := ih t ht
      refine ⟨z, hz, ?_⟩
      rw [hqt, htz, pow_succ]
      ring
  apply le_antisymm
  · intro q hq
    obtain ⟨t, ht, hqt⟩ := divide n q hq
    exact ⟨t, ht, hqt.symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    change p ^ n * t ∈ semiInvariants k b (M • σ + n • ε)
    simpa only [add_comm] using mul_mem_semiInvariants (pow_mem_semiInvariants hp n) ht

/-- The complete-space comparison is actual multiplication by the displayed prime power. -/
@[expose] def semiInvariants_mul_pow_equiv_of_separator
    (ell : (Q → ℤ) →+ ℤ) (hp : p ∈ semiInvariants k b ε) (hp0 : p ≠ 0)
    (hσ : ell σ ≤ 0) (hε : ell ε < 0)
    (hdiv : ∀ η : Q → ℤ, ell η < 0 → ∀ q ∈ semiInvariants k b η, p ∣ q)
    (M n : ℕ) :
    semiInvariants k b (M • σ) ≃ₗ[k] semiInvariants k b (M • σ + n • ε) := by
  let L := (LinearMap.mulLeft k (p ^ n)).domRestrict (semiInvariants k b (M • σ))
  have hi : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    exact mul_left_cancel₀ (pow_ne_zero n hp0) h
  exact (LinearEquiv.ofInjective L hi).trans (LinearEquiv.ofEq _ _
    ((LinearMap.range_domRestrict _ _).trans
      (semiInvariants_eq_map_mul_pow_of_separator ell hp hp0 hσ hε hdiv M n).symm))

/-- The complete-space equivalence acts by the specified polynomial multiplication. -/
@[simp] theorem semiInvariants_mul_pow_equiv_of_separator_apply
    (ell : (Q → ℤ) →+ ℤ) (hp : p ∈ semiInvariants k b ε) (hp0 : p ≠ 0)
    (hσ : ell σ ≤ 0) (hε : ell ε < 0)
    (hdiv : ∀ η : Q → ℤ, ell η < 0 → ∀ q ∈ semiInvariants k b η, p ∣ q)
    (M n : ℕ) (q : semiInvariants k b (M • σ)) :
    (semiInvariants_mul_pow_equiv_of_separator ell hp hp0 hσ hε hdiv M n q :
      MvPolynomial (RepVar b) k) = p ^ n * q := rfl

end Quiver.RepSpace.Reduction
