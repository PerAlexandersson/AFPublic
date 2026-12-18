/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SeparatingCharacterMultiplication
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant

/-! # Finite complete prime presentations supply the multiplication certificate -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- A finite generating presentation of the actual complete semi-invariant weight spaces. -/
structure SemiInvariantPrimePresentation (b : Q → ℕ) where
  count : ℕ
  generator : Fin count → MvPolynomial (RepVar b) k
  character : Fin count → Q → ℤ
  prime : ∀ i, Prime (generator i)
  nonassociated : ∀ i j, i ≠ j → ¬Associated (generator i) (generator j)
  homogeneous : ∀ i, generator i ∈ semiInvariants k b (character i)
  complete : ∀ η : Q → ℤ, semiInvariants k b η = Submodule.span k
    ((fun a : Fin count → ℕ ↦ ∏ i, generator i ^ a i) ''
      {a | ∑ i, a i • character i = η})

namespace SemiInvariantPrimePresentation

variable {b : Q → ℕ} (F : SemiInvariantPrimePresentation (k := k) b)

/-- A negative value of the separating functional forces the distinguished generator
into every monomial, hence into its complete homogeneous span. -/
theorem dvd_of_negative_weight (i : Fin F.count) (ell : (Q → ℤ) →+ ℤ)
    (hoff : ∀ j, j ≠ i → 0 ≤ ell (F.character j))
    (η : Q → ℤ) (hη : ell η < 0) (q : MvPolynomial (RepVar b) k)
    (hq : q ∈ semiInvariants k b η) : F.generator i ∣ q := by
  classical
  rw [F.complete] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, ha, rfl⟩ := hq
    have hi : a i ≠ 0 := by
      intro hz
      have hn : 0 ≤ ell (∑ j, a j • F.character j) := by
        rw [map_sum]
        apply Finset.sum_nonneg
        intro j _
        rw [map_nsmul]
        by_cases hj : j = i
        · subst j
          rw [hz, zero_nsmul]
        · exact nsmul_nonneg (hoff j hj) _
      rw [ha] at hn
      exact (not_lt_of_ge hn) hη
    exact (dvd_pow_self _ hi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  | zero => exact dvd_zero _
  | add x y _ _ hx hy => exact dvd_add hx hy
  | smul c q _ hq =>
    rw [MvPolynomial.smul_eq_C_mul]
    exact hq.mul_left _

/-- One finite separating certificate gives the full exact multiplication equivalence. -/
def mul_pow_equiv (i : Fin F.count) (ell : (Q → ℤ) →+ ℤ) (σ : Q → ℤ)
    (hoff : ∀ j, j ≠ i → 0 ≤ ell (F.character j))
    (hσ : ell σ ≤ 0) (hi : ell (F.character i) < 0) (M n : ℕ) :
    semiInvariants k b (M • σ) ≃ₗ[k]
      semiInvariants k b (M • σ + n • F.character i) :=
  semiInvariants_mul_pow_equiv_of_separator ell (F.homogeneous i) (F.prime i).ne_zero hσ hi
    (F.dvd_of_negative_weight i ell hoff) M n

end SemiInvariantPrimePresentation

end Quiver.RepSpace.Reduction
