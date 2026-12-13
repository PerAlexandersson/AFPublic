/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic

/-! # Factorial normalization of a polynomial in a finite alphabet -/

@[expose] public section

namespace MvPolynomial

/-- Divide each coefficient by the product of the factorials of the monomial exponents. -/
noncomputable def factorialNormalize {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ :=
  .ofCoeff (Finsupp.onFinset p.support (fun α => p.coeff α / ∏ i, ((α i).factorial : ℝ))
    (fun α h => Finsupp.mem_support_iff.mpr (fun ha => h (by simp [ha]))))

@[simp] theorem coeff_factorialNormalize {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (α : ι →₀ ℕ) :
    (factorialNormalize p).coeff α = p.coeff α / ∏ i, ((α i).factorial : ℝ) := by
  rfl

end MvPolynomial
