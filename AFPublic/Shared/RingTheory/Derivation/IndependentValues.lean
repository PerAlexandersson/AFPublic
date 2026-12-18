/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Algebraic independence from spanning derivation values

Derivations that kill the coefficient field differentiate any relation among the coordinates.
If the derivation values span the whole coordinate space, every partial derivative of a
relation is again a relation. Induction on degree then proves algebraic independence.
-/

public section

namespace Derivation

open MvPolynomial

variable {k K L δ ι : Type*} [Field k] [Field K] [CharZero K] [Field L]
  [Algebra k L] [Algebra K L] [Finite ι]

/-- Spanning values of derivations that kill the coefficients certify algebraic independence
of the coordinates over the coefficient field. -/
theorem algebraicIndependent_of_span_values (D : δ → Derivation k L L) (x : ι → L)
    (hfix : ∀ t c, D t (algebraMap K L c) = 0)
    (hspan : ∀ v : ι → L, v ∈ Submodule.span L (Set.range fun t i ↦ D t (x i))) :
    AlgebraicIndependent K x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hchain (t : δ) (p : MvPolynomial ι K) :
      D t (aeval x p) = ∑ i, aeval x (pderiv i p) * D t (x i) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [hfix t c]
    | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      simp [Derivation.leibniz, hp, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_comm, mul_left_comm, Pi.single_apply, apply_ite, add_comm]
  have hderiv (p : MvPolynomial ι K) (hp : aeval x p = 0) (i : ι) :
      aeval x (pderiv i p) = 0 := by
    let T := dotProductEquiv L ι (fun j ↦ aeval x (pderiv j p))
    have hker : Submodule.span L (Set.range fun t j ↦ D t (x j)) ≤ LinearMap.ker T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      change (∑ j, aeval x (pderiv j p) * D t (x j)) = 0
      rw [← hchain, hp, map_zero]
    have hi := hker (hspan (Pi.single i (1 : L)))
    change dotProduct (fun j ↦ aeval x (pderiv j p)) (Pi.single i 1) = 0 at hi
    simpa only [dotProduct_single_one] using hi
  apply algebraicIndependent_iff.mpr
  have hzero : ∀ n (p : MvPolynomial ι K), p.totalDegree = n → aeval x p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hdeg hp
      have hC : p = C (p.coeff 0) := by
        by_cases hn : n = 0
        · exact totalDegree_eq_zero_iff_eq_C.mp (hdeg.trans hn)
        · apply eq_C_of_forall_pderiv_eq_zero
          intro i
          have hle := totalDegree_pderiv_le i p
          exact ih _ (by lia) _ rfl (hderiv p hp i)
      rw [hC, aeval_C] at hp
      have hc : p.coeff 0 = 0 := (algebraMap K L).injective <| by
        simpa only [map_zero] using hp
      rw [hC, hc, map_zero]
  exact fun p ↦ hzero p.totalDegree p rfl

end Derivation
