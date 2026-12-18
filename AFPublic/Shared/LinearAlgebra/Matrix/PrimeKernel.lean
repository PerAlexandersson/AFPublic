/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
import AFPublic.Shared.LinearAlgebra.Matrix.CofactorRankDrop
import AFPublic.Shared.RingTheory.MvPolynomial.PrimeGenericPoint
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Polynomial kernel vectors modulo an irreducible factor

A common irreducible divisor of the signed maximal minors gives a kernel
vector over the function field of the hypersurface. Clearing denominators
and lifting through the quotient gives a polynomial witness.
-/

public section

namespace Matrix

open MvPolynomial

variable {k σ : Type} [Field k] {n : ℕ}

/-- A common irreducible divisor of the signed maximal minors gives a
polynomial vector in the kernel modulo that divisor with a nonzero residue. -/
theorem exists_polynomial_kernel_mod_prime (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k))
    {p : MvPolynomial σ k} (hp : Irreducible p) (hd : ∀ i, p ∣ signedMaximalMinor M i) :
    ∃ (x : Fin n → MvPolynomial σ k) (y : Fin (n + 1) → MvPolynomial σ k),
      (∃ i, ¬ p ∣ x i) ∧ ∀ i, M.mulVec x i = p * y i := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span {p}
  let _ : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hp.prime
  let φ := primeGenericPointHom I
  have hφ (a : MvPolynomial σ k) : φ a = 0 ↔ p ∣ a :=
    (primeGenericPoint_eq_zero_iff I a).trans Ideal.mem_span_singleton
  obtain ⟨z, hz, hMz⟩ :=
    exists_kernel_of_dvd_signedMaximalMinor φ M ((hφ p).2 dvd_rfl) hd
  let Q := MvPolynomial σ k ⧸ I
  let K := PrimeFunctionField I
  obtain ⟨d, hdenom⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors Q) z
  have hlift (j : Fin n) : ∃ a : MvPolynomial σ k, φ a = (d : Q) • z j := by
    obtain ⟨q, hq⟩ := hdenom j
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) q
    refine ⟨a, ?_⟩
    change algebraMap Q K (Ideal.Quotient.mk I a) = _
    exact (congrArg (algebraMap Q K) ha).trans hq
  choose x hx using hlift
  have hcomp : φ ∘ x = (d : Q) • z := funext hx
  have hdiv (i : Fin (n + 1)) : p ∣ M.mulVec x i := by
    apply (hφ _).mp
    simp only [RingHom.map_mulVec, hcomp, mulVec_smul, hMz, smul_zero, Pi.zero_apply]
  choose y hy using hdiv
  refine ⟨x, y, ?_, hy⟩
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    simpa only [Pi.zero_apply] using Function.ne_iff.mp hz
  have hd0 : algebraMap Q K (d : Q) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  refine ⟨j, fun hpj ↦ ?_⟩
  apply mul_ne_zero hd0 hj
  rw [← Algebra.smul_def, ← hx j]
  exact (hφ _).mpr hpj

end Matrix
