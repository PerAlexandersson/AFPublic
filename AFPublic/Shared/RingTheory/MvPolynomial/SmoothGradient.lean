/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # A nonzero partial derivative detects a nonzero cotangent class -/

public section

namespace MvPolynomial

/-- If a polynomial belongs to a prime and some partial derivative does
not, its localization does not belong to the squared maximal ideal. -/
theorem notMem_sq_local_of_pderiv {K σ : Type} [Field K]
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] {F : MvPolynomial σ K}
    (hF : F ∈ P) (i : σ) (hi : pderiv i F ∉ P) :
    algebraMap (MvPolynomial σ K) (Localization.AtPrime P) F ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ 2 := by
  let L := Localization.AtPrime P
  intro h
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L] at h
  obtain ⟨s, hs, hsF⟩ := h
  have hder {p : MvPolynomial σ K} (hp : p ∈ P ^ 2) : pderiv i p ∈ P := by
    rw [pow_two] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro u hu v hv
      rw [pderiv_mul]
      exact P.add_mem (P.mul_mem_left _ hv) (P.mul_mem_right _ hu)
    · intro u v hu hv
      rw [map_add]
      exact P.add_mem hu hv
  have H := hder hsF
  rw [pderiv_mul] at H
  have hp : s * pderiv i F ∈ P := by
    simpa only [add_sub_cancel_left] using P.sub_mem H (P.mul_mem_left (pderiv i s) hF)
  have hP : P.IsPrime := inferInstance
  exact hi ((hP.mem_or_mem hp).resolve_left (Ideal.mem_primeCompl_iff.mp hs))

end MvPolynomial
