/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Valuation rings centered on prime divisors -/

public section

namespace MvPolynomial

/-- A polynomial ring embedded in a field admits a valuation subring of that field
whose residue map vanishes on exactly the multiples of a prescribed irreducible. -/
theorem exists_prime_valuation {k N σ : Type} [Field k] [Field N]
    (D : MvPolynomial σ k) (hd : Irreducible D) (x : MvPolynomial σ k →+* N)
    (hx : Function.Injective x) :
    ∃ (A : Subring N) (K : Type) (_ : Field K) (r : A →+* K) (p : MvPolynomial σ k →+* A),
      (∀ a b : A, a ∣ b ∨ b ∣ a) ∧ (∀ a, r a ≠ 0 → IsUnit a) ∧
      (∀ z : N, z ∈ A ∨ z⁻¹ ∈ A) ∧ (∀ u, (p u : N) = x u) ∧
      (∀ u, r (p u) = 0 ↔ D ∣ u) := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span {D}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hd.ne_zero).mpr hd.prime
  let S := Localization.AtPrime I
  have hxunit (y : I.primeCompl) : IsUnit (x y) := by
    refine isUnit_iff_ne_zero.mpr fun hy ↦ ?_
    have hz : (y : MvPolynomial σ k) = 0 := hx (hy.trans (map_zero x).symm)
    exact (Ideal.mem_primeCompl_iff.mp y.2) (hz.symm ▸ I.zero_mem)
  let xS : S →+* N := IsLocalization.lift (M := I.primeCompl) hxunit
  obtain ⟨V, h, hV⟩ := IsLocalRing.exists_factor_valuationRing xS
  let fV : S →+* V.toSubring := xS.codRestrict _ h
  let _ : IsLocalHom fV := hV
  let _ : IsLocalRing V.toSubring := V.isLocalRing
  let p := fV.comp (algebraMap (MvPolynomial σ k) S)
  refine ⟨V.toSubring, IsLocalRing.ResidueField V.toSubring, inferInstance,
    IsLocalRing.residue V.toSubring, p, ?_, ?_, V.mem_or_inv_mem, ?_, ?_⟩
  · intro a b
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (A := V) a b
    · exact Or.inl ⟨c, hc.symm⟩
    · exact Or.inr ⟨c, hc.symm⟩
  · intro a ha
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha
  · intro u
    change xS (algebraMap _ S u) = x u
    exact IsLocalization.lift_eq hxunit u
  · intro u
    change IsLocalRing.residue _ (fV (algebraMap _ S u)) = 0 ↔ D ∣ u
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff S I,
      Ideal.mem_primeCompl_iff, Classical.not_not]
    exact Ideal.mem_span_singleton

end MvPolynomial
