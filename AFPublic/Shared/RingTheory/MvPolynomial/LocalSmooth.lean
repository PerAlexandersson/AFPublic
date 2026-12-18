/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.SmoothGradient
public import AFPublic.Shared.RingTheory.PrincipalNormal
public import Mathlib.RingTheory.Ideal.Height
import AFPublic.Shared.RingTheory.DivisorDimension
import AFPublic.Shared.RingTheory.SmoothParameters
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic

/-!
# Integral elements at a smooth divisor prime

In the smooth case of `local-lemma-4`, the equation of the divisor
extends to a pair of local parameters. Its quotient is principal.
-/

public section

namespace MvPolynomial

open IsLocalRing

/-- At a prime of height at most two with nonzero gradient, the local
domain of the divisor already contains each integral element. -/
theorem local_smooth_integral {σ K R L : Type} [Finite σ] [Field K]
    [CommRing R] [IsDomain R] [IsLocalRing R] [Field L] [Algebra R L] [IsFractionRing R L]
    {P : Ideal (MvPolynomial σ K)} [P.IsPrime] (hh : P.height ≤ 2)
    {F : MvPolynomial σ K} (hne : F ≠ 0) (hF : F ∈ P) (i : σ) (hi : pderiv i F ∉ P)
    (π : Localization.AtPrime P →+* R) (hπ : Function.Surjective π)
    (hk : RingHom.ker π =
      Ideal.span {algebraMap (MvPolynomial σ K) (Localization.AtPrime P) F})
    {v : L} (hv : IsIntegral R v) : v ∈ (algebraMap R L).range := by
  let S := Localization.AtPrime P
  let φ := algebraMap (MvPolynomial σ K) S
  have hd : Module.finrank (ResidueField S) (CotangentSpace S) ≤ 2 := by
    have he := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp
      (inferInstance : IsRegularLocalRing S)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S] at he
    have hu := WithBot.coe_le_coe.mpr hh
    rw [← he] at hu
    exact_mod_cast hu
  have hd' : ringKrullDim S ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P S]
    have h := WithBot.coe_le_coe.mpr hh
    simpa only [← one_add_one_eq_two, WithBot.coe_add, WithBot.coe_one] using h
  have hne' : φ F ≠ 0 := (map_ne_zero_iff φ
    (IsLocalization.injective S P.primeCompl_le_nonZeroDivisors)).mpr hne
  have hm := IsLocalization.AtPrime.map_eq_maximalIdeal P S
  have hf : φ F ∈ maximalIdeal S := hm ▸ Ideal.mem_map_of_mem φ hF
  have hz : π (φ F) = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (by simp [φ, S]))
  obtain ⟨b, hb⟩ := exists_pair_of_notMem_sq hf (notMem_sq_local_of_pderiv P hF i hi) hd
  refine mem_range_of_integral_of_principal
    (π.ringKrullDim_le_one_of_divisor hπ hd' hne' hz) (a := π b) ?_ hv
  rw [← map_maximalIdeal_of_surjective π hπ, hb, Ideal.map_span,
    Set.image_insert_eq, Set.image_singleton, hz]
  simp

end MvPolynomial
