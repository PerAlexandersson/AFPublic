/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Reciprocals of polynomial values at a pole -/

public section

namespace Derivation

open IsLocalRing Polynomial

/-- At a pole of the variable, reciprocals of polynomial values belong to the local ring. -/
theorem inv_aeval_mem_of_pole {k K : Type} [Field k] [Field K] [Algebra k K]
    (S : Subalgebra k K) [IsDiscreteValuationRing S] {t : K} (ht : t ≠ 0)
    (hm : t⁻¹ ∈ S) (hn : ¬ IsUnit (⟨t⁻¹, hm⟩ : S)) (p : Polynomial k) :
    (aeval t p)⁻¹ ∈ S := by
  by_cases hp : p = 0
  · rw [hp, map_zero, inv_zero]
    exact S.zero_mem
  let u : S := ⟨t⁻¹, hm⟩
  let b : S := aeval u p.reverse
  let r : S →ₐ[k] ResidueField S := IsScalarTower.toAlgHom k S (ResidueField S)
  have hu : r u = 0 := by
    change residue S u = 0
    by_contra h
    exact hn ((residue_ne_zero_iff_isUnit u).mp h)
  have hb : IsUnit b := by
    apply (residue_ne_zero_iff_isUnit b).mp
    change r (aeval u p.reverse) ≠ 0
    rw [← aeval_algHom_apply, hu, ← coeff_zero_eq_aeval_zero', coeff_zero_reverse]
    simpa only [map_zero] using
      (algebraMap k (ResidueField S)).injective.ne (leadingCoeff_ne_zero.mpr hp)
  let _ : Invertible t := invertibleOfNonzero ht
  have hrev : (b : K) * t ^ p.natDegree = aeval t p := by
    rw [show (b : K) = aeval t⁻¹ p.reverse from aeval_subalgebra_coe _ S u]
    simpa only [aeval_def, invOf_eq_inv] using eval₂_reverse_mul_pow (algebraMap k K) t p
  rw [← hrev, mul_inv_rev, ← inv_pow]
  exact S.mul_mem (S.pow_mem hm _) (Submonoid.inv_mem_of_isUnit hb)

end Derivation
