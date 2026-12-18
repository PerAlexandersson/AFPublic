/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Field.Basic

/-! # The ring at a prime of the affine quotient -/

public section

namespace RingHom

/-- Identify a ring described by clearing one denominator with the
localization of a chosen affine image inside its function field. -/
theorem affine_localization {K F A : Type} [Field K] [Field F] [Algebra K F] [CommRing A]
    {R : Subalgebra K F} (π : A →+* R) (hs : Function.Surjective π)
    (P : Ideal A) [P.IsPrime] (hp : RingHom.ker π ≤ P)
    (S : Subring F) (hS : ∀ x : F, x ∈ S ↔ ∃ u ∉ P, ∃ y, (π u : F) * x = π y) :
    ∃ (q : Ideal R) (_ : q.IsPrime) (_ : Algebra R S), q.comap π = P ∧
      IsScalarTower R S F ∧ IsLocalization.AtPrime S q := by
  let q := P.map π
  let : q.IsPrime := Ideal.map_isPrime_of_surjective hs hp
  have he : q.comap π = P := (Ideal.comap_map_of_surjective π hs P).trans (sup_eq_left.mpr hp)
  have hc : R.toSubring ≤ S := by
    intro x hx
    obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
    refine (hS x).mpr ⟨1, Ideal.one_notMem P, y, ?_⟩
    rw [map_one, hy, Subalgebra.coe_one, one_mul]
  let : Algebra R S := (Subring.inclusion hc).toAlgebra
  refine ⟨q, inferInstance, inferInstance, he, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl, ?_⟩
  apply (isLocalization_iff q.primeCompl S).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro d
    obtain ⟨u, hu⟩ := hs d
    have hn : u ∉ P := by rw [← he, Ideal.mem_comap, hu]; exact d.property
    have hd : ((d : R) : F) ≠ 0 := fun h ↦
      d.property ((show (d : R) = 0 from Subtype.ext h).symm ▸ q.zero_mem)
    have hi : ((d : R) : F)⁻¹ ∈ S := by
      refine (hS _).mpr ⟨u, hn, 1, ?_⟩
      rw [hu, mul_inv_cancel₀ hd, map_one, Subalgebra.coe_one]
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : S) (Subtype.ext (mul_inv_cancel₀ hd))
  · intro z
    obtain ⟨u, hu, y, hy⟩ := (hS _).mp z.property
    have hd : π u ∉ q := fun h ↦ hu (he ▸ (show u ∈ q.comap π from h))
    exact ⟨(π y, ⟨π u, hd⟩), Subtype.ext ((mul_comm (z : F) (π u)).trans hy)⟩
  · intro x y h
    have heq : x = y := Subtype.ext (congrArg (fun z : S ↦ (z : F)) h)
    exact ⟨1, by rw [heq]⟩

end RingHom
