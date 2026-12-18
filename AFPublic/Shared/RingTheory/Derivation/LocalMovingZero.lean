/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import AFPublic.Shared.LinearAlgebra.FactorThrough
import AFPublic.Shared.RingTheory.Derivation.StableIdeal
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel

/-! # Detecting the motion of a zero by stability of a principal ideal -/

public section

namespace Derivation

/-- If `π` vanishes on the zero locus of `f`, the variation of `f` modulo
multiples of `f` determines the velocity of `π` at a zero. See `lem:zeros`. -/
theorem moving_zero_of_mem_radical {K A : Type} [Field K] [CharZero K] [CommRing A]
    [Algebra K A] (ρ : A →ₐ[K] K) (π f : A) (hf : ρ f = 0)
    (hπ : π ∈ (Ideal.span {f}).radical) :
    ∃ q : A →ₗ[K] K, q f = 0 ∧
      ∀ (D : Derivation ℤ A A) (r : A), q (D f + r * f) = -ρ (D π) := by
  let : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  let L : (Derivation ℤ A A × A) →ₗ[K] A :=
    { toFun := fun p ↦ p.1 f + p.2 * f
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_apply, add_mul]; abel
      map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, smul_apply,
        RingHom.id_apply, smul_add, smul_mul_assoc] }
  let v : (Derivation ℤ A A × A) →ₗ[K] K :=
    { toFun := fun p ↦ -ρ (p.1 π)
      map_add' := by intros; simp [add_comm]
      map_smul' := by intros; simp }
  have h : LinearMap.ker L ≤ LinearMap.ker v := by
    rintro ⟨D, r⟩ hr
    change D f + r * f = 0 at hr
    have hs : ∀ a ∈ Ideal.span {f}, D a ∈ Ideal.span {f} := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [D.leibniz, eq_neg_of_add_eq_zero_left hr, smul_eq_mul, smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr (dvd_add (dvd_mul_right _ _)
        (dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_left _ _)) _))
    obtain ⟨n, hn⟩ := D.radical_stable_of_ratAlgebra _ hs π hπ
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hn
    have hz : (ρ (D π)) ^ n = 0 := by rw [← map_pow, hb, map_mul, hf, zero_mul]
    exact neg_eq_zero.mpr (eq_zero_of_pow_eq_zero hz)
  obtain ⟨q, hq⟩ := LinearMap.exists_comp_of_ker_le L v h
  refine ⟨q, ?_, fun D r ↦ LinearMap.congr_fun hq (D, r)⟩
  have he : q (0 + 1 * f) = -ρ 0 := LinearMap.congr_fun hq (0, 1)
  simpa using he

/-- In a discrete valuation ring, a nonzero section divides a power of the uniformizer.
The same test therefore detects motion at zeros of any multiplicity. -/
theorem local_moving_zero {K A : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra K A] (ρ : A →ₐ[K] K) (π : A) (hp : Irreducible π)
    (hπ : ρ π = 0) (f : A) (hf : f ≠ 0) (h0 : ρ f = 0) :
    ∃ q : A →ₗ[K] K, q f = 0 ∧
      ∀ (D : Derivation ℤ A A) (r : A), q (D f + r * f) = -ρ (D π) := by
  -- Keep the original residue hypothesis for compatibility. It now follows from radical membership.
  have _ := hπ
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf hp
  apply moving_zero_of_mem_radical ρ π f h0
  refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
  rw [hu]
  exact ⟨↑u⁻¹, by rw [mul_right_comm, Units.mul_inv, one_mul]⟩

end Derivation
