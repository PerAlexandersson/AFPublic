/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.CurveTest
import AFPublic.Shared.RingTheory.Derivation.CurveNormalization
import AFPublic.Shared.RingTheory.Derivation.PoleDerivative
import AFPublic.Shared.RingTheory.Derivation.RationalDirection
import AFPublic.Shared.RingTheory.Derivation.RationalTest
import AFPublic.Shared.RingTheory.Derivation.ReducedFraction
import Mathlib.Tactic

/-! # A nonzero rational differential on a line has a pole on any finite cover -/

public section

namespace Derivation

open Polynomial IntermediateField

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

private theorem unit_of_coprime {S : Type} [CommRing S] [IsLocalRing S]
    {a b : S} (h : IsCoprime a b) (hb : ¬ IsUnit b) : IsUnit a := by
  obtain ⟨u, v, huv⟩ := h
  have he : IsUnit (u * a + v * b) := huv.symm ▸ isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add he with h₁ | h₂
  · exact (IsUnit.mul_iff.mp h₁).2
  · exact (hb (IsUnit.mul_iff.mp h₂).2).elim

private theorem pole_at_root {t : K} (ht : Transcendental k t)
    [FiniteDimensional (adjoin k ({t} : Set K)) K]
    {p q : k[X]} (hpq : IsCoprime p q) (hq : q ≠ 0) (hn : ¬ IsUnit q) :
    ∃ (S : Subalgebra k K) (_ : IsDiscreteValuationRing S) (_ : IsFractionRing S K)
      (D : Derivation ℤ K K) (π : S), CurvePlace S D π ∧ D t * (aeval t p / aeval t q) ∉ S := by
  obtain ⟨A, _, _, hA, x, hx, hnq⟩ := polynomial_normalization ht q hn
  have hq0 : aeval t q ≠ 0 := by
    simpa only [map_zero] using (transcendental_iff_injective.mp ht).ne hq
  have hqx : aeval x q ≠ 0 := fun he ↦ hq0 (by
    rw [← hx, ← show A.val x = x.val from rfl, aeval_algHom_apply, he, map_zero])
  obtain ⟨S, _, _, D, π, ha, h, hns⟩ := exists_curve_place A hA hqx hnq
  refine ⟨S, inferInstance, inferInstance, D, π, h, ?_⟩
  let y : S := ⟨x.val, ha x.property⟩
  have hy : S.val y = t := hx
  have hev (f : k[X]) : (aeval y f).val = aeval t f := by
    rw [← hy, aeval_algHom_apply]
    rfl
  have hqn : ¬ IsUnit (aeval y q) := by
    have he : aeval y q = (⟨(aeval x q).val, ha (aeval x q).property⟩ : S) := by
      apply Subtype.ext
      rw [hev, ← hx]
      exact aeval_algHom_apply A.val x q
    rwa [he]
  have hup := unit_of_coprime (hpq.map (aeval y).toRingHom) hqn
  have hpi : (aeval t p)⁻¹ ∈ S := by
    rw [← hev]
    exact Submonoid.inv_mem_of_isUnit hup
  have hp0 : aeval t p ≠ 0 := by
    rw [← hev]
    exact (hup.map S.val).ne_zero
  have hq' : aeval y q ≠ 0 := fun h0 ↦ hq0 ((hev q).symm.trans (congrArg Subtype.val h0))
  refine fun hm ↦ log_not_mem_of_pole S h.prime D h.unit h.integral hq' hqn ?_
  rw [hev, D.map_aeval_of_relative h.base]
  have hd : aeval t (derivative q) ∈ S := hev _ ▸ (aeval y (derivative q)).property
  convert S.mul_mem hd (S.mul_mem hm hpi) using 1
  field_simp

/-- A nonzero rational multiple of the coordinate differential fails the
integrality test at a finite place or above infinity. -/
theorem exists_rational_pole {t r : K} (ht : Transcendental k t)
    [FiniteDimensional (adjoin k ({t} : Set K)) K]
    (hr : r ∈ adjoin k ({t} : Set K)) (hr0 : r ≠ 0) :
    ∃ (S : Subalgebra k K) (_ : IsDiscreteValuationRing S) (_ : IsFractionRing S K)
      (D : Derivation ℤ K K) (π : S), CurvePlace S D π ∧ D t * r ∉ S := by
  rcases reduced_fraction ht hr with ⟨p, hp⟩ | ⟨p, q, hpq, hq, hn, he⟩
  · have hinv : Transcendental k t⁻¹ := fun h ↦ ht (IsAlgebraic.inv_iff.mp h)
    have had : adjoin k ({t⁻¹} : Set K) = adjoin k {t} :=
      le_antisymm (adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k t)))
        (adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
    let _ : FiniteDimensional (adjoin k ({t⁻¹} : Set K)) K := had.symm ▸ inferInstance
    obtain ⟨A, _, _, hA, x, hx, hn⟩ := curve_normalization hinv
    have hx0 : x ≠ 0 := fun h ↦ hinv.ne_zero (hx.symm.trans (congrArg Subtype.val h))
    obtain ⟨S, _, _, D, π, ha, h, hns⟩ := exists_curve_place A hA hx0 hn
    refine ⟨S, inferInstance, inferInstance, D, π, h, ?_⟩
    let y : S := ⟨x.val, ha x.property⟩
    have hy : y.val = t⁻¹ := hx
    have hy0 : y ≠ 0 := fun h ↦ hinv.ne_zero (hy.symm.trans (congrArg Subtype.val h))
    have hm : t⁻¹ ∈ S := hy ▸ y.property
    have hu : ¬ IsUnit (⟨t⁻¹, hm⟩ : S) := by
      rwa [show (⟨t⁻¹, hm⟩ : S) = y from Subtype.ext hy.symm]
    have hi : r⁻¹ ∈ S := hp.symm ▸ inv_aeval_mem_of_pole S ht.ne_zero hm hu p
    have hD := not_mem_of_pole S h.prime D h.unit h.integral hy0 hns
    rw [hy, inv_inv] at hD
    intro hint
    exact hD (by simpa only [mul_assoc, mul_inv_cancel₀ hr0, mul_one] using S.mul_mem hint hi)
  · rw [he]
    exact pole_at_root ht hpq hq hn

end Derivation
