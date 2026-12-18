/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Integral

/-! # The height of the tested branches of a divisor -/

public section

namespace RingHom

/-- A prime of height at most two drops to height at most one on a
proper integral quotient. -/
theorem divisor_height {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    (π : R →+* A) (hs : Function.Surjective π) {f : R} (hf : f ≠ 0) (hz : π f = 0)
    (q : Ideal A) [q.IsPrime] (hq : (q.comap π).height ≤ 2) : q.height ≤ 1 := by
  have hlt {I J : Ideal A} (h : I < J) : I.comap π < J.comap π := by
    refine lt_of_le_not_ge (Ideal.comap_mono h.le) fun he ↦ h.not_ge ?_
    intro z hz
    obtain ⟨x, rfl⟩ := hs z
    exact he (show x ∈ J.comap π from hz)
  have hk : (⊥ : Ideal R) < (⊥ : Ideal A).comap π := by
    refine lt_of_le_not_ge bot_le fun h ↦ hf ?_
    exact Ideal.mem_bot.mp (h (show f ∈ (⊥ : Ideal A).comap π from Ideal.mem_bot.mpr hz))
  have h₀ : 1 ≤ ((⊥ : Ideal A).comap π).height :=
    Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hk.ne')
  refine (Ideal.height_le_iff (n := 1)).mpr fun p hp hpq ↦ ?_
  have h₁ := (Ideal.height_add_one_le_of_lt_of_isPrime (hlt hpq)).trans hq
  have h₂ : (p.comap π).height ≤ 1 :=
    (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
  have he : p = ⊥ := by
    by_contra hn
    have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime (hlt (bot_lt_iff_ne_bot.mpr hn))
    have h₄ : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left h₀ 1).trans (h₃.trans h₂)
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) h₄
  rw [Ideal.height_eq_zero_iff_eq_bot.mpr he, Nat.cast_one]
  exact zero_lt_one

/-- Normalization cannot increase the height of a prime over a divisor. -/
theorem branch_height {R A D : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (π : R →+* A) (hs : Function.Surjective π) {f : R} (hf : f ≠ 0) (hz : π f = 0)
    (m : Ideal D) [m.IsPrime] (hm : ((m.under A).comap π).height ≤ 2) : m.height ≤ 1 :=
  (Ideal.height_le_height_under_of_isIntegral (R := A) m).trans
    (π.divisor_height hs hf hz _ hm)

end RingHom
