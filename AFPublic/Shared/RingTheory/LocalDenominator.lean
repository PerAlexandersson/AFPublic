/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # Denominators in local domains of dimension at most one -/

public section

namespace IsLocalRing

/-- In a local domain of dimension at most one, a power of any element
of the maximal ideal is divisible by any fixed nonzero denominator. -/
theorem exists_pow_dvd_of_dim_le_one {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hd : ringKrullDim R ≤ 1) {a d : R} (ha : a ∈ maximalIdeal R) (hne : d ≠ 0) :
    ∃ n : ℕ, d ∣ a ^ n := by
  let : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simpa only [Nat.cast_one] using hd)
  have hr : a ∈ (Ideal.span ({d} : Set R)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hle, hprime⟩
    have hdP : d ∈ P := hle (Ideal.mem_span_singleton_self d)
    have hbot : P ≠ ⊥ := by
      intro he
      rw [he, Ideal.mem_bot] at hdP
      exact hne hdP
    rw [eq_maximalIdeal (hprime.isMaximal_of_ne_bot hbot)]
    exact ha
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

end IsLocalRing
