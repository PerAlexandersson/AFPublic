/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Dimension bounds on a divisor -/

public section

namespace RingHom

/-- In a domain of dimension at most two, a quotient killing a nonzero element
has dimension at most one. -/
theorem ringKrullDim_le_one_of_divisor {S R : Type} [CommRing S] [IsDomain S] [CommRing R]
    (π : S →+* R) (hs : Function.Surjective π) (hd : ringKrullDim S ≤ 2)
    {f : S} (hf : f ≠ 0) (hz : π f = 0) : ringKrullDim R ≤ 1 := by
  have hle := (ringKrullDim_succ_le_of_surjective π hs
    (mem_nonZeroDivisors_of_ne_zero hf) hz).trans hd
  cases he : ringKrullDim R using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    have h' : (d : WithBot ℕ∞) + 1 ≤ 1 + 1 := by
      rw [← he, one_add_one_eq_two]
      exact hle
    have hd' : d + 1 ≤ (1 : ℕ∞) + 1 := by
      apply WithBot.coe_le_coe.mp
      simpa only [WithBot.coe_add, WithBot.coe_one] using h'
    exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hd')

end RingHom
