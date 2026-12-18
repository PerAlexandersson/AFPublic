/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! # Square descent at a quadratic node -/

public section

namespace Ideal

/-- At a quadratic node with nonzero discriminant modulo the node ideal, an element
of that ideal whose square belongs to `a² I` belongs to `a I`. -/
theorem node_square_descent {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R) [I.IsPrime] {a b c d : R} (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ 0)
    (hgen : ∀ x ∈ I, ∃ u v : R, x = a * u + b * v)
    (hind : ∀ u v : R, a * u + b * v ∈ I ^ 2 → u ∈ I ∧ v ∈ I)
    (heq : b ^ 2 = c * a ^ 2 + d * a * b) (hdisc : d ^ 2 + 4 * c ∉ I)
    {y w : R} (hy : y ∈ I) (hw : w ∈ I) (hs : y ^ 2 = a ^ 2 * w) :
    ∃ t ∈ I, y = a * t := by
  obtain ⟨u, v, huv⟩ := hgen y hy
  have he : a * (a * (u ^ 2 + c * v ^ 2) + b * (2 * u * v + d * v ^ 2)) =
      a * (a * w) := by
    calc
      _ = (a * u) ^ 2 + 2 * (a * u) * (b * v) + (c * a ^ 2 + d * a * b) * v ^ 2 := by ring
      _ = (a * u + b * v) ^ 2 := by rw [← heq]; ring
      _ = a * (a * w) := by rw [← huv, hs]; ring
  obtain ⟨huv₁, huv₂⟩ := hind (u ^ 2 + c * v ^ 2) (2 * u * v + d * v ^ 2) (by
    rw [mul_left_cancel₀ hne he, pow_two]
    exact Ideal.mul_mem_mul ha hw)
  have hprod : (d ^ 2 + 4 * c) * v ^ 4 ∈ I := by
    rw [show (d ^ 2 + 4 * c) * v ^ 4 = 4 * v ^ 2 * (u ^ 2 + c * v ^ 2) +
      (d * v ^ 2 - 2 * u * v) * (2 * u * v + d * v ^ 2) by ring]
    exact I.add_mem (I.mul_mem_left _ huv₁) (I.mul_mem_left _ huv₂)
  have hv : v ∈ I := ‹I.IsPrime›.mem_of_pow_mem 4
    ((‹I.IsPrime›.mem_or_mem hprod).resolve_left hdisc)
  have hcv : c * v ^ 2 ∈ I := I.mul_mem_left c (I.pow_mem_of_mem hv 2 (by decide))
  have hu : u ∈ I := ‹I.IsPrime›.mem_of_pow_mem 2 (by
    simpa only [add_sub_cancel_right] using I.sub_mem huv₁ hcv)
  obtain ⟨r, s, hvs⟩ := hgen v hv
  refine ⟨u + b * r + (c * a + d * b) * s, ?_, ?_⟩
  · exact I.add_mem (I.add_mem hu (I.mul_mem_right r hb))
      (I.mul_mem_right s (I.add_mem (I.mul_mem_left c ha) (I.mul_mem_left d hb)))
  calc
    y = a * u + b * v := huv
    _ = a * u + b * (a * r + b * s) := by rw [hvs]
    _ = a * u + a * (b * r) + b ^ 2 * s := by ring
    _ = a * (u + b * r + (c * a + d * b) * s) := by rw [heq]; ring

end Ideal
