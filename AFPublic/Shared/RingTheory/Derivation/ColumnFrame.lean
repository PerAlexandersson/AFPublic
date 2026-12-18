/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import AFPublic.Shared.RingTheory.Derivation.FrameOverlap
import Mathlib.Algebra.BigOperators.Field
import AFPublic.Shared.RingTheory.DualGenerators

/-! # Dual generators of fractional column ideals -/

public section

namespace Derivation.LineFrame

/-- A nonzero column over the fraction field of a Dedekind domain admits
dual generators with integral pairings. -/
theorem exists_column_dual {E : Type} [Field E] (S : Subring E) [IsDedekindDomain S]
    (hf : ∀ x : E, ∃ d ∈ S, d ≠ 0 ∧ d * x ∈ S) {n : ℕ} (w : Fin n → E)
    (hw : ∃ i, w i ≠ 0) :
    ∃ z : Fin n → E, (∑ i, w i * z i) = 1 ∧ ∀ i j, z i * w j ∈ S := by
  obtain ⟨d, _, hd, _, hdw⟩ := clear_family S S ⊤ le_rfl w fun i ↦ by
    obtain ⟨e, he, he₀, hew⟩ := hf (w i)
    exact ⟨e, he, he₀, Subring.mem_top _, hew⟩
  let x (i : Fin n) : S := ⟨d * w i, hdw i⟩
  have hx : ∃ i, x i ≠ 0 := by
    obtain ⟨i, hi⟩ := hw
    exact ⟨i, fun h ↦ mul_ne_zero hd hi (congrArg Subtype.val h)⟩
  obtain ⟨r, z, hr, hsum, hdiv⟩ := Ideal.exists_dual_generators x hx
  have hr' : (r : E) ≠ 0 := fun h ↦ hr (Subtype.ext h)
  let Z (i : Fin n) : E := d * (z i : E) / (r : E)
  refine ⟨Z, ?_, ?_⟩
  · have hs : (∑ i, (x i : E) * (z i : E)) = (r : E) := by
      simpa only [map_sum, map_mul, Subring.subtype_apply] using congrArg S.subtype hsum
    calc
      (∑ i, w i * Z i) = (∑ i, (x i : E) * (z i : E)) / (r : E) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change w i * (d * (z i : E) / (r : E)) = (d * w i * (z i : E)) / (r : E)
        rw [← mul_div_assoc, ← mul_assoc (w i) d, mul_comm (w i) d]
      _ = 1 := by rw [hs, div_self hr']
  · intro i j
    obtain ⟨u, hu⟩ := hdiv i j
    have hu' : (z i : E) * (d * w j) = (r : E) * (u : E) := congrArg Subtype.val hu
    have he : Z i * w j = (u : E) := by
      change d * (z i : E) / (r : E) * w j = (u : E)
      rw [div_mul_eq_mul_div, mul_comm d (z i : E), mul_assoc (z i : E) d,
        hu', mul_div_cancel_left₀ _ hr']
    rw [he]
    exact u.property

end Derivation.LineFrame
