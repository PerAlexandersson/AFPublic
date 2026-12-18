/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Algebra.Field.Defs

/-! # Shears of an alternating map -/

public section

namespace AlternatingMap

/-- Subtracting multiples of one entry from the other entries preserves an alternating map. -/
theorem shear_eq {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [Finite I]
    (ω : V [⋀^I]→ₗ[K] K) (Y : I → V) (i : I) (c : I → K) (hc : c i = 0) :
    ω (fun j ↦ Y j - c j • Y i) = ω Y := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let Z (s : Finset I) (j : I) := if j ∈ s then Y j - c j • Y i else Y j
  have hZi (s : Finset I) : Z s i = Y i := by simp [Z, hc]
  have h (s : Finset I) : ω (Z s) = ω Y := by
    induction s using Finset.induction_on with
    | empty => simp [Z]
    | @insert j s hj ih =>
      have hz : Z (insert j s) = Function.update (Z s) j (Z s j - c j • Z s i) := by
        funext k
        by_cases hkj : k = j
        · subst k
          rw [Function.update_self, hZi]
          simp [Z, hj]
        · simp [Z, hkj]
      by_cases hji : j = i
      · subst j
        rwa [hz, hc, zero_smul, sub_zero, Function.update_eq_self]
      · rw [hz, map_update_sub, map_update_smul, ω.map_update_self _ hji,
          smul_zero, sub_zero, Function.update_eq_self]
        exact ih
  simpa [Z] using h Finset.univ

end AlternatingMap
