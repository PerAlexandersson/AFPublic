/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Transporting a presentation of a line along a field embedding -/

public section

namespace Derivation.LineFrame

variable {K E D : Type} [Field K] [Field E] [Field D] [Algebra K E] [Algebra K D]
  {A B : LineFrame E}

/-- Map both lists without changing the indexing. -/
@[expose] def map (A : LineFrame E) (η : E →ₐ[K] D) : LineFrame D where
  n := A.n
  w i := η (A.w i)
  z i := η (A.z i)
  unit := by simp only [← map_mul, ← map_sum, A.unit, map_one]

theorem Compatible.transport {U : Subring E} {V : Subring D} (g : A.Compatible B U)
    (η : E →ₐ[K] D) (h : ∀ x ∈ U, η x ∈ V) :
    (A.map η).Compatible (B.map η) V := by
  constructor
  · intro i j
    change η (A.z i) * η (B.w j) ∈ V
    rw [← map_mul]
    exact h _ (g.1 i j)
  · intro j i
    change η (B.z j) * η (A.w i) ∈ V
    rw [← map_mul]
    exact h _ (g.2 j i)

theorem Compatible.map {U : Subalgebra K E} (g : A.Compatible B U.toSubring)
    (η : E →ₐ[K] D) : (A.map η).Compatible (B.map η) (U.map η).toSubring :=
  g.transport η fun x hx ↦ ⟨x, hx, rfl⟩

theorem map_theta (A : LineFrame E) (η : E →ₐ[K] D) {Y : Derivation ℤ E E}
    {Z : Derivation ℤ D D} (h : ∀ x, Z (η x) = η (Y x)) :
    (A.map η).theta Z = η (A.theta Y) := by
  change (∑ i, η (A.z i) * Z (η (A.w i))) = η (∑ i, A.z i * Y (A.w i))
  simp only [h, map_sum, map_mul]

end Derivation.LineFrame
