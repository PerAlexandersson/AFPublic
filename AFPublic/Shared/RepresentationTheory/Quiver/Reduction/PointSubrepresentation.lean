/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Stability
import Mathlib.Tactic

/-! # Subrepresentations supported at one vertex -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type*} [Field k] [Quiver Q]
variable {V : Q → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]

open Classical in
/-- Put a common kernel of the outgoing maps at one vertex and zero elsewhere. -/
def pointSubrep (A : RepSpace k Q V) (i : Q) (S : Submodule k (V i))
    (hS : ∀ j (e : i ⟶ j), S ≤ LinearMap.ker (A i j e)) : Subrep A where
  carrier v := if h : i = v then h ▸ S else ⊥
  map_le v w e := by
    by_cases h : i = v
    · subst v
      rintro y ⟨x, hx, rfl⟩
      have hx' : x ∈ S := by simpa using hx
      have hz := LinearMap.mem_ker.mp (hS w e hx')
      rw [hz]
      exact Submodule.zero_mem _
    · simp only [dite_eq_right h, Submodule.map_bot]
      exact bot_le

/-- The nonzero carrier is the originally supplied outgoing kernel. -/
theorem pointSubrep_carrier_self (A : RepSpace k Q V) (i : Q) (S : Submodule k (V i))
    (hS : ∀ j (e : i ⟶ j), S ≤ LinearMap.ker (A i j e)) :
    (pointSubrep A i S hS).carrier i = S := by simp only [pointSubrep, dite_true]

/-- At every other vertex the carrier is zero. -/
theorem pointSubrep_carrier_ne (A : RepSpace k Q V) (i : Q) (S : Submodule k (V i))
    (hS : ∀ j (e : i ⟶ j), S ≤ LinearMap.ker (A i j e)) {v : Q} (hv : i ≠ v) :
    (pointSubrep A i S hS).carrier v = ⊥ := by simp only [pointSubrep, dite_eq_right hv]

open Classical in
/-- The exact dimension vector of a point-supported subrepresentation. -/
theorem pointSubrep_finrank (A : RepSpace k Q V) (i : Q) (S : Submodule k (V i))
    (hS : ∀ j (e : i ⟶ j), S ≤ LinearMap.ker (A i j e)) (v : Q) :
    Module.finrank k ((pointSubrep A i S hS).carrier v) =
      if v = i then Module.finrank k S else 0 := by
  by_cases hv : v = i
  · subst v
    rw [pointSubrep_carrier_self, ite_eq_left rfl]
  · rw [pointSubrep_carrier_ne A i S hS (Ne.symm hv)]
    simp only [finrank_bot, hv, ite_false]

/-- Its weight is the signed vertex weight times a nonnegative dimension. -/
theorem weight_pointSubrep [Fintype Q] (A : RepSpace k Q V) (i : Q)
    (S : Submodule k (V i)) (hS : ∀ j (e : i ⟶ j), S ≤ LinearMap.ker (A i j e))
    (theta : Q → ℤ) :
    weight theta (fun v ↦ Module.finrank k ((pointSubrep A i S hS).carrier v)) =
      theta i * Module.finrank k S := by
  classical
  simp only [weight, pointSubrep_finrank, Nat.cast_ite, Nat.cast_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Quiver.RepSpace.Reduction
