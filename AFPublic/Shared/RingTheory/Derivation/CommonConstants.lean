/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Common constants of field derivations

The elements annihilated by every derivation in a family form an intermediate field.
-/

public section

namespace Derivation

variable {k L δ : Type} [Field k] [Field L] [Algebra k L]

/-- The intermediate field of elements killed by every derivation in the family. -/
@[expose] def commonConstants (D : δ → Derivation k L L) : IntermediateField k L where
  carrier := {z | ∀ t, D t z = 0}
  algebraMap_mem' a t := (D t).map_algebraMap a
  add_mem' hx hy t := by simp [hx t, hy t]
  mul_mem' hx hy t := by simp [hx t, hy t]
  inv_mem' a ha t := by simp [(D t).leibniz_inv, ha t]

@[simp]
theorem mem_commonConstants (D : δ → Derivation k L L) (z : L) :
    z ∈ commonConstants D ↔ ∀ t, D t z = 0 :=
  Iff.rfl

/-- An algebraically independent family of common constants lifts to the constant field. -/
theorem algebraicIndependent_commonConstants_lift (D : δ → Derivation k L L)
    {σ : Type} (y : σ → L) (hy : AlgebraicIndependent k y)
    (hc : ∀ t i, D t (y i) = 0) :
    ∃ v : σ → commonConstants D, AlgebraicIndependent k v ∧
      ∀ i, algebraMap (commonConstants D) L (v i) = y i := by
  let v : σ → commonConstants D := fun i =>
    ⟨y i, (mem_commonConstants D (y i)).mpr fun t => hc t i⟩
  exact ⟨v, AlgebraicIndependent.of_comp (commonConstants D).val hy, fun _ => rfl⟩

end Derivation
