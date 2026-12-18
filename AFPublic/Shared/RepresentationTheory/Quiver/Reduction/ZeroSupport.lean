/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Tactic

/-! # Deleting a vertex with zero target space -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w t

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The full subquiver after deleting one vertex. -/
abbrev DeletedVertex (v : Q) := {i : Q // i ≠ v}

instance deletedVertexQuiver (v : Q) : Quiver (DeletedVertex v) :=
  ⟨fun i j ↦ i.val ⟶ j.val⟩

instance deletedVertexArrowFintype [∀ i j : Q, Fintype (i ⟶ j)] (v : Q)
    (i j : DeletedVertex v) : Fintype (i ⟶ j) := inferInstanceAs (Fintype (i.val ⟶ j.val))

/-- Zero extension is inverse to restriction when the removed vertex space is zero. -/
def deleteVertexEquiv [DecidableEq Q] (v : Q) [Subsingleton (V v)] :
    RepSpace k Q V ≃ₗ[k] RepSpace k (DeletedVertex v) (fun i ↦ V i.val) where
  toFun A i j a := A i.val j.val a
  invFun A i j a := if hi : i ≠ v then
    if hj : j ≠ v then A ⟨i, hi⟩ ⟨j, hj⟩ a else 0 else 0
  left_inv A := by
    classical
    ext i j a x
    by_cases hi : i ≠ v
    · by_cases hj : j ≠ v
      · simp [hi, hj]
      · have hjv : j = v := by simpa using hj
        subst j
        exact Subsingleton.elim _ _
    · have hiv : i = v := by simpa using hi
      subst i
      simp [Subsingleton.elim x 0]
  right_inv A := by
    ext i j a x
    simp [i.property, j.property]
  map_add' A B := rfl
  map_smul' c A := rfl

omit [Quiver Q] in
/-- Finite deletion removes exactly one vertex. -/
theorem deleteVertex_card [Fintype Q] [DecidableEq Q] (v : Q) :
    Fintype.card (DeletedVertex v) + 1 = Fintype.card Q := by
  have hp : 1 ≤ Fintype.card Q := Fintype.card_pos_iff.mpr ⟨v⟩
  simpa [DeletedVertex, Fintype.card_subtype_compl] using Nat.sub_add_cancel hp

omit [Field k] [Quiver Q] in
/-- A zero coordinate dimension supplies the zero-space hypothesis of deletion. -/
theorem coordinate_subsingleton_of_eq_zero (d : Q → ℕ) (v : Q) (hv : d v = 0) :
    Subsingleton (Fin (d v) → k) := by
  rw [hv]
  infer_instance

omit [Quiver Q] in
/-- Omitting a zero summand does not change a finite sum. -/
theorem sum_deleteVertex [Fintype Q] [DecidableEq Q] (v : Q) (f : Q → ℤ)
    (hv : f v = 0) : ∑ i : DeletedVertex v, f i.val = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.erase v) (by simp) f]
  simpa only [hv, add_zero] using Finset.sum_erase_add Finset.univ f (Finset.mem_univ v)

/-- The Euler pairing is unchanged when both dimensions vanish at the deleted vertex. -/
theorem eulerForm_deleteVertex [Fintype Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (v : Q) (d e : Q → ℤ)
    (hd : d v = 0) (he : e v = 0) :
    eulerForm (DeletedVertex v) (fun i ↦ d i.val) (fun i ↦ e i.val) =
      eulerForm Q d e := by
  unfold eulerForm
  congr 1
  · exact sum_deleteVertex v (fun i ↦ d i * e i) (by simp [hd])
  · calc
      _ = ∑ i : DeletedVertex v, ∑ j : Q,
          (Fintype.card (i.val ⟶ j) : ℤ) * (d i.val * e j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact sum_deleteVertex v
          (fun j ↦ (Fintype.card (i.val ⟶ j) : ℤ) * (d i.val * e j)) (by simp [he])
      _ = _ := sum_deleteVertex v
        (fun i ↦ ∑ j, (Fintype.card (i ⟶ j) : ℤ) * (d i * e j)) (by simp [hd])

end Quiver.RepSpace.Reduction
