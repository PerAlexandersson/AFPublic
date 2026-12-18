/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ZeroSupportProjection
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
import Mathlib.Tactic

/-!
# Dimensions and generic Hom under vertex deletion

## Main declarations

* `zeroExtendDimension`: the additive zero-extension map.
* `homDeleteVertexEquiv`: actual complete Hom comparison.
* `genericHom_deleteVertex`: equality of generic Hom minima.

Source: companion revision 6b849680, `models-proposition-1`, support-zero paragraph.
The deleted projective branch uses these algebraic statements, not a family provider.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [DecidableEq Q]

/-- Put zero at the removed vertex, retaining every other dimension. -/
def zeroExtendDimension (v : Q) (R : Type) [AddMonoid R] :
    (DeletedVertex v → R) →+ (Q → R) where
  toFun x i := if hi : i ≠ v then x ⟨i, hi⟩ else 0
  map_zero' := by ext i; simp
  map_add' x y := by ext i; by_cases hi : i = v <;> simp [hi]

@[simp] theorem zeroExtendDimension_at (v : Q) (R : Type) [AddMonoid R]
    (x : DeletedVertex v → R) : zeroExtendDimension v R x v = 0 := by
  simp [zeroExtendDimension]

@[simp] theorem zeroExtendDimension_subtype (v : Q) (R : Type) [AddMonoid R]
    (x : DeletedVertex v → R) (i : DeletedVertex v) :
    zeroExtendDimension v R x i.val = x i := by
  simp [zeroExtendDimension, i.property]

/-- Restriction recovers the original dimension vector. -/
theorem zeroExtendDimension_injective (v : Q) (R : Type) [AddMonoid R] :
    Function.Injective (zeroExtendDimension v R) := by
  intro x y h
  ext i
  simpa only [zeroExtendDimension_subtype] using congrFun h i.val

/-- The image is the full coordinate hyperplane, integrally or naturally. -/
theorem zeroExtendDimension_range (v : Q) (R : Type) [AddMonoid R] (y : Q → R) :
    y ∈ Set.range (zeroExtendDimension v R) ↔ y v = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact zeroExtendDimension_at v R x
  · intro hy
    refine ⟨fun i ↦ y i.val, ?_⟩
    ext i
    by_cases hi : i ≠ v
    · simp [zeroExtendDimension, hi]
    · have h : i = v := not_ne_iff.mp hi
      subst i
      simpa only [zeroExtendDimension_at] using hy.symm

variable {k : Type} [Field k] [Quiver.{0} Q]

/-- Restrict the actual coordinate arrow maps to the full deleted subquiver. -/
def deleteCoordinateRep {a : Q → ℕ} (v : Q) (A : CoordRep k Q a) :
    CoordRep k (DeletedVertex v) (fun i ↦ a i.val) := fun i j c ↦ A i.val j.val c

/-- Deletion identifies all actual morphisms when both vertex spaces are zero. -/
def homDeleteVertexEquiv {a b : Q → ℕ} (v : Q) (ha : a v = 0) (hb : b v = 0)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    homSpace A B ≃ₗ[k]
      homSpace (deleteCoordinateRep v A) (deleteCoordinateRep v B) := by
  let := coordinate_subsingleton_of_eq_zero (k := k) a v ha
  let := coordinate_subsingleton_of_eq_zero (k := k) b v hb
  exact {
    toFun f := ⟨fun i ↦ f.val i.val, by
      rw [mem_homSpace]
      exact fun i j c ↦ (mem_homSpace _ _ _).mp f.property i.val j.val c⟩
    invFun f := ⟨fun i ↦ if hi : i ≠ v then f.val ⟨i, hi⟩ else 0, by
      rw [mem_homSpace]
      intro i j c
      by_cases hi : i ≠ v
      · by_cases hj : j ≠ v
        · simpa only [dite_eq_left hi, dite_eq_left hj, deleteCoordinateRep] using
            (mem_homSpace _ _ _).mp f.property ⟨i, hi⟩ ⟨j, hj⟩ c
        · have h : j = v := not_ne_iff.mp hj
          subst j
          exact Subsingleton.elim _ _
      · have h : i = v := not_ne_iff.mp hi
        subst i
        exact Subsingleton.elim _ _⟩
    left_inv f := by
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : i ≠ v
      · exact dite_eq_left hi
      · have h : i = v := not_ne_iff.mp hi
        subst i
        exact Subsingleton.elim _ _
    right_inv f := Subtype.ext (funext fun i ↦ dite_eq_left i.property)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)] [Infinite k]

/-- The actual Hom equivalence in both directions compares both generic minima. -/
theorem genericHom_deleteVertex {a b : Q → ℕ} (v : Q) (ha : a v = 0) (hb : b v = 0) :
    genericHom (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) k =
      genericHom a b k := by
  let := coordinate_subsingleton_of_eq_zero (k := k) a v ha
  let := coordinate_subsingleton_of_eq_zero (k := k) b v hb
  apply Nat.le_antisymm
  · obtain ⟨A, B, hH, -⟩ := exists_pair_finrank_homSpace_extSpace_eq a b k
    exact (genericHom_le (deleteVertexEquiv v A) (deleteVertexEquiv v B)).trans_eq
      ((homDeleteVertexEquiv v ha hb A B).finrank_eq.symm.trans hH)
  · obtain ⟨A, B, hH, -⟩ := exists_pair_finrank_homSpace_extSpace_eq
      (fun i : DeletedVertex v ↦ a i.val) (fun i ↦ b i.val) k
    let A' := (deleteVertexEquiv (k := k) (V := fun i ↦ Fin (a i) → k) v).symm A
    let B' := (deleteVertexEquiv (k := k) (V := fun i ↦ Fin (b i) → k) v).symm B
    have hA : deleteCoordinateRep v A' = A :=
      (deleteVertexEquiv (k := k) (V := fun i ↦ Fin (a i) → k) v).apply_symm_apply A
    have hB : deleteCoordinateRep v B' = B :=
      (deleteVertexEquiv (k := k) (V := fun i ↦ Fin (b i) → k) v).apply_symm_apply B
    have h := (homDeleteVertexEquiv v ha hb A' B').finrank_eq
    rw [hA, hB] at h
    exact (genericHom_le A' B').trans_eq (h.trans hH)

end Quiver.RepSpace.Reduction
