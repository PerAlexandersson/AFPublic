/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SelectedDifferential
import Mathlib.Tactic.Abel

/-!
# Signed block coordinates for chart output

Conjugating by the graph shears is a linear change of coordinates.
The lower-left block receives a minus sign to match the Hom differential.
-/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type} [Quiver.{0} Q] {a b : Q → ℕ} {R : Type} [CommRing R]

local notation "Output" => AIdx a b ⊕ (RepVar a ⊕ (RepVar b ⊕ AIdx b a))

/-- In the order of the negative lower-left, upper-left, lower-right, and upper-right
blocks, the conjugated chart output gives a linear equivalence. -/
@[expose] noncomputable def chartOutputEquiv (p : ChartPt a b R) :
    (RepVar (fun i ↦ a i + b i) → R) ≃ₗ[R] (Output → R) := by
  let Blocks := ∀ i j : Q, (i ⟶ j) →
    Matrix (Fin (a j) ⊕ Fin (b j)) (Fin (a i) ⊕ Fin (b i)) R
  let entries (Y : Blocks) : Output → R :=
    Sum.elim (fun t ↦ -Y t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inl t.2.2))
      (Sum.elim (fun t ↦ Y t.1.1 t.1.2.1 t.1.2.2 (.inl t.2.1) (.inl t.2.2))
        (Sum.elim (fun t ↦ Y t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inr t.2.2))
          (fun t ↦ Y t.1.1 t.1.2.1 t.1.2.2 (.inl t.2.1) (.inr t.2.2))))
  let blocks (z : Output → R) : Blocks := fun i j q ↦
    fromBlocks (Matrix.of fun r s ↦ z (.inr (.inl ⟨⟨i, j, q⟩, r, s⟩)))
      (Matrix.of fun r s ↦ z (.inr (.inr (.inr ⟨⟨i, j, q⟩, r, s⟩))))
      (Matrix.of fun r s ↦ -z (.inl ⟨⟨i, j, q⟩, r, s⟩))
      (Matrix.of fun r s ↦ z (.inr (.inr (.inl ⟨⟨i, j, q⟩, r, s⟩))))
  have hblocks (Y : Blocks) : blocks (entries Y) = Y := by
    funext i j q
    refine Matrix.ext fun r s ↦ ?_
    rcases r with r | r <;> rcases s with s | s <;> simp [blocks, entries]
  have hentries (z : Output → R) : entries (blocks z) = z := by
    funext t
    rcases t with t | (t | (t | t)) <;>
      rcases t with ⟨⟨i, j, q⟩, r, s⟩ <;> simp [entries, blocks]
  let shear (i : Q) (c : Matrix (Fin (b i)) (Fin (a i)) R) :=
    fromBlocks (1 : Matrix (Fin (a i)) (Fin (a i)) R) 0 c
      (1 : Matrix (Fin (b i)) (Fin (b i)) R)
  have hshear (i : Q) (c : Matrix (Fin (b i)) (Fin (a i)) R) :
      shear i c * shear i (-c) = 1 := by
    simp [shear, Matrix.fromBlocks_multiply]
  have hcancel (i j : Q)
      (c : Matrix (Fin (b j)) (Fin (a j)) R) (d : Matrix (Fin (b i)) (Fin (a i)) R)
      (Y : Matrix (Fin (a j) ⊕ Fin (b j)) (Fin (a i) ⊕ Fin (b i)) R) :
      shear j c * (shear j (-c) * Y * shear i d) * shear i (-d) = Y := by
    calc
      _ = (shear j c * shear j (-c)) * Y * (shear i d * shear i (-d)) := by
        simp only [Matrix.mul_assoc]
      _ = Y := by rw [hshear, hshear, Matrix.one_mul, Matrix.mul_one]
  let undo (Y : Blocks) : Blocks := fun i j q ↦
    shear j (p.C j) * Y i j q * shear i (-p.C i)
  have hunflatten (Y : Blocks) : unflattenBlocks (flattenBlocks Y) = Y :=
    flattenBlocks_injective (flattenBlocks_unflattenBlocks _)
  have hundo (y : RepVar (fun i ↦ a i + b i) → R) :
      undo (chartConjugateOutput p y) = unflattenBlocks y := by
    funext i j q
    exact hcancel i j (p.C j) (p.C i) (unflattenBlocks y i j q)
  have hredo (Y : Blocks) : chartConjugateOutput p (flattenBlocks (undo Y)) = Y := by
    funext i j q
    change shear j (-p.C j) * unflattenBlocks (flattenBlocks (undo Y)) i j q *
      shear i (p.C i) = Y i j q
    rw [hunflatten]
    simpa only [neg_neg] using hcancel i j (-p.C j) (-p.C i) (Y i j q)
  refine {
    toFun := fun y ↦ entries (chartConjugateOutput p y)
    invFun := fun z ↦ flattenBlocks (undo (blocks z))
    map_add' := ?_
    map_smul' := ?_
    left_inv := ?_
    right_inv := ?_ }
  · intro y z
    have hc (i j : Q) (q : i ⟶ j) :
        chartConjugateOutput p (y + z) i j q =
          chartConjugateOutput p y i j q + chartConjugateOutput p z i j q := by
      have hu : unflattenBlocks (y + z) i j q =
          unflattenBlocks y i j q + unflattenBlocks z i j q := rfl
      simp only [chartConjugateOutput, hu, Matrix.mul_add, Matrix.add_mul]
    funext t
    rcases t with t | (t | (t | t)) <;> simp [entries, hc]
    abel
  · intro c y
    have hc (i j : Q) (q : i ⟶ j) :
        chartConjugateOutput p (c • y) i j q = c • chartConjugateOutput p y i j q := by
      have hu : unflattenBlocks (c • y) i j q = c • unflattenBlocks y i j q := rfl
      simp only [chartConjugateOutput, hu, Matrix.mul_smul, Matrix.smul_mul]
    funext t
    rcases t with t | (t | (t | t)) <;> simp [entries, hc]
  · intro y
    change flattenBlocks (undo (blocks (entries (chartConjugateOutput p y)))) = y
    rw [hblocks, hundo, flattenBlocks_unflattenBlocks]
  · intro z
    change entries (chartConjugateOutput p (flattenBlocks (undo (blocks z)))) = z
    rw [hredo, hentries]

end Quiver.RepSpace
