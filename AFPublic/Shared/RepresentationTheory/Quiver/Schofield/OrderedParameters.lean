/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
import Mathlib.Tactic

/-!
# Parameters for two ordered solutions

For `ordered-proposition-1` we measure the relative position of the
two solutions by the difference of their graph maps. The first graph
itself is omitted on both sides of the dimension count.
-/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type} [Quiver.{0} Q] {a b c : Q → ℕ} {R : Type}

/-- Coordinates of a single mark in its own frame. -/
abbrev FramedVar (s t : Q → ℕ) := RepVar s ⊕ RepVar t ⊕ AIdx t s

/-- Two flag charts, an isomorphism of their middle pieces, two more
extension blocks for the second mark, and the remaining free block. -/
abbrev OrderedVar (a b c : Q → ℕ) :=
  ChartVar a b ⊕ ChartVar b c ⊕ VIdx b b ⊕ AIdx b a ⊕ AIdx c b ⊕ AIdx c a

/-- The arrow matrices and graph parameters for an ordered pair of marks. -/
@[ext] structure OrderedPt (a b c : Q → ℕ) (R : Type) where
  src : ChartPt a b R
  tgt : ChartPt b c R
  M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) R
  X : ∀ i j, (i ⟶ j) → Matrix (Fin (a j)) (Fin (b i)) R
  Y : ∀ i j, (i ⟶ j) → Matrix (Fin (b j)) (Fin (c i)) R
  Z : ∀ i j, (i ⟶ j) → Matrix (Fin (a j)) (Fin (c i)) R

/-- The first graph enters through a free change of frame. -/
@[expose] def framedCoords {s t : Q → ℕ} (p : ChartPt s t R) : FramedVar s t → R :=
  chartPtEquiv.symm p ∘ Sum.inr

/-- Entry coordinates in the two flag charts. -/
@[expose] def orderedPtEquiv : (OrderedVar a b c → R) ≃ OrderedPt a b c R where
  toFun x :=
    ⟨chartPtEquiv (x ∘ Sum.inl), chartPtEquiv (fun t ↦ x (.inr (.inl t))),
      fun i r s ↦ x (.inr (.inr (.inl ⟨i, r, s⟩))),
      fun i j h r s ↦ x (.inr (.inr (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩)))),
      fun i j h r s ↦ x (.inr (.inr (.inr (.inr (.inl ⟨⟨i, j, h⟩, r, s⟩))))),
      fun i j h r s ↦ x (.inr (.inr (.inr (.inr (.inr ⟨⟨i, j, h⟩, r, s⟩)))))⟩
  invFun p := Sum.elim (chartPtEquiv.symm p.src)
    (Sum.elim (chartPtEquiv.symm p.tgt)
      (Sum.elim (fun t ↦ p.M t.1 t.2.1 t.2.2)
        (Sum.elim (fun t ↦ p.X t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
          (Sum.elim (fun t ↦ p.Y t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
            (fun t ↦ p.Z t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)))))
  left_inv x := by
    funext t
    rcases t with t | (t | (t | (t | (t | t))))
    · exact congrFun (chartPtEquiv.symm_apply_apply (x ∘ Sum.inl)) t
    · exact congrFun (chartPtEquiv.symm_apply_apply (fun i ↦ x (.inr (.inl i)))) t
    all_goals rfl
  right_inv p := rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The expected dimension of the ordered rank stratum, relative to a
single mark. The first Euler term is zero for a balanced pair. -/
theorem card_orderedVar :
    (Fintype.card (OrderedVar a b c) : ℤ) =
      Fintype.card (FramedVar (a + b) (b + c)) +
        eulerForm Q (fun i ↦ ((a + b) i : ℤ)) (fun i ↦ ((b + c) i : ℤ)) -
        eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  have he : (Fintype.card (OrderedVar a b c) : ℤ) =
      Fintype.card (MarkedVar a b c) + Fintype.card (AIdx (b + c) (a + b)) := by
    simp only [OrderedVar, ChartVar, MarkedVar, RepVar, AIdx, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Pi.add_apply, Nat.cast_add,
      add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [he, card_markedVar]
  simp only [FramedVar, Fintype.card_sum, Nat.cast_add]
  ring

end Quiver.RepSpace
