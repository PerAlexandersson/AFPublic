/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorCoordinates
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.NormalizedMarked
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Lifting an independent target chart to the marked incidence chart -/

public section

namespace Quiver.RepSpace

variable {Q k L : Type} [Quiver.{0} Q] [Field k] [Field L] [Algebra k L] {a b c : Q → ℕ}

private def targetParameters (a b c : Q → ℕ) :
    MarkedVar a b c ≃ ChartVar b c ⊕ InteriorExtra a b where
  toFun
    | .inl s => .inr (.inl s)
    | .inr (.inl r) => .inl (.inl r)
    | .inr (.inr (.inl m)) => .inr (.inr (.inl m))
    | .inr (.inr (.inr (.inl z))) => .inl (.inr (.inl z))
    | .inr (.inr (.inr (.inr (.inl u)))) => .inr (.inr (.inr (.inl u)))
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .inr (.inr (.inr (.inr x)))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))) => .inl (.inr (.inr (.inl w)))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr y)))))) => .inl (.inr (.inr (.inr y)))
  invFun
    | .inl (.inl r) => .inr (.inl r)
    | .inl (.inr (.inl z)) => .inr (.inr (.inr (.inl z)))
    | .inl (.inr (.inr (.inl w))) => .inr (.inr (.inr (.inr (.inr (.inr (.inl w))))))
    | .inl (.inr (.inr (.inr y))) => .inr (.inr (.inr (.inr (.inr (.inr (.inr y))))))
    | .inr (.inl s) => .inl s
    | .inr (.inr (.inl m)) => .inr (.inr (.inl m))
    | .inr (.inr (.inr (.inl u))) => .inr (.inr (.inr (.inr (.inl u))))
    | .inr (.inr (.inr (.inr x))) => .inr (.inr (.inr (.inr (.inr (.inl x)))))
  left_inv t := by rcases t with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl
  right_inv t := by rcases t with (_ | (_ | (_ | _))) | (_ | (_ | (_ | _))) <;> rfl

/-- Independent target parameters and independent extra blocks give an independent
marked point with the prescribed target representation. -/
theorem exists_marked_over_target [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (a : Q → ℕ) (w : ChartVar b c → L) (t : InteriorExtra a b → L)
    (h : AlgebraicIndependent k (Sum.elim w t)) :
    ∃ (m : MarkedVar a b c → L) (v : RepVar (a + b) → L),
      AlgebraicIndependent k m ∧ markedMap m = Sum.elim v (chartMap w) := by
  let e := targetParameters a b c
  let p := markedPtEquiv (Sum.elim w t ∘ e)
  have hp : AlgebraicIndependent k (markedPtEquiv.symm p) := by
    change AlgebraicIndependent k (markedPtEquiv.symm (markedPtEquiv (Sum.elim w t ∘ e)))
    rw [Equiv.symm_apply_apply]
    exact h.comp e e.injective
  obtain ⟨Z, hZ⟩ := exists_normalized_of_det_ne_zero p
    (det_ne_zero_of_marked_independent p hp)
  let q := { p with Z := Z }
  have hb : q.BI = p.Z := hZ
  refine ⟨markedPtEquiv.symm q, flattenBlocks q.src, algebraicIndependent_of_marked_BI q ?_, ?_⟩
  · rw [hb]
    exact hp
  · rw [markedMap, Equiv.apply_symm_apply]
    have ht : q.tgtPt = chartPtEquiv w := by
      change (⟨q.R', q.BI, q.BC, q.Y⟩ : ChartPt b c L) = _
      refine (congrArg (fun B ↦ (⟨q.R', B, q.BC, q.Y⟩ : ChartPt b c L)) hb).trans ?_
      rfl
    unfold MarkedPt.tgt chartMap
    rw [ht]

end Quiver.RepSpace
