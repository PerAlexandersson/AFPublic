/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SourceMarked

/-! # Free marked parameters over a source graph chart -/

public section

namespace Quiver.RepSpace

variable {Q k L : Type} [Quiver.{0} Q] [Field k] [Field L] [Algebra k L] {a b : Q → ℕ}

/-- The target graph, image frame, cokernel arrows and target extension. -/
abbrev SourceExtra (b c : Q → ℕ) := VIdx b c ⊕ VIdx b b ⊕ RepVar c ⊕ AIdx c b

private def sourceReindex (a b c : Q → ℕ) :
    MarkedVar a b c ≃ ChartVar a b ⊕ SourceExtra b c where
  toFun
    | .inl s => .inl (.inl s)
    | .inr (.inl r) => .inr (.inl r)
    | .inr (.inr (.inl m)) => .inr (.inr (.inl m))
    | .inr (.inr (.inr (.inl z))) => .inl (.inr (.inr (.inl z)))
    | .inr (.inr (.inr (.inr (.inl u)))) => .inl (.inr (.inl u))
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .inl (.inr (.inr (.inr x)))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))) => .inr (.inr (.inr (.inl w)))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr y)))))) => .inr (.inr (.inr (.inr y)))
  invFun
    | .inl (.inl s) => .inl s
    | .inl (.inr (.inl u)) => .inr (.inr (.inr (.inr (.inl u))))
    | .inl (.inr (.inr (.inl z))) => .inr (.inr (.inr (.inl z)))
    | .inl (.inr (.inr (.inr x))) => .inr (.inr (.inr (.inr (.inr (.inl x)))))
    | .inr (.inl r) => .inr (.inl r)
    | .inr (.inr (.inl m)) => .inr (.inr (.inl m))
    | .inr (.inr (.inr (.inl w))) => .inr (.inr (.inr (.inr (.inr (.inr (.inl w))))))
    | .inr (.inr (.inr (.inr y))) => .inr (.inr (.inr (.inr (.inr (.inr (.inr y))))))
  left_inv t := by rcases t with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl
  right_inv t := by rcases t with (_ | (_ | (_ | _))) | (_ | (_ | (_ | _))) <;> rfl

/-- A source chart and independent extra parameters give an independent marked chart over it. -/
theorem exists_marked_over_source [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] (c : Q → ℕ)
    (z : ChartVar a b → L) (t : SourceExtra b c → L)
    (h : AlgebraicIndependent k (Sum.elim z t)) :
    ∃ (m : MarkedVar a b c → L) (v : RepVar (b + c) → L),
      AlgebraicIndependent k m ∧ markedMap m = Sum.elim (chartMap z) v := by
  let e := sourceReindex a b c
  let p := markedPtEquiv (Sum.elim z t ∘ e)
  have hp : AlgebraicIndependent k (markedPtEquiv.symm p) := by
    simpa only [p, Equiv.symm_apply_apply] using h.comp e e.injective
  obtain ⟨q, hq, hsrc⟩ := exists_source_marked p hp
  have hz : q.srcPt = chartPtEquiv z := hsrc.trans (by rfl)
  refine ⟨markedPtEquiv.symm q, flattenBlocks q.tgt, hq, ?_⟩
  rw [markedMap, Equiv.apply_symm_apply]
  unfold MarkedPt.src chartMap
  rw [hz]

end Quiver.RepSpace
