/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import Mathlib.Tactic

/-! # Canonical finite instances on paper pairs -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

@[expose] def canonicalFiniteQuiver (Q : FiniteAcyclicQuiver) : FiniteAcyclicQuiver where
  Vertex := Q.Vertex
  quiver := Q.quiver
  vertices := Fintype.ofFinite Q.Vertex
  arrows := fun _ _ ↦ Fintype.ofFinite _
  height := Q.height
  increasing := Q.increasing

@[expose] def canonicalFinitePair (p : Pair) : Pair :=
  ⟨canonicalFiniteQuiver p.quiver, p.source, p.target⟩

theorem canonicalFinitePair_eq (p : Pair) : canonicalFinitePair p = p := by
  rcases p with ⟨⟨V, qV, fV, fA, height, hQ⟩, a, b⟩
  dsimp [canonicalFinitePair, canonicalFiniteQuiver]
  congr 2 <;> apply Subsingleton.elim

end StretchedLRFiniteness.Skeleton
