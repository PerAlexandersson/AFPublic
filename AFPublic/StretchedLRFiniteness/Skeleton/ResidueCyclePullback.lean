/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePaths
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleDeterminant
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Polynomial source-coordinate deformation on an actual test cycle -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} (D : TestDecomposition p)

/-- Choose constant frames identifying all test summands with the original source. -/
def sourceBlockIndex (v : p.quiver.Vertex) :
    (Σ t : Fin D.count, Fin (D.dimension t v)) ≃ Fin (p.source v) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact D.dimension_sum v)

variable {K : Type*} [Field K]

/-- Diagonal block entry of the split source in the chosen full-source frame. -/
def splitSourceEntry (A : ∀ t, CoordRep K p.quiver.Vertex (D.dimension t))
    (a : RepVar p.source) : K := by
  classical
  exact ∑ t, ∑ r : Fin (D.dimension t a.1.2.1), ∑ s : Fin (D.dimension t a.1.1),
    if D.sourceBlockIndex a.1.2.1 ⟨t, r⟩ = a.2.1 ∧
        D.sourceBlockIndex a.1.1 ⟨t, s⟩ = a.2.2 then
      arrowCoords (D.dimension t) (D.dimension t) K (A t) ⟨a.1, r, s⟩ else 0

variable {D} {S : ExtensionResidueSystem D} {t u : Fin D.count}

variable [Algebra ℂ K]

end StretchedLRFiniteness.Skeleton.TestDecomposition
