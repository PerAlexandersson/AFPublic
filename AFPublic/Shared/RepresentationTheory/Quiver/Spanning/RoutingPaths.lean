/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FiniteRouting
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMatrices
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Algebra.Group.End

/-!
# Directed paths from finite routing chains

## Main declarations

* `RoutingChain.path`
* `routedPath`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {Q L R B : Type*} [Quiver Q] {E : (L ⊕ B) ≃ (R ⊕ B)}

/-- Concatenate the actual directed paths along a routing chain. -/
def RoutingChain.path (source : L → Q) (target : R → Q) (internal : B → Q)
    (edge : ∀ x, Path (Sum.elim source internal x) (Sum.elim target internal (E x)))
    {x y} (P : RoutingChain E x y) :
    Path (Sum.elim source internal x) (Sum.elim target internal y) := by
  induction P with
  | single h => exact h ▸ edge _
  | cons h _ ih => exact (h ▸ edge _).comp ih

/-- Every routed source leg has an actual directed path to its uniquely matched target leg. -/
def routedPath [Fintype B] (source : L → Q) (target : R → Q) (internal : B → Q)
    (edge : ∀ x, Path (Sum.elim source internal x) (Sum.elim target internal (E x)))
    (ρ : B → ℕ) (hρ : ∀ b c, E (Sum.inr b) = Sum.inr c → ρ b < ρ c) (l : L) :
    Path (source l) (target (routingEquivOfRank E ρ hρ l)) :=
  (routingEquivOfRankChain E ρ hρ l).path source target internal edge

end Quiver.RepSpace.Spanning
