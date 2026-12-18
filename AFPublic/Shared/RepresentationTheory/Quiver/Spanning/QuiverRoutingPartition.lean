/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingPartition
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverRouting
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathStrands

/-!
# The actual arrow partition of the constructed paths

## Main declarations

* `quiverBracketLegChain`
* `quiverRoutingPositionEquiv`
* `quiverBracketLegPath_length`
* `quiverPathArrowEquiv`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

/-- When each routing edge is an arrow, the concatenated path has one edge per route position. -/
theorem RoutingChain.path_length_of_edge_length_one {Q L T B : Type*} [Quiver Q]
    {E : (L ⊕ B) ≃ (T ⊕ B)} (source : L → Q) (target : T → Q) (internal : B → Q)
    (edge : ∀ x, Path (Sum.elim source internal x) (Sum.elim target internal (E x)))
    (hone : ∀ x, (edge x).length = 1) {x y} (P : RoutingChain E x y) :
    (P.path source target internal edge).length = P.starts.length := by
  have he (x : L ⊕ B) (y : T ⊕ B) (h : E x = y) : (h ▸ edge x).length = 1 := by
    cases h
    exact hone x
  induction P with
  | single h => exact he _ _ h
  | @cons x b y h tail ih =>
    calc
      _ = (h ▸ edge x).length + (tail.path source target internal edge).length :=
        Path.length_comp _ _
      _ = 1 + tail.starts.length := congrArg₂ Nat.add (he x (Sum.inr b) h) ih
      _ = _ := by simp [RoutingChain.starts, Nat.add_comm]

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))
variable (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
variable (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
  mixedSlotWeight (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i))))
variable (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)

/-- The actual route underlying each constructed path, retaining its original arrow labels. -/
def quiverBracketLegChain (l : QuiverSourceLeg a D) :
    RoutingChain (quiverIncidenceRouting a D hD hdeg) (Sum.inl l)
      (Sum.inl (quiverBracketLegEquiv a D hD hdeg height hh l)) :=
  routingEquivOfRankChain (quiverIncidenceRouting a D hD hdeg) (fun b ↦ height b.1)
    (quiverIncidenceRouting_height a D hD hdeg height hh) l

/-- Route positions partition the original arrows, with parallel arrows kept distinct. -/
def quiverRoutingPositionEquiv :
    (Σ l, Fin (quiverBracketLegChain a D hD hdeg height hh l).starts.length) ≃ ArrowIndex Q :=
  (routingPositionEquivOfRank (quiverIncidenceRouting a D hD hdeg) (fun b ↦ height b.1)
    (quiverIncidenceRouting_height a D hD hdeg height hh)).trans
      (quiverOutgoingIncidenceEquiv a D hD hdeg)

/-- Concatenation preserves exactly the number of actual arrow occurrences in the route. -/
theorem quiverBracketLegPath_length (l : QuiverSourceLeg a D) :
    (quiverBracketLegPath a D hD hdeg height hh l).length =
      (quiverBracketLegChain a D hD hdeg height hh l).starts.length :=
  RoutingChain.path_length_of_edge_length_one Sigma.fst Sigma.fst Sigma.fst
    (fun x ↦ Path.cons Path.nil (quiverRoutingArrow a D hD hdeg x)) (fun _ ↦ rfl)
    (quiverBracketLegChain a D hD hdeg height hh l)

/-- Ordered positions in all constructed paths enumerate every original arrow exactly once. -/
def quiverPathArrowEquiv :
    (Σ l, Fin (quiverBracketLegPath a D hD hdeg height hh l).length) ≃ ArrowIndex Q :=
  (Equiv.sigmaCongrRight (fun l ↦
    finCongr (quiverBracketLegPath_length a D hD hdeg height hh l))).trans
      (quiverRoutingPositionEquiv a D hD hdeg height hh)

end Quiver.RepSpace.Spanning
