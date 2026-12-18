/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ContractionIncidence
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverVertexLabels
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingPaths
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic

/-!
# Actual quiver incidence routing and bracket-leg paths

## Main declarations

* `quiverIncidenceRouting`
* `quiverIncidenceRouting_height`
* `quiverBracketLegEquiv`
* `quiverBracketLegPath`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))

/-- Ordered source-bracket legs, tagged by their original vertex and bracket position. -/
abbrev QuiverSourceLeg := Σ i, Fin (D i).vectors.length × Fin (a i)

/-- Ordered target-bracket legs, with the frozen covector-bracket order. -/
abbrev QuiverTargetLeg := Σ i, Fin (D i).covectors.length × Fin (a i)

/-- A pairing has the SAME tag at its incoming and outgoing ends. -/
abbrev QuiverPairingTag := Σ i, Fin (D i).pairings.length

/-- Split vertex-tagged pairing and bracket positions, putting bracket legs first. -/
def incidenceSplitEquiv {I : Type*} (P V : I → Type*) :
    (Σ i, P i ⊕ V i) ≃ (Σ i, V i) ⊕ (Σ i, P i) :=
  (Equiv.sigmaSumDistrib P V).trans (Equiv.sumComm _ _)

/-- Reindex incoming arrows by their source and target in the original order. -/
def incomingArrowSigmaEquiv : (Σ i : Q, IncomingArrow i) ≃ ArrowIndex Q where
  toFun x := ⟨x.2.1, x.1, x.2.2⟩
  invFun x := ⟨x.2.1, x.1, x.2.2⟩
  left_inv x := by rcases x with ⟨i, j, e⟩; rfl
  right_inv x := by rcases x with ⟨i, j, e⟩; rfl

variable (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
variable (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
  mixedSlotWeight (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i))))

/-- Outgoing incidence positions enumerate the actual arrows, retaining parallel-arrow labels. -/
def quiverOutgoingIncidenceEquiv :
    (QuiverSourceLeg a D ⊕ QuiverPairingTag a D) ≃ ArrowIndex Q :=
  (incidenceSplitEquiv (fun i ↦ Fin (D i).pairings.length)
    (fun i ↦ Fin (D i).vectors.length × Fin (a i))).symm.trans
      ((Equiv.sigmaCongrRight (fun i ↦ mixedVectorLegEquiv (D i) (hD i) (hdeg i))).trans
        (Equiv.sigmaCongrRight (fun i ↦ (outgoingSlotEquiv i).symm)))

/-- Incoming incidence positions enumerate the SAME actual arrows. -/
def quiverIncomingIncidenceEquiv :
    (QuiverTargetLeg a D ⊕ QuiverPairingTag a D) ≃ ArrowIndex Q :=
  (incidenceSplitEquiv (fun i ↦ Fin (D i).pairings.length)
    (fun i ↦ Fin (D i).covectors.length × Fin (a i))).symm.trans
      ((Equiv.sigmaCongrRight (fun i ↦ mixedCovectorLegEquiv (D i) (hD i) (hdeg i))).trans
        ((Equiv.sigmaCongrRight (fun i ↦ (incomingSlotEquiv i).symm)).trans
          incomingArrowSigmaEquiv))

/-- Follow one actual arrow from an outgoing incidence position to its incoming position. -/
def quiverIncidenceRouting : (QuiverSourceLeg a D ⊕ QuiverPairingTag a D) ≃
    (QuiverTargetLeg a D ⊕ QuiverPairingTag a D) :=
  (quiverOutgoingIncidenceEquiv a D hD hdeg).trans
    (quiverIncomingIncidenceEquiv a D hD hdeg).symm

/-- The arrow source is precisely the vertex of its outgoing incidence tag. -/
theorem quiverOutgoingIncidenceEquiv_source (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) :
    (quiverOutgoingIncidenceEquiv a D hD hdeg x).1 = Sum.elim Sigma.fst Sigma.fst x := by
  rcases x with ⟨i, b, r⟩ | ⟨i, p⟩ <;> rfl

/-- The arrow target is precisely the vertex of its incoming incidence tag. -/
theorem quiverIncomingIncidenceEquiv_target (x : QuiverTargetLeg a D ⊕ QuiverPairingTag a D) :
    (quiverIncomingIncidenceEquiv a D hD hdeg x).2.1 = Sum.elim Sigma.fst Sigma.fst x := by
  rcases x with ⟨i, b, r⟩ | ⟨i, p⟩ <;> rfl

/-- The routing edge is an actual arrow of the original quiver. -/
def quiverRoutingArrow (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) :
    Sum.elim Sigma.fst Sigma.fst x ⟶
      Sum.elim Sigma.fst Sigma.fst (quiverIncidenceRouting a D hD hdeg x) := by
  let e := quiverOutgoingIncidenceEquiv a D hD hdeg x
  have hs : e.1 = Sum.elim Sigma.fst Sigma.fst x :=
    quiverOutgoingIncidenceEquiv_source a D hD hdeg x
  have ht : e.2.1 =
      Sum.elim Sigma.fst Sigma.fst (quiverIncidenceRouting a D hD hdeg x) := by
    exact (congrArg (fun z : ArrowIndex Q ↦ z.2.1)
      ((quiverIncomingIncidenceEquiv a D hD hdeg).apply_symm_apply e)).symm.trans
      (quiverIncomingIncidenceEquiv_target a D hD hdeg _)
  exact hs ▸ ht ▸ e.2.2

/-- Vertex height strictly increases through each internal successor, excluding trace cycles. -/
theorem quiverIncidenceRouting_height (height : Q → ℕ)
    (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)
    (b c : QuiverPairingTag a D)
    (he : quiverIncidenceRouting a D hD hdeg (Sum.inr b) = Sum.inr c) :
    height b.1 < height c.1 := by
  simpa only [he, Sum.elim_inr] using hh _ _ (quiverRoutingArrow a D hD hdeg (Sum.inr b))

/-- Following the actual pairings gives a bijection of source and target bracket legs. -/
def quiverBracketLegEquiv (height : Q → ℕ)
    (hh : ∀ i j : Q, (i ⟶ j) → height i < height j) :
    QuiverSourceLeg a D ≃ QuiverTargetLeg a D :=
  routingEquivOfRank (quiverIncidenceRouting a D hD hdeg) (fun b ↦ height b.1)
    (quiverIncidenceRouting_height a D hD hdeg height hh)

/-- The matched bracket legs are joined by a directed path in the ORIGINAL quiver. -/
def quiverBracketLegPath (height : Q → ℕ)
    (hh : ∀ i j : Q, (i ⟶ j) → height i < height j) (l : QuiverSourceLeg a D) :
    Path l.1 (quiverBracketLegEquiv a D hD hdeg height hh l).1 :=
  routedPath Sigma.fst Sigma.fst Sigma.fst
    (fun x ↦ Path.cons Path.nil (quiverRoutingArrow a D hD hdeg x))
    (fun b ↦ height b.1) (quiverIncidenceRouting_height a D hD hdeg height hh) l

end Quiver.RepSpace.Spanning
