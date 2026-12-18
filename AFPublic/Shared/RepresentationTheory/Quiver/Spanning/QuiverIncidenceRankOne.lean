/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingProducts
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingRankOne
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverRoutingPartition
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathGrading

/-!
# The actual rank-one image of routed quiver paths

## Main declarations

* `quiverRoutingArrow_rankOne`
* `quiverBracketLegPath_rankOne`
* `prod_quiverBracketLegChain_pairProduct`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))

/-- The actual local vector variable attached to an outgoing incidence position. -/
def quiverIncidenceVectorVar : (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) →
    Fin (a (Sum.elim Sigma.fst Sigma.fst x)) →
      VertexMixedVar a outgoingSlotCount incomingSlotCount
  | .inl ⟨i, b, u⟩, r => ⟨⟨i, Sum.inl ((D i).vectors.get b u)⟩, r⟩
  | .inr ⟨i, p⟩, r => ⟨⟨i, Sum.inl ((D i).pairings.get p).1⟩, r⟩

/-- The actual local covector variable attached to an incoming incidence position. -/
def quiverIncidenceCovectorVar : (x : QuiverTargetLeg a D ⊕ QuiverPairingTag a D) →
    Fin (a (Sum.elim Sigma.fst Sigma.fst x)) →
      VertexMixedVar a outgoingSlotCount incomingSlotCount
  | .inl ⟨i, b, u⟩, r => ⟨⟨i, Sum.inr ((D i).covectors.get b u)⟩, r⟩
  | .inr ⟨i, p⟩, r => ⟨⟨i, Sum.inr ((D i).pairings.get p).2⟩, r⟩

/-- The vector coordinate polynomial, with the original vertex and slot tags. -/
def quiverIncidenceVector (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D)
    (r : Fin (a (Sum.elim Sigma.fst Sigma.fst x))) :
    MvPolynomial (VertexMixedVar a outgoingSlotCount incomingSlotCount) k :=
  X (quiverIncidenceVectorVar a D x r)

/-- The covector coordinate polynomial, with the original vertex and slot tags. -/
def quiverIncidenceCovector (x : QuiverTargetLeg a D ⊕ QuiverPairingTag a D)
    (r : Fin (a (Sum.elim Sigma.fst Sigma.fst x))) :
    MvPolynomial (VertexMixedVar a outgoingSlotCount incomingSlotCount) k :=
  X (quiverIncidenceCovectorVar a D x r)

/-- The original pairing polynomial at one shared pairing tag. -/
def quiverIncidencePair (b : QuiverPairingTag a D) :
    MvPolynomial (VertexMixedVar a outgoingSlotCount incomingSlotCount) k :=
  ∑ r, quiverIncidenceVector a D (Sum.inr b) r *
    quiverIncidenceCovector a D (Sum.inr b) r

variable (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
variable (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
  mixedSlotWeight (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i))))

/-- Actual outgoing-arrow coordinates are exactly the local vector incidence variables. -/
theorem outgoingIncidenceVar_eq (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D)
    (r : Fin (a (Sum.elim Sigma.fst Sigma.fst x))) :
    quiverVertexVarEquiv a ⟨Sum.inr (quiverOutgoingIncidenceEquiv a D hD hdeg x),
      Fin.cast (congrArg a (quiverOutgoingIncidenceEquiv_source a D hD hdeg x).symm) r⟩ =
        quiverIncidenceVectorVar a D x r := by
  rcases x with ⟨i, b, u⟩ | ⟨i, p⟩
  · change (⟨⟨i, Sum.inl (outgoingSlotEquiv i
      ((outgoingSlotEquiv i).symm ((D i).vectors.get b u)))⟩, r⟩ :
        VertexMixedVar a outgoingSlotCount incomingSlotCount) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · change (⟨⟨i, Sum.inl (outgoingSlotEquiv i
      ((outgoingSlotEquiv i).symm ((D i).pairings.get p).1))⟩, r⟩ :
        VertexMixedVar a outgoingSlotCount incomingSlotCount) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- Actual incoming-arrow coordinates are exactly the local covector incidence variables. -/
theorem incomingIncidenceVar_eq (x : QuiverTargetLeg a D ⊕ QuiverPairingTag a D)
    (r : Fin (a (Sum.elim Sigma.fst Sigma.fst x))) :
    quiverVertexVarEquiv a ⟨Sum.inl (quiverIncomingIncidenceEquiv a D hD hdeg x),
      Fin.cast (congrArg a (quiverIncomingIncidenceEquiv_target a D hD hdeg x).symm) r⟩ =
        quiverIncidenceCovectorVar a D x r := by
  rcases x with ⟨i, b, u⟩ | ⟨i, p⟩
  · change (⟨⟨i, Sum.inr (incomingSlotEquiv i
      ((incomingSlotEquiv i).symm ((D i).covectors.get b u)))⟩, r⟩ :
        VertexMixedVar a outgoingSlotCount incomingSlotCount) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · change (⟨⟨i, Sum.inr (incomingSlotEquiv i
      ((incomingSlotEquiv i).symm ((D i).pairings.get p).2))⟩, r⟩ :
        VertexMixedVar a outgoingSlotCount incomingSlotCount) = _
    rw [Equiv.apply_symm_apply]
    rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Outgoing half-arrow tags commute with transport of both arrow endpoints. -/
theorem outgoingVar_transport (e : ArrowIndex Q) {i j : Q}
    (hs : e.1 = i) (ht : e.2.1 = j) (c : Fin (a i)) :
    (⟨Sum.inr (⟨i, j, hs ▸ ht ▸ e.2.2⟩ : ArrowIndex Q), c⟩ : QuiverRankOneVar a) =
      ⟨Sum.inr e, Fin.cast (congrArg a hs.symm) c⟩ := by
  subst hs ht
  rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Incoming half-arrow tags commute with transport of both arrow endpoints. -/
theorem incomingVar_transport (e : ArrowIndex Q) {i j : Q}
    (hs : e.1 = i) (ht : e.2.1 = j) (r : Fin (a j)) :
    (⟨Sum.inl (⟨i, j, hs ▸ ht ▸ e.2.2⟩ : ArrowIndex Q), r⟩ : QuiverRankOneVar a) =
      ⟨Sum.inl e, Fin.cast (congrArg a ht.symm) r⟩ := by
  subst hs ht
  rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Equal incoming arrows give equal transported half-arrow variables. -/
theorem incomingVar_cast_eq {e f : ArrowIndex Q} (h : e = f) {i : Q}
    (he : e.2.1 = i) (hf : f.2.1 = i) (r : Fin (a i)) :
    (⟨Sum.inl e, Fin.cast (congrArg a he.symm) r⟩ : QuiverRankOneVar a) =
      ⟨Sum.inl f, Fin.cast (congrArg a hf.symm) r⟩ := by
  cases h
  rfl

/-- The routed arrow has exactly the outgoing half-arrow variable of its incidence tag. -/
theorem quiverRoutingOutgoingVar (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D)
    (c : Fin (a (Sum.elim Sigma.fst Sigma.fst x))) :
    (⟨Sum.inr (⟨_, _, quiverRoutingArrow a D hD hdeg x⟩ : ArrowIndex Q), c⟩ :
      QuiverRankOneVar a) =
      ⟨Sum.inr (quiverOutgoingIncidenceEquiv a D hD hdeg x),
        Fin.cast (congrArg a (quiverOutgoingIncidenceEquiv_source a D hD hdeg x).symm) c⟩ := by
  unfold quiverRoutingArrow
  exact outgoingVar_transport a _ _ _ c

/-- The routed arrow has exactly the incoming half-arrow variable of its matched incidence tag. -/
theorem quiverRoutingIncomingVar (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D)
    (r : Fin (a (Sum.elim Sigma.fst Sigma.fst (quiverIncidenceRouting a D hD hdeg x)))) :
    (⟨Sum.inl (⟨_, _, quiverRoutingArrow a D hD hdeg x⟩ : ArrowIndex Q), r⟩ :
      QuiverRankOneVar a) =
      ⟨Sum.inl (quiverIncomingIncidenceEquiv a D hD hdeg
        (quiverIncidenceRouting a D hD hdeg x)), Fin.cast (congrArg a
          (quiverIncomingIncidenceEquiv_target a D hD hdeg _).symm) r⟩ := by
  let e := quiverOutgoingIncidenceEquiv a D hD hdeg x
  have he : quiverIncomingIncidenceEquiv a D hD hdeg
      (quiverIncidenceRouting a D hD hdeg x) = e :=
    (quiverIncomingIncidenceEquiv a D hD hdeg).apply_symm_apply e
  have hs := quiverOutgoingIncidenceEquiv_source a D hD hdeg x
  have ht : e.2.1 =
      Sum.elim Sigma.fst Sigma.fst (quiverIncidenceRouting a D hD hdeg x) :=
    (congrArg (fun z : ArrowIndex Q ↦ z.2.1) he).symm.trans
      (quiverIncomingIncidenceEquiv_target a D hD hdeg _)
  exact (incomingVar_transport a e hs ht r).trans
    (incomingVar_cast_eq a he.symm ht
      (quiverIncomingIncidenceEquiv_target a D hD hdeg _) r)

/-- The actual regrouped rank-one map on an original matrix variable. -/
theorem quiverVertexSubstitution_X (e : ArrowIndex Q) (r : Fin (a e.2.1)) (c : Fin (a e.1)) :
    quiverVertexSubstitution (k := k) a (X (⟨e, r, c⟩ : RepVar a)) =
      X (quiverVertexVarEquiv a ⟨Sum.inl e, r⟩) *
        X (quiverVertexVarEquiv a ⟨Sum.inr e, c⟩) := by
  simp [quiverVertexSubstitution, quiverRankOneSubstitution, rankOneSubstitution]

/-- The actual routed universal arrow becomes its two incidence vectors' outer product. -/
theorem quiverRoutingArrow_rankOne (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) :
    (representationMatrix (A := k) (α := a) ⟨_, _, quiverRoutingArrow a D hD hdeg x⟩).map
      (quiverVertexSubstitution a) =
      Matrix.vecMulVec (quiverIncidenceCovector a D (quiverIncidenceRouting a D hD hdeg x))
        (quiverIncidenceVector a D x) := by
  funext r c
  change quiverVertexSubstitution a
    (X (⟨⟨_, _, quiverRoutingArrow a D hD hdeg x⟩, r, c⟩ : RepVar a)) = _
  rw [quiverVertexSubstitution_X]
  change X _ * X _ = X _ * X _
  congr 1
  · congr 1
    rw [quiverRoutingIncomingVar, incomingIncidenceVar_eq]
  · congr 1
    rw [quiverRoutingOutgoingVar, outgoingIncidenceVar_eq]

variable (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)

/-- Every routed universal path has its exact endpoint rank-one image and internal factors. -/
theorem quiverBracketLegPath_rankOne (l : QuiverSourceLeg a D) :
    (universalPathMatrix (R := k) a (quiverBracketLegPath a D hD hdeg height hh l)).map
      (quiverVertexSubstitution a) =
      (quiverBracketLegChain a D hD hdeg height hh l).pairProduct
        (quiverIncidencePair (k := k) a D) • Matrix.vecMulVec
          (quiverIncidenceCovector a D
            (Sum.inl (quiverBracketLegEquiv a D hD hdeg height hh l)))
          (quiverIncidenceVector a D (Sum.inl l)) := by
  let A := fun i j (e : i ⟶ j) ↦
    (representationMatrix (A := k) (α := a) ⟨i, j, e⟩).map
      (quiverVertexSubstitution a).toRingHom
  have hA (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) :
      matrixPathValue a A (Path.cons Path.nil (quiverRoutingArrow a D hD hdeg x)) =
        Matrix.vecMulVec
          (quiverIncidenceCovector a D (quiverIncidenceRouting a D hD hdeg x))
          (quiverIncidenceVector a D x) := by
    simp only [matrixPathValue, Matrix.mul_one]
    exact quiverRoutingArrow_rankOne a D hD hdeg x
  change (matrixPathValue a _ (quiverBracketLegPath a D hD hdeg height hh l)).map
    (quiverVertexSubstitution a).toRingHom = _
  rw [matrixPathValue_map]
  exact RoutingChain.matrixPathValue_rankOne a A Sigma.fst Sigma.fst Sigma.fst
    (fun x ↦ Path.cons Path.nil (quiverRoutingArrow a D hD hdeg x))
    (quiverIncidenceVector a D) (quiverIncidenceCovector a D) hA
    (quiverBracketLegChain a D hD hdeg height hh l)

/-- Multiplying the internal factors of all routed paths recovers every pairing once. -/
theorem prod_quiverBracketLegChain_pairProduct :
    (∏ l, (quiverBracketLegChain a D hD hdeg height hh l).pairProduct
      (quiverIncidencePair (k := k) a D)) = ∏ b, quiverIncidencePair (k := k) a D b :=
  prod_routing_pairProduct_of_rank (quiverIncidenceRouting a D hD hdeg)
    (fun b ↦ height b.1) (quiverIncidenceRouting_height a D hD hdeg height hh) _

end Quiver.RepSpace.Spanning
