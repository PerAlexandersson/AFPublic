/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverRoutingPartition
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathMultidegree
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.OrderedPathContraction
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingWeights
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathStrands

/-!
# Actual arrow multilinearity of routed path contractions

## Main declarations

* `quiverBracketLegPath_degree`
* `sum_quiverBracketLegPath_degree`
* `orderedQuiverPathContraction_isWeightedHomogeneous`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

/-- Transporting both endpoints of an arrow preserves its actual arrow-index label. -/
theorem arrowIndex_transport {Q : Type*} [Quiver Q] {i j i' j' : Q}
    (hs : i = i') (ht : j = j') (e : i ⟶ j) :
    (⟨i', j', hs ▸ ht ▸ e⟩ : ArrowIndex Q) = ⟨i, j, e⟩ := by
  cases hs
  cases ht
  rfl

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))
variable (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
variable (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
  mixedSlotWeight (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i))))

/-- The arrow used by a routing edge has exactly its outgoing incidence label. -/
theorem quiverRoutingArrow_index (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) :
    (⟨_, _, quiverRoutingArrow a D hD hdeg x⟩ : ArrowIndex Q) =
      quiverOutgoingIncidenceEquiv a D hD hdeg x := by
  unfold quiverRoutingArrow
  exact arrowIndex_transport _ _ _

variable (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)

/-- The actual path degree is the sum of the actual arrow labels in its routing chain. -/
theorem quiverBracketLegPath_degree (l : QuiverSourceLeg a D) :
    pathArrowDegree (quiverBracketLegPath a D hD hdeg height hh l) =
      ((quiverBracketLegChain a D hD hdeg height hh l).starts.map
        (fun x ↦ Finsupp.single (quiverOutgoingIncidenceEquiv a D hD hdeg x) 1)).sum := by
  let wt : ∀ {i j : Q}, (i ⟶ j) → ArrowIndex Q →₀ ℕ :=
    fun {i j} e ↦ Finsupp.single (⟨i, j, e⟩ : ArrowIndex Q) 1
  let edge := fun x ↦ Path.cons Path.nil (quiverRoutingArrow a D hD hdeg x)
  have he (x : QuiverSourceLeg a D ⊕ QuiverPairingTag a D) :
      (edge x).addWeight wt = Finsupp.single (quiverOutgoingIncidenceEquiv a D hD hdeg x) 1 := by
    simp only [edge, Path.addWeight_cons, Path.addWeight_nil, wt, zero_add,
      quiverRoutingArrow_index]
  calc
    _ = ((quiverBracketLegChain a D hD hdeg height hh l).starts.map
        (fun x ↦ (edge x).addWeight wt)).sum :=
      RoutingChain.path_addWeight Sigma.fst Sigma.fst Sigma.fst edge wt
        (quiverBracketLegChain a D hD hdeg height hh l)
    _ = _ := congrArg (fun F ↦
      ((quiverBracketLegChain a D hD hdeg height hh l).starts.map F).sum) (funext he)

/-- Summing the constructed path degrees counts every original arrow once. -/
theorem sum_quiverBracketLegPath_degree :
    (∑ l, pathArrowDegree (quiverBracketLegPath a D hD hdeg height hh l)) =
      squarefreeExponent (ArrowIndex Q) := by
  classical
  simp_rw [quiverBracketLegPath_degree]
  calc
    _ = ∑ x, Finsupp.single (quiverOutgoingIncidenceEquiv a D hD hdeg x) 1 :=
      sum_routing_starts_of_rank (quiverIncidenceRouting a D hD hdeg) (fun b ↦ height b.1)
        (quiverIncidenceRouting_height a D hD hdeg height hh) _
    _ = ∑ e : ArrowIndex Q, Finsupp.single e 1 :=
      Equiv.sum_comp (quiverOutgoingIncidenceEquiv a D hD hdeg)
        (fun e : ArrowIndex Q ↦ Finsupp.single e (1 : ℕ))
    _ = _ := by
      ext e
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, squarefreeExponent_apply]

variable [DecidableEq Q]

/-- The routed ordered contraction has precisely the actual arrow-multilinear degree. -/
theorem orderedQuiverPathContraction_isWeightedHomogeneous :
    IsWeightedHomogeneous arrowWeight
      (orderedPathContraction (R := k) a (quiverPathStrandData a D hD hdeg height hh))
      (squarefreeExponent (ArrowIndex Q)) := by
  classical
  let G := quiverPathStrandData a D hD hdeg height hh
  unfold orderedPathContraction
  apply IsWeightedHomogeneous.sum
  intro σ _
  apply IsWeightedHomogeneous.sum
  intro τ _
  have hp := IsWeightedHomogeneous.prod Finset.univ
    (fun s ↦ universalPathMatrix (R := k) a (G.path s)
      (τ (G.target s) (PathStrandData.targetLeg a G s))
      (σ (G.source s) (PathStrandData.sourceLeg a G s)))
    (fun s ↦ pathArrowDegree (G.path s))
    (fun s _ ↦ universalPathMatrix_isWeightedHomogeneous a (G.path s) _ _)
  have hd : (∑ s, pathArrowDegree (G.path s)) = squarefreeExponent (ArrowIndex Q) :=
    sum_quiverBracketLegPath_degree a D hD hdeg height hh
  rw [hd] at hp
  have hc : ((∏ b, ((Equiv.Perm.sign (σ b) : ℤ) : MvPolynomial (RepVar a) k)) *
      (∏ b, ((Equiv.Perm.sign (τ b) : ℤ) : MvPolynomial (RepVar a) k))) =
      C ((∏ b, ((Equiv.Perm.sign (σ b) : ℤ) : k)) *
        (∏ b, ((Equiv.Perm.sign (τ b) : ℤ) : k))) := by
    simp only [map_mul, map_prod, map_intCast]
  rw [hc]
  exact hp.C_mul _

end Quiver.RepSpace.Spanning
