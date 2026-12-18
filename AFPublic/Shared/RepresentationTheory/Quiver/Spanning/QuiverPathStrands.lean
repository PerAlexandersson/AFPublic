/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverRouting
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathDeterminantCoefficient
import Mathlib.Tactic

/-!
# Canonical path strands from actual contraction incidences

## Main declarations

* `quiverPathStrandData`
* `quiverPathStrandData_sourceLeg`
* `quiverPathStrandData_targetLeg`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

/-- The fiber of a dependent coordinate space over one block is its coordinate type. -/
def sigmaCoordinateFiber {I : Type*} (F : I → Type*) (b : I) :
    {s : Sigma F // s.1 = b} ≃ F b where
  toFun s := s.property ▸ s.val.2
  invFun r := ⟨⟨b, r⟩, rfl⟩
  left_inv s := by rcases s with ⟨⟨i, r⟩, h⟩; dsimp at h; subst b; rfl
  right_inv r := rfl

/-- Transport an explicitly indexed coordinate space to its ordered fibers. -/
def coordinateFiberEquiv {S I : Type*} {F : I → Type*} (e : S ≃ Sigma F) (b : I) :
    {s : S // (e s).1 = b} ≃ F b :=
  (e.subtypeEquivOfSubtype (p := fun s ↦ s.1 = b)).trans (sigmaCoordinateFiber F b)

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))

/-- Source determinant blocks retain their original vertex and list position. -/
abbrev QuiverSourceBlock := Σ i, Fin (D i).vectors.length

/-- Target determinant blocks retain their original vertex and list position. -/
abbrev QuiverTargetBlock := Σ i, Fin (D i).covectors.length

/-- Source-leg numbering is exactly the frozen determinant-column order. -/
def quiverSourceCoordinates : QuiverSourceLeg a D ≃ Σ b : QuiverSourceBlock a D, Fin (a b.1)
    where
  toFun s := ⟨⟨s.1, s.2.1⟩, s.2.2⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv s := by rcases s with ⟨i, b, r⟩; rfl
  right_inv s := by rcases s with ⟨⟨i, b⟩, r⟩; rfl

/-- Target-leg numbering is exactly the frozen determinant-row order. -/
def quiverTargetCoordinates : QuiverTargetLeg a D ≃ Σ b : QuiverTargetBlock a D, Fin (a b.1)
    where
  toFun s := ⟨⟨s.1, s.2.1⟩, s.2.2⟩
  invFun s := ⟨s.1.1, s.1.2, s.2⟩
  left_inv s := by rcases s with ⟨i, b, r⟩; rfl
  right_inv s := by rcases s with ⟨⟨i, b⟩, r⟩; rfl

variable (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
variable (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
  mixedSlotWeight (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i))))
variable (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)

/-- The actual local pairings assemble into path strands with the prescribed bracket orders.
Both large matrix indices are source-leg labels, absorbing the path-matching sign. -/
def quiverPathStrandData :
    PathStrandData a (QuiverSourceLeg a D) (QuiverSourceBlock a D) (QuiverTargetBlock a D) where
  source s := (quiverSourceCoordinates a D s).1
  target s := (quiverTargetCoordinates a D (quiverBracketLegEquiv a D hD hdeg height hh s)).1
  sourceVertex := Sigma.fst
  targetVertex := Sigma.fst
  sourceCoordinate := coordinateFiberEquiv (quiverSourceCoordinates a D)
  targetCoordinate := coordinateFiberEquiv
    ((quiverBracketLegEquiv a D hD hdeg height hh).trans (quiverTargetCoordinates a D))
  path := quiverBracketLegPath a D hD hdeg height hh

/-- The routed source coordinate agrees exactly with its original bracket leg. -/
theorem quiverPathStrandData_sourceLeg (s : QuiverSourceLeg a D) :
    PathStrandData.sourceLeg a (quiverPathStrandData a D hD hdeg height hh) s = s.2.2 := rfl

/-- The routed target coordinate agrees exactly with the matched original bracket leg. -/
theorem quiverPathStrandData_targetLeg (s : QuiverSourceLeg a D) :
    PathStrandData.targetLeg a (quiverPathStrandData a D hD hdeg height hh) s =
      (quiverBracketLegEquiv a D hD hdeg height hh s).2.2 := rfl

end Quiver.RepSpace.Spanning
