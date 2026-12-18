/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverIncidenceRankOne
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.BracketAlternation
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathGrading
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverPathStrands
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.OrderedPathContraction
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.QuiverCharacters

/-!
# Exact equality of the original contraction and its routed paths

## Main declarations

* `orderedQuiverPathContraction_rankOne`
* `eq_orderedQuiverPathContraction`
* `coeff_det_quiverPathMatrix`
* `quiverContraction_mem_pathDeterminantSpan`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] (a : Q → ℕ)
variable (D : ∀ i, MixedContraction (a i) (outgoingSlotCount i) (incomingSlotCount i))

/-- The incidence pairing is the literal original mixed pairing with its vertex tag. -/
theorem quiverIncidencePair_eq_rename (b : QuiverPairingTag a D) :
    quiverIncidencePair (k := k) a D b =
      rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount b.1)
        (mixedPairing ((D b.1).pairings.get b.2).1 ((D b.1).pairings.get b.2).2) := by
  rcases b with ⟨i, p⟩
  simp only [quiverIncidencePair, mixedPairing, map_sum, map_mul, rename_X,
    quiverIncidenceVector, quiverIncidenceCovector, quiverIncidenceVectorVar,
    quiverIncidenceCovectorVar, vertexMixedVarInclusion]
  rfl

/-- Source incidence columns recover exactly the frozen vector bracket. -/
theorem quiverIncidenceVector_det (b : QuiverSourceBlock a D) :
    Matrix.det (fun r c : Fin (a b.1) ↦
      quiverIncidenceVector (k := k) a D (Sum.inl ⟨b.1, b.2, c⟩) r) =
      rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount b.1)
        (mixedVectorDet ((D b.1).vectors.get b.2)) := by
  let F := rename (R := k)
    (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount b.1)
  let A : Matrix (Fin (a b.1)) (Fin (a b.1))
      (MvPolynomial (MixedVar (a b.1) (outgoingSlotCount b.1) (incomingSlotCount b.1)) k) :=
    fun r c ↦ X (Sum.inl ((D b.1).vectors.get b.2 c), r)
  have he : A.map F.toRingHom = fun r c : Fin (a b.1) ↦
      quiverIncidenceVector (k := k) a D (Sum.inl ⟨b.1, b.2, c⟩) r :=
    funext fun r ↦ funext fun c ↦ rename_X _ _
  exact (congrArg Matrix.det he).symm.trans (RingHom.map_det F.toRingHom A).symm

/-- Target incidence columns recover the frozen covector bracket by determinant transposition. -/
theorem quiverIncidenceCovector_det (b : QuiverTargetBlock a D) :
    Matrix.det (fun r c : Fin (a b.1) ↦
      quiverIncidenceCovector (k := k) a D (Sum.inl ⟨b.1, b.2, c⟩) r) =
      rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount b.1)
        (mixedCovectorDet ((D b.1).covectors.get b.2)) := by
  let F := rename (R := k)
    (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount b.1)
  let A : Matrix (Fin (a b.1)) (Fin (a b.1))
      (MvPolynomial (MixedVar (a b.1) (outgoingSlotCount b.1) (incomingSlotCount b.1)) k) :=
    fun r c ↦ X (Sum.inr ((D b.1).covectors.get b.2 r), c)
  let B : Matrix (Fin (a b.1)) (Fin (a b.1))
      (MvPolynomial (VertexMixedVar a outgoingSlotCount incomingSlotCount) k) :=
    fun r c ↦ quiverIncidenceCovector (k := k) a D (Sum.inl ⟨b.1, b.2, c⟩) r
  have he : A.map F.toRingHom = B.transpose :=
    funext fun r ↦ funext fun c ↦ rename_X _ _
  exact ((Matrix.det_transpose B).symm.trans (congrArg Matrix.det he).symm).trans
    (RingHom.map_det F.toRingHom A).symm

private theorem prod_list_get {A M : Type*} [CommMonoid M] (L : List A) (F : A → M) :
    (L.map F).prod = ∏ i : Fin L.length, F (L.get i) := by
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

/-- Grouping the literal pairings and brackets by vertex gives the original contraction product. -/
theorem quiverContraction_product_factors :
    (∏ b, quiverIncidencePair (k := k) a D b) *
      (∏ b : QuiverSourceBlock a D, Matrix.det (fun r c : Fin (a b.1) ↦
        quiverIncidenceVector a D (Sum.inl ⟨b.1, b.2, c⟩) r)) *
      (∏ b : QuiverTargetBlock a D, Matrix.det (fun r c : Fin (a b.1) ↦
        quiverIncidenceCovector a D (Sum.inl ⟨b.1, b.2, c⟩) r)) =
      ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
        (mixedContractionPolynomial (D i)) := by
  simp only [quiverIncidencePair_eq_rename, quiverIncidenceVector_det,
    quiverIncidenceCovector_det, Fintype.prod_sigma, mixedContractionPolynomial,
    map_mul, map_list_prod, List.map_map, Function.comp_def, Finset.prod_mul_distrib]
  simp_rw [prod_list_get]

variable (hD : ∀ i, mixedContractionPolynomial (k := k) (D i) ≠ 0)
variable (hdeg : ∀ i, (mixedContractionPolynomial (k := k) (D i)).IsWeightedHomogeneous
  mixedSlotWeight (squarefreeExponent (Fin (outgoingSlotCount i) ⊕ Fin (incomingSlotCount i))))
variable (height : Q → ℕ) (hh : ∀ i j : Q, (i ⟶ j) → height i < height j)
variable [DecidableEq Q]

/-- The ACTUAL rank-one image of the routed path contraction is the original local product. -/
theorem orderedQuiverPathContraction_rankOne :
    quiverVertexSubstitution (k := k) a
      (orderedPathContraction a (quiverPathStrandData a D hD hdeg height hh)) =
      ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
        (mixedContractionPolynomial (D i)) := by
  classical
  let G := quiverPathStrandData a D hD hdeg height hh
  let pair := fun l ↦ (quiverBracketLegChain a D hD hdeg height hh l).pairProduct
    (quiverIncidencePair (k := k) a D)
  let v := fun (b : QuiverSourceBlock a D) (u r : Fin (a b.1)) ↦
    quiverIncidenceVector (k := k) a D (Sum.inl ⟨b.1, b.2, u⟩) r
  let w := fun (b : QuiverTargetBlock a D) (u r : Fin (a b.1)) ↦
    quiverIncidenceCovector (k := k) a D (Sum.inl ⟨b.1, b.2, u⟩) r
  have hp (s : QuiverSourceLeg a D) (r : Fin (a (G.targetVertex (G.target s))))
      (c : Fin (a (G.sourceVertex (G.source s)))) :
      quiverVertexSubstitution a (universalPathMatrix a (G.path s) r c) =
        pair s * quiverIncidenceCovector a D
          (Sum.inl (quiverBracketLegEquiv a D hD hdeg height hh s)) r *
          quiverIncidenceVector a D (Sum.inl s) c := by
    have he := congrFun
      (congrFun (quiverBracketLegPath_rankOne a D hD hdeg height hh s) r) c
    change quiverVertexSubstitution a (universalPathMatrix a (G.path s) r c) =
      pair s * (quiverIncidenceCovector a D
        (Sum.inl (quiverBracketLegEquiv a D hD hdeg height hh s)) r *
        quiverIncidenceVector a D (Sum.inl s) c) at he
    exact he.trans (mul_assoc _ _ _).symm
  have h : quiverVertexSubstitution a (orderedPathContraction a G) =
      (∏ s, pair s) * (∏ b, Matrix.det (fun r c ↦ v b c r)) *
        (∏ b, Matrix.det (fun r c ↦ w b c r)) := by
    unfold orderedPathContraction
    simp only [map_sum, map_mul, map_prod, map_intCast]
    simp_rw [hp]
    exact ordered_rankOne_alternation (fun b : QuiverSourceBlock a D ↦ a b.1)
      (fun b : QuiverTargetBlock a D ↦ a b.1)
      (quiverSourceCoordinates a D)
      ((quiverBracketLegEquiv a D hD hdeg height hh).trans
        (quiverTargetCoordinates a D))
      v w pair
  dsimp only [pair] at h
  rw [prod_quiverBracketLegChain_pairProduct] at h
  exact h.trans (quiverContraction_product_factors a D)

/-- Rank-one injectivity identifies the original multilinear polynomial
with its constructed path contraction. -/
theorem eq_orderedQuiverPathContraction {f : MvPolynomial (RepVar a) k}
    (hf : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (hPhi : quiverVertexSubstitution a f =
      ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
        (mixedContractionPolynomial (D i))) :
    f = orderedPathContraction a (quiverPathStrandData a D hD hdeg height hh) := by
  apply quiverVertexSubstitution_injective_multilinear a hf
    (orderedQuiverPathContraction_isWeightedHomogeneous a D hD hdeg height hh)
  exact hPhi.trans (orderedQuiverPathContraction_rankOne a D hD hdeg height hh).symm

/-- The original contraction is the EXACT squarefree coefficient of the constructed path matrix. -/
theorem coeff_det_quiverPathMatrix {f : MvPolynomial (RepVar a) k}
    (hf : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (hPhi : quiverVertexSubstitution a f =
      ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
        (mixedContractionPolynomial (D i))) :
    (Matrix.det (taggedPathMatrix (R := k) a (quiverPathStrandData a D hD hdeg height hh))).coeff
      (squarefreeExponent (QuiverSourceLeg a D)) = f := by
  rw [coeff_det_taggedPathMatrix_ordered]
  exact (eq_orderedQuiverPathContraction a D hD hdeg height hh hf hPhi).symm

/-- Interpolation turns the ORIGINAL contraction into a span of its actual path determinants. -/
theorem quiverContraction_mem_pathDeterminantSpan [Infinite k] {f : MvPolynomial (RepVar a) k}
    (hf : f.IsWeightedHomogeneous arrowWeight (squarefreeExponent (ArrowIndex Q)))
    (hPhi : quiverVertexSubstitution a f =
      ∏ i, rename (vertexMixedVarInclusion a outgoingSlotCount incomingSlotCount i)
        (mixedContractionPolynomial (D i))) :
    f ∈ pathDeterminantSpan (k := k) a (quiverPathStrandData a D hD hdeg height hh) := by
  rw [eq_orderedQuiverPathContraction a D hD hdeg height hh hf hPhi]
  exact orderedPathContraction_mem_span a _

end Quiver.RepSpace.Spanning
