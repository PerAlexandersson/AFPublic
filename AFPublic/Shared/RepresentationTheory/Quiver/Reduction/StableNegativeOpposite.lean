/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalReduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PositiveLROpposite
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedFactor
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Tactic

/-! # Reversal of an arbitrary stable negative pair -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The other Euler character has the same required sign reversal. -/
theorem coordLeftEulerWeight_op (b : Q → ℕ) (i : Q) :
    coordLeftEulerWeight (fun j : Qᵒᵖ ↦ b j.unop) (Opposite.op i) =
      -eulerWeightRight b i := by
  classical
  have hc (j : Q) : Fintype.card (Opposite.op j ⟶ Opposite.op i) =
      Fintype.card (i ⟶ j) := (Fintype.card_congr Quiver.Hom.opEquiv).symm
  have hs : (∑ j : Qᵒᵖ, (Fintype.card (j ⟶ Opposite.op i) : ℤ) * b j.unop) =
      ∑ j : Q, (Fintype.card (i ⟶ j) : ℤ) * b j := by
    calc
      _ = ∑ j : Q, (Fintype.card (Opposite.op j ⟶ Opposite.op i) : ℤ) * b j :=
        (Equiv.sum_comp (Opposite.equivToOpposite (α := Q)) _).symm
      _ = _ := by simp_rw [hc]
  rw [coordLeftEulerWeight, hs, eulerWeightRight_apply]
  ring

/-- Reversal preserves the self-Euler degree. -/
theorem eulerDegree_opposite (a : Q → ℕ) :
    eulerDegree (fun i : Qᵒᵖ ↦ a i.unop) = eulerDegree a := by
  unfold eulerDegree
  rw [eulerForm_opposite_nat]

/-- Acyclic spanning gives the actual reciprocal coefficient equality. -/
theorem circ_opposite_of_acyclic {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (a b : Q → ℕ) :
    circ k (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop) = circ k a b := by
  have hD (c : Q → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := k) c hQ
  have hDop (c : Qᵒᵖ → ℕ) :=
    Spanning.determinantalSpanning_charZero_of_acyclic (k := k) c (isAcyclicBy_opposite hQ)
  exact (circ_eq_circ_opposite
    (circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop) a b).symm

/-- Both generic stability conditions survive, with their roles interchanged. -/
theorem StableNegativePair.opposite {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b : Q → ℕ} (h : StableNegativePair k a b) :
    StableNegativePair k (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop) := by
  classical
  have he := (eulerForm_opposite_nat a b).trans h.1
  have hD := Spanning.determinantalSpanning_charZero_of_acyclic (k := k) a hQ
  have hDop := Spanning.determinantalSpanning_charZero_of_acyclic (k := k)
    (fun i : Qᵒᵖ ↦ b i.unop) (isAcyclicBy_opposite hQ)
  have hc := card_VIdx_sub_card_AIdx a b
  rw [h.1] at hc
  let tau : AIdx a b ≃ VIdx a b := Fintype.equivOfCardEq (by lia)
  have hpos := (circ_pos_iff hD tau).mpr h.2.1
  have hcop := card_VIdx_sub_card_AIdx (fun i : Qᵒᵖ ↦ b i.unop)
    (fun i : Qᵒᵖ ↦ a i.unop)
  rw [he] at hcop
  let tauop : AIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop) ≃
      VIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop) :=
    Fintype.equivOfCardEq (by lia)
  refine ⟨he, (circ_pos_iff hDop tauop).mp ?_, ?_, ?_, ?_, ?_⟩
  · rwa [circ_opposite_of_acyclic hQ]
  · obtain ⟨x, hx⟩ := h.2.2.2.1.exists_point
    apply generically_isDimensionStable_of_exists
    refine ⟨opCoordRep ((arrowCoords b b k).symm x), ?_⟩
    have heq : (fun i : Qᵒᵖ ↦ -coordLeftEulerWeight a i.unop) =
        eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop) :=
      funext fun i ↦ (eulerWeightRight_op a i.unop).symm
    exact heq ▸ isDimensionStable_opCoordRep hx
  · obtain ⟨x, hx⟩ := h.2.2.1.exists_point
    apply generically_isDimensionStable_of_exists
    refine ⟨opCoordRep ((arrowCoords a a k).symm x), ?_⟩
    have heq : (fun i : Qᵒᵖ ↦ -eulerWeightRight b i.unop) =
        coordLeftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop) :=
      funext fun i ↦ (coordLeftEulerWeight_op b i.unop).symm
    exact heq ▸ isDimensionStable_opCoordRep hx
  · simpa only [eulerDegree_opposite] using h.2.2.2.2.2
  · simpa only [eulerDegree_opposite] using h.2.2.2.2.1

end Quiver.RepSpace.Reduction
