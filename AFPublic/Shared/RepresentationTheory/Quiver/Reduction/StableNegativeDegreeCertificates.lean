/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeOpposite
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveDegreeStopping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Support equality and both primitive stopping bounds -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
variable [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The two dimensions have exactly the same support. -/
theorem StableNegativePair.zero_iff {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b : Q → ℕ} (h : StableNegativePair k a b) (v : Q) : a v = 0 ↔ b v = 0 := by
  have ha : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ)) < 0 := by
    have hh := h.2.2.2.2.1
    unfold eulerDegree at hh
    lia
  have hop := h.opposite hQ
  have hb : eulerForm Qᵒᵖ (fun i ↦ (b i.unop : ℤ))
      (fun i ↦ (b i.unop : ℤ)) < 0 := by
    have hh := hop.2.2.2.2.1
    unfold eulerDegree at hh
    lia
  obtain ⟨x, hx⟩ := h.2.2.1.exists_point
  obtain ⟨y, hy⟩ := hop.2.2.1.exists_point
  constructor
  · intro hav
    exact stableNegativeSupportInput (k := k) (Q := Qᵒᵖ) _ (isAcyclicBy_opposite hQ)
      _ _ _ hy hb (Opposite.op v) hav
  · intro hbv
    exact stableNegativeSupportInput (k := k) (Q := Q) _ hQ _ _ _ hx ha v hbv

/-- Both dimensions are primitive once both degrees exceed the same smaller-LR bound. -/
theorem StableNegativePair.primitive_of_large_degrees {height : Q → ℕ}
    (hQ : IsAcyclicBy height) {a b : Q → ℕ} (h : StableNegativePair ℂ a b)
    (hLR : AllPositivePairsHaveLRRealizations ℂ Q) {D : ℕ}
    (hsmall : SmallerLRDegreeBound (circ ℂ a b) D)
    (ha : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree a)
    (hb : 1 + ((circ ℂ a b : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree b) :
    IsPrimitiveDimension a ∧ IsPrimitiveDimension b := by
  have hop := h.opposite hQ
  have hLRop := allPositivePairsHaveLRRealizations_opposite hQ hLR
  obtain ⟨x, hx⟩ := h.2.2.2.1.exists_point
  obtain ⟨y, hy⟩ := hop.2.2.2.1.exists_point
  have hneg : eulerForm Q (fun i ↦ (b i : ℤ)) (fun i ↦ (b i : ℤ)) < 0 := by
    have hh := h.2.2.2.2.2
    unfold eulerDegree at hh
    lia
  have hnegop : eulerForm Qᵒᵖ (fun i ↦ (a i.unop : ℤ))
      (fun i ↦ (a i.unop : ℤ)) < 0 := by
    have hh := hop.2.2.2.2.2
    unfold eulerDegree at hh
    lia
  have hleft : leftEulerWeight a = coordLeftEulerWeight a := by
    classical
    exact funext fun i ↦ (coordLeftEulerWeight_eq_eulerForm a i).symm
  have hleftop : leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop) =
      coordLeftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop) := by
    classical
    exact funext fun i ↦ (coordLeftEulerWeight_eq_eulerForm _ i).symm
  have hpb := primitiveDimension_of_large_degree hQ a b
    ⟨_, hleft.symm ▸ hx⟩ hneg hLR hsmall hb
  have hsmallop : SmallerLRDegreeBound
      (circ ℂ (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop)) D := by
    rwa [circ_opposite_of_acyclic hQ]
  have halarge : 1 + ((circ ℂ (fun i : Qᵒᵖ ↦ b i.unop)
      (fun i : Qᵒᵖ ↦ a i.unop) : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) <
      eulerDegree (fun i : Qᵒᵖ ↦ a i.unop) := by
    rwa [circ_opposite_of_acyclic hQ, eulerDegree_opposite]
  have hpaop := primitiveDimension_of_large_degree (isAcyclicBy_opposite hQ)
    (fun i : Qᵒᵖ ↦ b i.unop) (fun i : Qᵒᵖ ↦ a i.unop)
    ⟨_, hleftop.symm ▸ hy⟩ hnegop hLRop hsmallop halarge
  refine ⟨⟨?_, ?_⟩, hpb⟩
  · exact fun ha0 ↦ hpaop.1 (by ext i; simp [ha0])
  · rintro n ⟨d, hd⟩
    exact hpaop.2 n ⟨fun i : Qᵒᵖ ↦ d i.unop, funext fun i ↦ congrFun hd i.unop⟩

end Quiver.RepSpace.Reduction
