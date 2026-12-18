/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTerminalReduction
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalBoundaryPairStep
import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
import AFPublic.StretchedLRFiniteness.Skeleton.FreshSupportDeletion
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.NumericalNoBoundaryCertificates
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Two-sided numerical termination after the independent soundness audit -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

local instance twoSidedNumericalTerminalOppositeVertices {X : Type} [Fintype X] : Fintype Xᵒᵖ :=
  Fintype.ofEquiv X Opposite.equivToOpposite
local instance twoSidedNumericalTerminalOppositeArrows {Q : Type} [Quiver.{0} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (i j : Qᵒᵖ) : Fintype (i ⟶ j) := by
  change Fintype (j.unop ⟶ i.unop)ᵒᵖ
  infer_instance

/-- The companion stops only when both chosen full numerical opens have no boundary divisor. -/
abbrev TwoSidedNumericalTerminalCertificate (p : Pair) :=
  NumericalTerminalCertificate p × NumericalTerminalCertificate (reciprocalPair p)

private theorem twoSided_numerical_step_of_sincere (p : Pair) (M : FreshReductionState p)
    (ha : Sincere p.source) (hb : Sincere p.target)
    (hpa : IsPrimitiveDimension p.source) (hpb : IsPrimitiveDimension p.target) {D : ℕ}
    (hsmall : SmallerLRDegreeBound p.coeff D)
    (halarge : 1 + ((p.coeff : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree p.source)
    (hblarge : 1 + ((p.coeff : ℤ) - 1) ^ 2 * ((D : ℤ) - 1) < eulerDegree p.target) :
    (p.IsReduced ∧ Nonempty (TwoSidedNumericalTerminalCertificate p)) ∨
    ∃ q : Pair, FreshReductionState q ∧ q.coeff = p.coeff ∧
      p.sourceDegree ≤ q.sourceDegree ∧ p.targetDegree ≤ q.targetDegree ∧
      Fintype.card q.quiver.Vertex < Fintype.card p.quiver.Vertex := by
  classical
  have h := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  obtain ⟨x, hx⟩ := h.2.2.2.1.exists_point
  obtain ⟨C⟩ := exists_numericalEulerCharacter p.quiver.increasing p.source p.target ha hpb
    ⟨_, hx⟩
  by_cases hboundary : HasDivisorialComplement
      {B : CoordRep ℂ p.quiver.Vertex p.target | IsSemistable C.character B}
  · obtain ⟨f, hf, hmiss⟩ := hboundary
    exact Or.inr (exists_smaller_pair_of_numerical_boundary p M hb hpb C f hf hmiss)
  have N := M.reciprocal
  have hop := (pair_isStableNegative_iff_shared (reciprocalPair p)).mp N.stable_negative
  obtain ⟨y, hy⟩ := hop.2.2.2.1.exists_point
  have hpaop : IsPrimitiveDimension (reciprocalPair p).target := by
    refine ⟨?_, ?_⟩
    · intro hz
      exact hpa.1 (funext fun i ↦ congrFun hz (Opposite.op i))
    · rintro n ⟨d, hd⟩
      exact hpa.2 n ⟨fun i ↦ d (Opposite.op i), funext fun i ↦ congrFun hd (Opposite.op i)⟩
  obtain ⟨Cdual⟩ := exists_numericalEulerCharacter (reciprocalPair p).quiver.increasing
    (reciprocalPair p).source (reciprocalPair p).target (fun i ↦ hb i.unop) hpaop ⟨_, hy⟩
  by_cases hboundaryDual : HasDivisorialComplement
      {B : CoordRep ℂ (reciprocalPair p).quiver.Vertex (reciprocalPair p).target |
        IsSemistable Cdual.character B}
  · obtain ⟨f, hf, hmiss⟩ := hboundaryDual
    obtain ⟨q, hq, hc, hs, ht, hcard⟩ := exists_smaller_pair_of_numerical_boundary
      (reciprocalPair p) N (fun i ↦ ha i.unop) hpaop Cdual f hf hmiss
    refine Or.inr ⟨reciprocalPair q, hq.reciprocal, ?_, ?_, ?_, ?_⟩
    · rw [reciprocalPair_coeff, hc, reciprocalPair_coeff]
    · simpa only [reciprocalPair_sourceDegree, reciprocalPair_targetDegree] using ht
    · simpa only [reciprocalPair_sourceDegree, reciprocalPair_targetDegree] using hs
    · simpa only [reciprocalPair_card] using hcard
  have hgcd := C.gcdOne_of_no_boundary p.quiver.increasing h hboundary
  have hgcdDual := Cdual.gcdOne_of_no_boundary (reciprocalPair p).quiver.increasing
    hop hboundaryDual
  have heq : coordLeftEulerWeight (fun i : p.quiver.Vertexᵒᵖ ↦ p.target i.unop) =
      fun i : p.quiver.Vertexᵒᵖ ↦ -eulerWeightRight p.target i.unop := by
    funext i
    exact coordLeftEulerWeight_op p.target i.unop
  change ∀ f : MvPolynomial (RepVar (fun i : p.quiver.Vertexᵒᵖ ↦ p.source i.unop)) ℂ,
    Irreducible f → ∃ s ∈ semiInvariants ℂ (fun i : p.quiver.Vertexᵒᵖ ↦ p.source i.unop)
      (coordLeftEulerWeight (fun i : p.quiver.Vertexᵒᵖ ↦ p.target i.unop)), ¬ f ∣ s
    at hgcdDual
  rw [heq] at hgcdDual
  have hgcda := (characterGcdOne_opposite_iff (k := ℂ) p.source
    (eulerWeightRight p.target)).mp hgcdDual
  obtain ⟨hsq, hsqb⟩ := h.squarefree_of_large_degrees p.quiver.increasing ha hb hgcda hgcd
    M.all_positive_lr hsmall halarge hblarge
  have heuler : eulerWeightLeft p.source = coordLeftEulerWeight p.source :=
    eulerWeightLeft_eq_coordLeftEulerWeight p.source
  refine Or.inl ⟨⟨M.stable_negative, ha, hb, hpa, hpb, hgcda, hsq, ?_, ?_⟩,
    ⟨⟨⟨C, hboundary⟩, ⟨Cdual, hboundaryDual⟩⟩⟩⟩
  · exact heuler.symm ▸ hgcd
  · exact heuler.symm ▸ hsqb

/-- An explicit uniform threshold; no quotient, same-model transport or Picard input occurs. -/
theorem freshAlgebraicReductionInput_twoSidedNumerical :
    FreshAlgebraicReductionInput TwoSidedNumericalTerminalCertificate := by
  intro k D _hk hD
  let T : ℤ := 1 + ((k : ℤ) - 1) ^ 2 * ((D : ℤ) - 1)
  let R := (max T 1).toNat
  refine ⟨R, ?_⟩
  intro p M hpk hs ht
  have h := (pair_isStableNegative_iff_shared p).mp M.stable_negative
  have hlarge (a : p.quiver.Vertex → ℕ) (hneg : 1 < eulerDegree a)
      (ha : R < (eulerDegree a).toNat) : T < eulerDegree a := by
    have hnonneg : 0 ≤ eulerDegree a := by lia
    have hR : T ≤ (R : ℤ) := by
      change T ≤ ((max T 1).toNat : ℤ)
      rw [Int.toNat_of_nonneg (by lia : 0 ≤ max T 1)]
      exact le_max_left _ _
    have hh : (R : ℤ) < eulerDegree a := by
      have hh' : (R : ℤ) < ((eulerDegree a).toNat : ℤ) := by exact_mod_cast ha
      rwa [Int.toNat_of_nonneg hnonneg] at hh'
    exact hR.trans_lt hh
  have has := hlarge p.source h.2.2.2.2.1 hs
  have hat := hlarge p.target h.2.2.2.2.2 ht
  have hsmall : SmallerLRDegreeBound p.coeff D := by
    intro lam mu nu hpos hlt
    exact hD ⟨lam, mu, nu⟩ hpos (by simpa only [← hpk] using hlt)
  dsimp only [T] at has hat
  rw [← hpk] at has hat
  have hp := h.primitive_of_large_degrees p.quiver.increasing M.all_positive_lr hsmall has hat
  by_cases hb : Sincere p.target
  · have ha : Sincere p.source := by
      intro i
      have hh := h.zero_iff p.quiver.increasing i
      have hbi := hb i
      by_contra hn
      have hai : p.source i = 0 := by lia
      have hbi0 := hh.mp hai
      lia
    exact twoSided_numerical_step_of_sincere p M ha hb hp.1 hp.2 hsmall has hat
  · exact Or.inr (exists_smaller_pair_of_not_sincere p M hb)

end StretchedLRFiniteness.Skeleton
