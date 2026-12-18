/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeConnectingCertificate
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalReduction
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeInjective
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import AFPublic.StretchedLRFiniteness.Skeleton.StabilityInterface
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableNegativeOpposite
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeCharacterProperties
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The coefficient-three minimum-degree bound -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

private def reverseQuiver (Q : FiniteAcyclicQuiver) : FiniteAcyclicQuiver where
  Vertex := Q.Vertexᵒᵖ
  quiver := inferInstance
  vertices := inferInstance
  arrows := inferInstance
  height i := Finset.univ.sup Q.height - Q.height i.unop
  increasing := isAcyclicBy_opposite (height := Q.height) Q.increasing

private def reversePair (p : Pair) : Pair :=
  ⟨reverseQuiver p.quiver, fun i => p.target i.unop, fun i => p.source i.unop⟩

private theorem reverse_primitive {Q : Type} {a : Q → ℕ} (h : PrimitiveDimension a) :
    PrimitiveDimension (fun i : Qᵒᵖ => a i.unop) := by
  constructor
  · intro he
    exact h.1 (funext fun i => congrFun he (Opposite.op i))
  · rintro n ⟨d, hd⟩
    exact h.2 n ⟨fun i => d (Opposite.op i), funext fun i => congrFun hd (Opposite.op i)⟩

private theorem reverse_reduced (p : Pair) (hp : p.IsReduced) : (reversePair p).IsReduced := by
  rcases hp with ⟨hs, ha, hb, hpa, hpb, hga, hsa, hgb, hsb⟩
  have ht := StableNegativePair.opposite (height := p.quiver.height) p.quiver.increasing
    ((pair_isStableNegative_iff_shared p).mp hs)
  have hw : eulerWeightRight (fun i : p.quiver.Vertexᵒᵖ => p.source i.unop) =
      fun i => -eulerWeightLeft p.source i.unop := by
    rw [eulerWeightLeft_eq_coordLeftEulerWeight]
    exact funext fun i => eulerWeightRight_op p.source i.unop
  have hw' : eulerWeightLeft (fun i : p.quiver.Vertexᵒᵖ => p.target i.unop) =
      fun i => -eulerWeightRight p.target i.unop := by
    rw [eulerWeightLeft_eq_coordLeftEulerWeight]
    exact funext fun i => coordLeftEulerWeight_op p.target i.unop
  refine ⟨(pair_isStableNegative_iff_shared _).mpr ht, fun i => hb i.unop, fun i => ha i.unop,
    reverse_primitive hpb, reverse_primitive hpa, ?_, ?_, ?_, ?_⟩
  · unfold unitGcdOne
    exact hw.symm ▸ (characterGcdOne_opposite_iff _ _).mpr hgb
  · unfold unitSquarefree
    exact hw.symm ▸ (characterSquarefree_opposite_iff _ _).mpr hsb
  · exact hw'.symm ▸ (characterGcdOne_opposite_iff _ _).mpr hga
  · exact hw'.symm ▸ (characterSquarefree_opposite_iff _ _).mpr hsa

/-- Quiver reversal with the dimensions exchanged preserves reducedness. -/
theorem reciprocalPair_reduced (p : Pair) (hp : p.IsReduced) : (reciprocalPair p).IsReduced :=
  reverse_reduced p hp

private theorem source_certificate_of_le (p : Pair) (hp : p.IsReduced)
    (hk : p.coeff = 3) (hle : p.source ≤ p.target) :
    Nonempty (AffineConnectingCertificate p.sourceDegree 3) := by
  rcases p with ⟨Q, a, b⟩
  change a ≤ b at hle
  obtain ⟨c, rfl⟩ := exists_add_of_le hle
  exact connecting_certificate_injective hp hk

/-- A connecting certificate exists in at least one orientation, without any
additional realization or terminal-model assumptions. -/
theorem connecting_certificate_three (p : Pair) (hp : p.IsReduced) (hk : p.coeff = 3) :
    Nonempty (AffineConnectingCertificate p.sourceDegree p.coeff) ∨
      Nonempty (AffineConnectingCertificate p.targetDegree p.coeff) := by
  rw [hk]
  rcases (detIrreducible_and_comparable_of_reduced_small_coefficient p hp hk.le).2 with h | h
  · exact Or.inl (source_certificate_of_le p hp hk h)
  · right
    have hc : (reversePair p).coeff = p.coeff :=
      circ_opposite_of_acyclic (height := p.quiver.height) p.quiver.increasing p.source p.target
    have hd : (reversePair p).sourceDegree = p.targetDegree :=
      congrArg Int.toNat (eulerDegree_opposite p.target)
    rw [← hd]
    exact source_certificate_of_le _ (reverse_reduced p hp) (hc.trans hk) (fun i => h i.unop)

/-- The coefficient-three minimum-degree bound on every reduced pair. -/
theorem reduced_coefficient_three_minDegree (p : Pair) (hp : p.IsReduced) (hk : p.coeff = 3) :
    min p.sourceDegree p.targetDegree ≤ 2 :=
  reduced_coefficient_three_minDegree_of_connecting_certificate p hk
    (connecting_certificate_three p hp hk)

/-- The original three-arm N2* inequality at coefficient three. -/
theorem coefficient_three_minDegree (p : ThreeArmPair) (hp : p.toPair.IsStableNegative)
    (hk : p.toPair.coeff = 3) :
    min p.toPair.sourceDegree p.toPair.targetDegree ≤ 2 :=
  coefficient_three_minDegree_of_irreducible_connecting
    (fun q hq hqk _ _ _ => connecting_certificate_three q hq hqk) p hp hk

/-- For coefficient three only the case of reciprocal degree exactly two
can require a new source bound. -/
theorem terminalSourceDegreeBound_three_of_target_two {B : ℕ}
    (h : ∀ p : ThreeArmPair, p.toPair.IsStableNegative → p.toPair.coeff = 3 →
      p.toPair.targetDegree = 2 → p.toPair.sourceDegree ≤ B) :
    TerminalSourceDegreeBound 3 (max 2 B) := by
  intro p hp hk
  have hm := coefficient_three_minDegree p hp hk
  have ht : 1 < p.toPair.targetDegree :=
    Int.lt_toNat.mpr (by simpa using hp.2.2.2.2)
  rcases min_le_iff.mp hm with hs | hs
  · exact hs.trans (le_max_left _ _)
  · exact (h p hp hk (by lia)).trans (le_max_right _ _)

end StretchedLRFiniteness.Skeleton
