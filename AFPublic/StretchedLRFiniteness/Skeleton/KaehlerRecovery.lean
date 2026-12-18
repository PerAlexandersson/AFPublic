/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ClassRecovery
import all AFPublic.StretchedLRFiniteness.Skeleton.FlagRecovery
import all AFPublic.StretchedLRFiniteness.Skeleton.ChartForms
public import AFPublic.Shared.RingTheory.Derivation.KaehlerIntrinsic
import AFPublic.StretchedLRFiniteness.Skeleton.FlagGround
import AFPublic.Shared.RingTheory.Derivation.KaehlerChart
import AFPublic.Shared.RingTheory.Derivation.KaehlerIndependent
import Mathlib.Tactic

/-!
# Kähler differentials on the individual flag fields

For `local-theorem-1` we can count differentials over the field of a flag
before pulling them back to the common solution field. We test regularity
and closedness in the individual fields.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Derivation

variable {N k I : Type} [Field N] [Field k] [Algebra k N]

/-- We count independent regular closed forms over the individual flag field. -/
def HasFlagDifferentials (k : Type) [Field k] [Algebra k N] (z : I → N) (d v : ℕ) : Prop :=
  let L := IntermediateField.adjoin k (Set.range z)
  ∃ (n : ℕ) (ω : Fin n → KaehlerDifferential k L), d ≤ v + n ∧ LinearIndependent k ω ∧
    ∀ i, KaehlerDifferential.ValuativelyRegular (ω i) ∧ KaehlerDifferential.TensorClosed (ω i)

theorem HasFlagDifferentials.chart [CharZero k] [Algebra.EssFiniteType k N]
    {z : I → N} {d v : ℕ} (h : HasFlagDifferentials k z d v) : ChartRecovery k z d v := by
  let L := IntermediateField.adjoin k (Set.range z)
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let _ : Algebra.EssFiniteType L N := Algebra.EssFiniteType.of_comp k L N
  obtain ⟨n, ω, hd, hi, hω⟩ := h
  let α (i : Fin n) := kaehlerEval k N (KaehlerDifferential.map k k L N (ω i))
  refine ⟨Fin n, inferInstance, α, ?_, by simpa only [Fintype.card_fin] using hd⟩
  have hr (i : Fin n) := kaehlerEval_map_regular_closed (K := N) (hω i).1 (hω i).2
  refine ⟨fun i ↦ (hr i).1, fun i ↦ (hr i).2, kaehlerEval_map_independent hi, ?_, ?_⟩
  · exact fun _ hx hz i ↦ kaehlerEval_map_eq_zero z (ω i) hx hz
  · exact fun g hg i _ hx ↦ kaehlerEval_map_conjDeriv z (ω i) g hg hx

/-- The remaining geometric comparison for `local-theorem-1` on the two
terminal charts. The ground field is algebraic over the fixed outputs. -/
def KaehlerRecovery : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (a b c : Q.Vertex → ℕ),
    let p : Pair := ⟨Q, a + b, b + c⟩
    TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff → HasLRSubpairRealizations p →
    InteriorRank p a b c →
    ∀ (N k : Type) [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
      [Algebra ℂ k] [IsScalarTower ℂ k N]
      [Algebra.EssFiniteType k N] [Fact (algebraicClosure k N = ⊥)]
      (z : ChartVar a b → N) (w : ChartVar b c → N),
      FlagDirections (relative k N) z w →
      ∀ (x : RepVar p.source → k) (y : RepVar p.target → k),
      AlgebraicIndependent ℂ (Sum.elim x y) →
      algebraMap k N ∘ x = chartMap z → algebraMap k N ∘ y = chartMap w →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim x y))) k →
      HasFlagDifferentials k z p.sourceDegree (p.coeff - 1) ∧
        HasFlagDifferentials k w p.targetDegree (p.coeff - 1)

/-- The chart count gives all the required contraction identities. -/
theorem KaehlerRecovery.flag (h : KaehlerRecovery) : FlagFormRecovery := by
  rintro ⟨Q, s, t⟩ hterm hp hk hLR a b c hr
  change Q.Vertex → ℕ at a b c
  have hs : s = a + b := hr.source
  have ht : t = b + c := hr.target
  subst s t
  intro N k _ _ _ _ _ _ _ z w hd
  obtain ⟨_, _, x, y, hi, hx, hy⟩ := hd.lift
  obtain ⟨hz, hw⟩ := h Q a b c hterm hp hk hLR hr N k z w hd x y hi hx hy
    (hd.ground_isAlgebraic x y hx hy)
  exact ⟨hz.chart, hw.chart⟩

end StretchedLRFiniteness.Skeleton
