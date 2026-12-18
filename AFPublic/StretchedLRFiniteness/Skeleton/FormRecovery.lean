/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.TraceCompactness
import AFPublic.StretchedLRFiniteness.Skeleton.OrderedForms
import AFPublic.StretchedLRFiniteness.Skeleton.ResidualLabels
public import AFPublic.StretchedLRFiniteness.Skeleton.ReducedIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.InteriorFour
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import Mathlib.Tactic

/-!
# From forms on the residual cover to a direct bound on the smaller degree

The remaining geometric input to `local-theorem-1` and `albanese-theorem-1`
is explicit in `HasResidualForms`. This file does not assert that the
families of forms exist.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open DifferentialModule Derivation Module Quiver.RepSpace

/-- Two families on the same field, indexed by an enumeration of the partners.
The ranks of their evaluations at one partner are bounded by the dimensions
of the two flag varieties. The last two inequalities express degree recovery. -/
def HasResidualForms (p : Pair) (a b c : p.quiver.Vertex → ℕ) (n : ℕ) : Prop :=
  ∃ (k K ρ σ : Type) (_ : Field k) (_ : CharZero k)
    (_ : Field K) (_ : Algebra k K) (_ : Fact (algebraicClosure k K = ⊥))
    (_ : FiniteDimensional K (relative k K))
    (_ : Fintype ρ) (_ : Fintype σ)
    (α : Fin n → ρ → Module.Dual K (Derivation ℤ K K))
    (β : Fin n → σ → Module.Dual K (Derivation ℤ K K))
    (t u : ℕ) (j : Fin n),
    OrderedForms k α t ∧ OrderedForms k β u ∧ MixedForms k α β ∧ MixedForms k β α ∧
    finrank K (formKernel k α {j} ⊓ formKernel k β {j} : Submodule K (Derivation ℤ K K))
      + t + u = finrank K (relative k K) ∧
    t ≤ genericHom a b ℂ ∧ u ≤ genericHom b c ℂ ∧
    p.sourceDegree ≤ p.coeff - 1 + Fintype.card ρ ∧
    p.targetDegree ≤ p.coeff - 1 + Fintype.card σ

/-- The two full numerical opens in the terminal case of `local-theorem-1`.
We allow either orientation without identifying a quiver with its double opposite. -/
def TerminalPresentation (q : Pair) : Prop :=
  ∃ p : Pair, Nonempty (TwoSidedNumericalTerminalCertificate p) ∧ (q = p ∨ q = reciprocalPair p)

/-- The geometric input. All dimensions here refer to a single
interior rank of a reduced pair with LR subpair realizations. -/
def ResidualFormRecovery : Prop :=
  ∀ (p : Pair), TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff →
    HasLRSubpairRealizations p →
    ∀ a b c, InteriorRank p a b c → ∀ x : SolutionLabels p,
      Nonempty (Partner p x) → HasResidualForms p a b c (Nat.card (Partner p x))

/-- The two degree estimates on the flags bound the minimum directly.
For a pair without an interior component use the derivative estimate of Section 5.1. -/
theorem minDegree_le_of_trace_bound (h : ResidualFormRecovery)
    (p : Pair) (hp : p.IsReduced) (hk : 4 ≤ p.coeff)
    (hLR : HasLRSubpairRealizations p) (hterm : TwoSidedNumericalTerminalCertificate p)
    {R : ℕ} (hR : IsTraceBound.{0, 0} (p.coeff - 1) R) :
    min p.sourceDegree p.targetDegree ≤
      max ((p.coeff - 1).choose 2 + 1) (p.coeff - 1 + R) := by
  by_cases hsmall : min p.sourceDegree p.targetDegree ≤ (p.coeff - 1).choose 2 + 1
  · exact hsmall.trans (le_max_left _ _)
  apply le_max_of_le_right
  obtain ⟨q, hq, hi⟩ : ∃ q, (q = p ∨ q = reciprocalPair p) ∧ InteriorMixedComponent q := by
    rcases interior_of_choose_two_lt p hp (lt_of_not_ge hsmall) with hi | hi
    · exact ⟨p, .inl rfl, hi⟩
    exact ⟨_, .inr rfl, hi⟩
  obtain ⟨hrq, hqk, hLRq, hmin⟩ : q.IsReduced ∧ q.coeff = p.coeff ∧
      HasLRSubpairRealizations q ∧
      min q.sourceDegree q.targetDegree = min p.sourceDegree p.targetDegree := by
    rcases hq with rfl | rfl
    · exact ⟨hp, rfl, hLR, rfl⟩
    exact ⟨reciprocalPair_reduced p hp, reciprocalPair_coeff p, hLR.reciprocal,
      by rw [reciprocalPair_sourceDegree, reciprocalPair_targetDegree, min_comm]⟩
  obtain ⟨a, b, c, hr⟩ := exists_interiorRank hrq hi (detIrreducible_of_reduced hrq hLRq)
  obtain ⟨x, _, hne, hcount⟩ := residual_labels q hrq hLRq
  have hf := h q ⟨p, ⟨hterm⟩, hq⟩ hrq (hqk.symm ▸ hk) hLRq a b c hr x hne
  rw [hqk] at hcount
  generalize Nat.card (Partner q x) = n at hf hcount
  obtain ⟨F, K, ρ, σ, _, _, _, _, _, _, _, _, α, β, t, u, j, hα, hβ, hm, hm',
    hpair, _, _, hs, hd⟩ := hf
  rw [← Fintype.card_fin n] at hcount
  have hc := min_card_le_of_partner_bound hα hβ hm hm' j hpair hcount hR
  rw [hqk] at hs hd
  rw [← hmin]
  rcases min_le_iff.mp hc with hleft | hright
  · exact min_le_of_left_le (hs.trans (Nat.add_le_add_left hleft _))
  exact min_le_of_right_le (hd.trans (Nat.add_le_add_left hright _))

/-- Proposition 3.2 follows without a smaller-coefficient hypothesis. -/
theorem reducedMin_of_residual_forms (h : ResidualFormRecovery) :
    ReducedMinDegreeBoundAboveThree := by
  intro k _ hk _
  obtain ⟨R, hR⟩ := exists_trace_bound.{0, 0} (k - 1)
  refine ⟨max ((k - 1).choose 2 + 1) (k - 1 + R), ?_⟩
  rintro p hp rfl hLR ht
  exact minDegree_le_of_trace_bound h p hp hk hLR ht hR

/-- The extension bound follows as well by the existing equivalence. -/
theorem endExtensionBound_of_residual_forms (h : ResidualFormRecovery) : EndExtensionBound :=
  endExtensionBound_iff.mpr (reducedMin_of_residual_forms h)

end StretchedLRFiniteness.Skeleton
