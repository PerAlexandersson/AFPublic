/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedUnramified
public import AFPublic.StretchedLRFiniteness.Skeleton.SourceRestriction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedSwap
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.IndependentPair
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Critical graphs in both orientations

In `factors-proposition-3`, when the graph difference is surjective,
its kernel is nonzero. We use the extension of the first subrepresentation
in place of the extension of the first quotient.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

private def reverseEntries :
    VIdx b b ⊕ ChartVar a b ⊕ ChartVar b c ↪
      ChartVar b c ⊕ FreeGraphVar (OrderedExtra a b c) a b where
  toFun
    | .inl m => .inr (.inl (.inl m))
    | .inr (.inl (.inl g)) => .inr (.inr (.inl g))
    | .inr (.inl (.inr (.inl u))) => .inr (.inr (.inr (.inl u)))
    | .inr (.inl (.inr (.inr (.inl v)))) => .inr (.inr (.inr (.inr v)))
    | .inr (.inl (.inr (.inr (.inr x)))) => .inr (.inl (.inr (.inl x)))
    | .inr (.inr (.inl h)) => .inl (.inl h)
    | .inr (.inr (.inr (.inl l))) => .inl (.inr (.inl l))
    | .inr (.inr (.inr (.inr (.inl s)))) => .inl (.inr (.inr (.inl s)))
    | .inr (.inr (.inr (.inr (.inr t)))) => .inr (.inl (.inr (.inr (.inl t))))
  inj' := by
    rintro (m | ((g | (u | (v | x))) | (h | (l | (s | t)))))
      (n | ((i | (j | (k | y))) | (r | (e | (d | f))))) <;> simp

/-- Deleting the first source extension leaves independent coordinates. -/
theorem independent_source_entries (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι))
    (h : GenericCriticalMark ι p.firstMark) :
    AlgebraicIndependent ℂ ((orderedPtEquiv.symm p ∘ swapFlags) ∘ fixedEntries) := by
  let z := orderedPtEquiv.symm p ∘ swapFlags
  obtain ⟨hab, hbc, _⟩ := ordered_count_of_generic_critical hp.1.1 hk p h
  obtain ⟨hr, hl⟩ := ordered_flags_with_extras ι p hp.1.1 hk h
  obtain ⟨f, hf, he⟩ := swapped_equation p hp hk ι h
  obtain ⟨T, ht, hT, hprim⟩ :=
    exists_primitive_source_partner (OrderedExtra a b c) hp ha hb hab ι hir
  refine independent_of_extension z hbc (hl.comp Sum.inl Sum.inl_injective) hr hf he
    (rename Sum.swap (determinantPolynomial ι)) (rename swapFlags.symm (orderedFirstPoly ι))
    (fun z ↦ swapped_evaluation ι z) T ht hT.ne_zero hprim ?_
  unfold z
  rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact orderedFirstPoly_vanish ι h

/-- A nonzero image suffices for independence of the second diagonal pair in standard rank
position. -/
theorem second_mark_independent_of_image (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (hb : b ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι))
    (h : GenericCriticalMark ι p.firstMark) (hM : ∀ i, (p.M i).det ≠ 0) :
    AlgebraicIndependent ℂ (markPair p.secondMark) := by
  by_cases hc : c ≠ 0
  · exact second_mark_independent p hp hk hb hc ι hir h hM
  have ha : a ≠ 0 := by
    intro he
    apply hp.1.source_ne_target
    change a + b = b + c
    rw [he, not_ne_iff.mp hc, zero_add, add_zero]
  obtain ⟨hab, hbc, _⟩ := ordered_count_of_generic_critical hp.1.1 hk p h
  have hi := independent_source_entries p hp hk ha hb ι hir h
  have hh := hi.comp reverseEntries reverseEntries.injective
  apply independent_chartMap_pair (chartPtEquiv.symm p.otherSrc)
    (chartPtEquiv.symm p.otherTgt) hab hbc
  apply p.independent_other_flags hM
  convert hh using 1
  funext j
  rcases j with m | ((g | (u | (v | x))) | (r | (l | (s | t)))) <;> rfl

/-- A nonzero image suffices for nonvanishing of the second determinant in standard rank
position. -/
theorem second_mark_unramified_of_image (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (hb : b ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι))
    (h : GenericCriticalMark ι p.firstMark) (hM : ∀ i, (p.M i).det ≠ 0) :
    aeval (markPair p.secondMark) (determinantPolynomial ι) ≠ 0 :=
  fun hz ↦ hir.ne_zero
    ((second_mark_independent_of_image p hp hk hb ι hir h hM).eq_zero_of_aeval_eq_zero _ hz)

end StretchedLRFiniteness.Skeleton
