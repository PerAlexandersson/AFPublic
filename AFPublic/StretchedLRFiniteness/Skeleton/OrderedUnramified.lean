/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedExtension
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedSwap
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.IndependentPair
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.Shared.RingTheory.MvPolynomial.GenericDeterminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# A second mark over a general critical mark

For `factors-proposition-3`, the equation of the first mark involves
an extension block that the second mark does not use. Thus the second
mark has an algebraically independent pair of diagonal representations.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

private def secondEntries :
    VIdx b b ⊕ ChartVar a b ⊕ ChartVar b c ↪
      ChartVar a b ⊕ FreeGraphVar (OrderedExtra a b c) b c where
  toFun
    | .inl m => .inr (.inl (.inl m))
    | .inr (.inl (.inl g)) => .inl (.inl g)
    | .inr (.inl (.inr (.inl u))) => .inl (.inr (.inl u))
    | .inr (.inl (.inr (.inr (.inl v)))) => .inl (.inr (.inr (.inl v)))
    | .inr (.inl (.inr (.inr (.inr x)))) => .inr (.inl (.inr (.inl x)))
    | .inr (.inr (.inl h)) => .inr (.inr (.inl h))
    | .inr (.inr (.inr (.inl l))) => .inr (.inr (.inr (.inl l)))
    | .inr (.inr (.inr (.inr (.inl s)))) => .inr (.inr (.inr (.inr s)))
    | .inr (.inr (.inr (.inr (.inr t)))) => .inr (.inl (.inr (.inr (.inl t))))
  inj' := by
    rintro (m | ((g | (u | (v | x))) | (h | (l | (s | t)))))
      (n | ((i | (j | (k | y))) | (r | (e | (d | f))))) <;> simp

/-- The second diagonal pair is algebraically independent in the standard ordered chart when
the difference has nonzero image and nonzero cokernel. -/
theorem second_mark_independent (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (hb : b ≠ 0) (hc : c ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι))
    (h : GenericCriticalMark ι p.firstMark) (hM : ∀ i, (p.M i).det ≠ 0) :
    AlgebraicIndependent ℂ (markPair p.secondMark) := by
  obtain ⟨ha, hbc, _⟩ := ordered_count_of_generic_critical hp.1.1 hk p h
  have hi := independent_fixed_entries p hp hk hb hc ι hir h
  have hh := hi.comp secondEntries secondEntries.injective
  apply independent_chartMap_pair (chartPtEquiv.symm p.otherSrc)
    (chartPtEquiv.symm p.otherTgt) ha hbc
  apply p.independent_other_flags hM
  convert hh using 1
  funext j
  rcases j with m | ((g | (u | (v | x))) | (r | (l | (s | t)))) <;> rfl

/-- The second mark is unramified in the standard ordered chart when
the difference has nonzero image and nonzero cokernel. -/
theorem second_mark_unramified (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (hb : b ≠ 0) (hc : c ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι))
    (h : GenericCriticalMark ι p.firstMark) (hM : ∀ i, (p.M i).det ≠ 0) :
    aeval (markPair p.secondMark) (determinantPolynomial ι) ≠ 0 :=
  fun hz ↦ hir.ne_zero
    ((second_mark_independent p hp hk hb hc ι hir h hM).eq_zero_of_aeval_eq_zero _ hz)

/-- For actual distinct graph solutions in standard rank position,
the second Schofield determinant is nonzero. -/
theorem second_graph_unramified
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (hb : b ≠ 0) (hc : c ≠ 0)
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (hir : Irreducible (determinantPolynomial ι))
    (x z : ChartPt (a + b) (b + c) K) (hx : GenericCriticalMark ι x)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (S : ∀ i, Matrix (Fin (b i)) (Fin (a i)) K)
    (T : ∀ i, Matrix (Fin (c i)) (Fin (b i)) K)
    (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (hM : ∀ i, (M i).det ≠ 0)
    (hD : ∀ i, (z.C i - x.C i).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromRows 1 (T i) * M i * Matrix.fromCols (-S i) 1) :
    aeval (markPair z) (determinantPolynomial ι) ≠ 0 := by
  let p := OrderedPt.recover x z S T M
  obtain ⟨h₁, h₂⟩ := OrderedPt.recover_framed x z S T M hM hD he
  have hf : GenericCriticalMark ι p.firstMark := by
    unfold GenericCriticalMark
    rw [show framedCoords p.firstMark = _ from h₁]
    exact hx
  have hs := second_mark_unramified p hp hk hb hc ι hir hf hM
  rw [markPair_eq, show framedCoords p.secondMark = _ from h₂, ← markPair_eq] at hs
  exact hs

local notation "I" => ChartVar b c ⊕ ChartVar a b ⊕ OrderedExtra a b c

/-- Reversing the order of the flag blocks leaves one irreducible equation. -/
theorem swapped_equation (p : OrderedPt a b c K)
    (hp : Pair.IsReduced ⟨Q, a + b, b + c⟩) (hk : 1 < circ ℂ (a + b) (b + c))
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c)) (h : GenericCriticalMark ι p.firstMark) :
    ∃ f : MvPolynomial I ℂ, Irreducible f ∧
      ∀ g, aeval (orderedPtEquiv.symm p ∘ swapFlags) g = 0 ↔ f ∣ g := by
  obtain ⟨_, _, _, f, hf, he⟩ := ordered_count_of_generic_critical hp.1.1 hk p h
  let e : I ≃ OrderedVar a b c := swapFlags
  have hr : ∀ g : MvPolynomial I ℂ, rename e.symm (rename e g) = g := by
    intro g
    rw [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply]
  refine ⟨rename e.symm f, irreducible_rename_of_injective _ e.symm.injective hf, fun g ↦ ?_⟩
  rw [← aeval_rename, he]
  constructor
  · intro hd
    exact (map_dvd (rename e.symm) hd).trans (hr g).dvd
  · intro hd
    have hu := map_dvd (rename e) hd
    rwa [rename_rename, Equiv.self_comp_symm, rename_id, AlgHom.id_apply] at hu

/-- The swapped chart evaluates the determinant with the two sets of variables reversed. -/
theorem swapped_evaluation (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    {R : Type} [CommRing R] [Algebra ℂ R] (z : I → R) :
    aeval z (rename swapFlags.symm (orderedFirstPoly ι)) =
      aeval (Sum.elim (chartMap (z ∘ Sum.inl)) (chartMap (z ∘ Sum.inr ∘ Sum.inl)))
        (rename Sum.swap (determinantPolynomial ι)) := by
  rw [aeval_rename, aeval_orderedFirstPoly, aeval_rename]
  congr 2
  funext t
  cases t <;> rfl

end StretchedLRFiniteness.Skeleton
