/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CriticalPermutation
public import AFPublic.StretchedLRFiniteness.Skeleton.CriticalGraphs
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDifference
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalTwo
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Uniqueness of a general critical graph

We work over an arbitrary field extension of the complex numbers.
In `factors-proposition-3` the rank vector of the difference determines
the dimensions of the two flags. Permuting bases lets us use the
standard chart at every rank.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t a b c : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

omit [Algebra ℂ K] in
private theorem graph_rank_nonzero (x z : ChartPt s t K)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (hne : x ≠ z) : (fun i ↦ (z.C i - x.C i).rank) ≠ 0 := by
  intro h
  apply hne
  apply chartPtEquiv.symm.injective
  apply chartPt_eq_of_chartMap_of_C _ _ he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  funext i
  symm
  apply sub_eq_zero.mp
  apply Matrix.toLin'.injective
  rw [map_zero, Matrix.toLin'_apply']
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (congrFun h i))

private theorem independent_markPair_of_permute (x : ChartPt s t K)
    (π : ∀ i, Equiv.Perm (Fin (s i))) (ρ : ∀ i, Equiv.Perm (Fin (t i)))
    (h : AlgebraicIndependent ℂ (markPair (x.permute π ρ))) :
    AlgebraicIndependent ℂ (markPair x) := by
  let e := Equiv.sumCongr (permVar π) (permVar ρ)
  have he : markPair (x.permute π ρ) = markPair x ∘ e := by
    rw [markPair_eq, ChartPt.framedCoords_permute, markPair_eq]
    funext j
    cases j <;> rfl
  rw [he] at h
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    h.comp e.symm e.symm.injective

private theorem independent_of_rank
    (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))
    (x z : ChartPt (a + b) (b + c) K) (hx : GenericCriticalMark ι x)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (hr : ∀ i, (z.C i - x.C i).rank = b i)
    (hu : ∀ p : OrderedPt a b c K, GenericCriticalMark ι p.firstMark →
      (∀ i, (p.M i).det ≠ 0) → AlgebraicIndependent ℂ (markPair p.secondMark)) :
    AlgebraicIndependent ℂ (markPair z) := by
  obtain ⟨π, ρ, S, T, M, hM, hD⟩ := exists_permute_ordered_factorization x z hr
  apply independent_markPair_of_permute z π ρ
  have hh := ChartPt.chartMap_permute_eq π ρ he
  let p := OrderedPt.recover (x.permute π ρ) (z.permute π ρ) S T M
  obtain ⟨h₁, h₂⟩ := OrderedPt.recover_framed _ _ S T M hM hD hh
  have hf : GenericCriticalMark ι p.firstMark := by
    unfold GenericCriticalMark
    rw [show framedCoords p.firstMark = _ from h₁]
    exact hx.permute π ρ
  have hs := hu p hf hM
  rw [markPair_eq, show framedCoords p.secondMark = _ from h₂, ← markPair_eq] at hs
  exact hs

/-- Over the ambient value of a generic critical graph, every other graph solution has
algebraically independent diagonal coordinates. -/
theorem other_graph_independent (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (x z : ChartPt s t K) (hx : GenericCriticalMark ι x)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (hne : x ≠ z) : AlgebraicIndependent ℂ (markPair z) := by
  let b := fun i ↦ (z.C i - x.C i).rank
  have hb : b ≠ 0 := graph_rank_nonzero x z he hne
  have hs : ∃ a : Q.Vertex → ℕ, s = a + b := by
    refine ⟨s - b, ?_⟩
    exact funext fun i ↦ (Nat.sub_add_cancel (z.C i - x.C i).rank_le_width).symm
  have ht : ∃ c : Q.Vertex → ℕ, t = b + c := by
    refine ⟨t - b, ?_⟩
    exact funext fun i ↦ (Nat.add_sub_of_le (z.C i - x.C i).rank_le_height).symm
  have hr : ∀ i, (z.C i - x.C i).rank = b i := fun _ ↦ rfl
  clear_value b
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨c, rfl⟩ := ht
  have hk : 1 < circ ℂ (a + b) (b + c) :=
    lt_of_lt_of_le (by decide : 1 < 3) (three_le_coeff_of_reduced _ hp)
  exact independent_of_rank ι x z hx he hr fun p ↦
    second_mark_independent_of_image p hp hk hb ι hir

/-- Over the ambient value of a generic critical graph, every other
graph solution has nonzero Schofield determinant. -/
theorem other_graph_unramified (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (x z : ChartPt s t K) (hx : GenericCriticalMark ι x)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (hne : x ≠ z) : aeval (markPair z) (determinantPolynomial ι) ≠ 0 :=
  fun hz ↦ hir.ne_zero
    ((other_graph_independent hp ι hir x z hx he hne).eq_zero_of_aeval_eq_zero _ hz)

/-- At a general critical mark there is just one critical graph solution. -/
theorem unique_critical_graph (hp : Pair.IsReduced ⟨Q, s, t⟩)
    (ι : AIdx s t ≃ VIdx s t) (hir : Irreducible (determinantPolynomial ι))
    (x z : ChartPt s t K) (hx : GenericCriticalMark ι x)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (hz : aeval (markPair z) (determinantPolynomial ι) = 0) : x = z :=
  Classical.byContradiction fun hn ↦ other_graph_unramified hp ι hir x z hx he hn hz

end StretchedLRFiniteness.Skeleton
