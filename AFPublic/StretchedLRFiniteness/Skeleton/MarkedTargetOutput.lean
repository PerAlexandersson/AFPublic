/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorLoss
public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorCoordinates
import AFPublic.StretchedLRFiniteness.Skeleton.InteriorPoint
import AFPublic.StretchedLRFiniteness.Skeleton.MarkedEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartScalars
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetFreeChart
import AFPublic.Shared.RingTheory.MvPolynomial.DropCoordinate
import AFPublic.Shared.RingTheory.MvPolynomial.JointComplement
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Independent source coordinates over a prescribed target -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

/-- On the interior rank locus with the target prescribed, a marked source
has an algebraically independent complement to one coordinate. -/
theorem exists_target_output {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ}
    {k K : Type} [Field k] [Field K] [Algebra ℂ k] [Algebra k K] [Algebra ℂ K]
    [IsScalarTower ℂ k K] (hr : InteriorRank ⟨Q, a + b, b + c⟩ a b c)
    (x : RepVar (a + b) → k) (y : RepVar (b + c) → k)
    (hi : AlgebraicIndependent ℂ (Sum.elim x y))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim x y))) k)
    (w : ChartVar b c → K) (t : InteriorExtra a b → K)
    (hy : chartMap w = algebraMap k K ∘ y)
    (hw : AlgebraicIndependent ℂ (Sum.elim (Sum.elim w t) (algebraMap k K ∘ x))) :
    ∃ (v : RepVar (a + b) → K) (i : RepVar (a + b)),
      Sum.elim v (algebraMap k K ∘ y) ∈ rankLocus (k := K) (a + b) (b + c) b ∧
        AlgebraicIndependent k (fun j : {j // j ≠ i} ↦ v j) := by
  let E := IntermediateField.adjoin ℂ (Set.range (algebraMap k K ∘ x))
  have hwt : AlgebraicIndependent E (Sum.elim w t) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hw).2
  obtain ⟨m, v, hm, hv⟩ := exists_marked_over_target a w t hwt
  have hx : AlgebraicIndependent ℂ x := hi.comp Sum.inl Sum.inl_injective
  have hmx : AlgebraicIndependent ℂ (Sum.elim m (algebraMap k K ∘ x)) :=
    AlgebraicIndependent.joint_of_adjoin hx hm
  have hm' : AlgebraicIndependent ℂ m := hmx.comp Sum.inl Sum.inl_injective
  have hv' : markedMap m = Sum.elim v (algebraMap k K ∘ y) :=
    hv.trans (congrArg (Sum.elim v) hy)
  obtain ⟨τ, hτ, hloc⟩ := hr.locus
  have hker (q : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ) :
      aeval (Sum.elim v (algebraMap k K ∘ y)) q = 0 ↔ determinantPolynomial τ ∣ q := by
    rw [← hv']
    exact marked_aeval_eq_zero_iff hτ hloc hm' q
  have hy₀ : AlgebraicIndependent ℂ y := hi.comp Sum.inr Sum.inr_injective
  have hy₁ : AlgebraicIndependent ℂ (algebraMap k K ∘ y) :=
    hy₀.map' (f := IsScalarTower.toAlgHom ℂ k K) (algebraMap k K).injective
  have hc := exists_independent_drop_left hτ.ne_zero hy₁ hker
  have hvm (j : RepVar (a + b)) : v j ∈ IntermediateField.adjoin ℂ (Set.range m) := by
    simpa only [hv', Sum.elim_inl] using markedMap_mem_adjoin (k := ℂ) m (.inl j)
  have hym (j : RepVar (b + c)) :
      algebraMap k K (y j) ∈ IntermediateField.adjoin ℂ (Set.range m) := by
    simpa only [hv', Sum.elim_inr, Function.comp_apply] using
      markedMap_mem_adjoin (k := ℂ) m (.inr j)
  have ha' : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim y x))) k := by
    rwa [Set.Sum.elim_range, Set.union_comm (Set.range y), ← Set.Sum.elim_range]
  obtain ⟨i, hvk⟩ := AlgebraicIndependent.drop_over_outputs ha' hmx hvm hym hc
  refine ⟨v, i, ?_, hvk⟩
  rw [← hv']
  exact rankLocus_marked_independent hm'

end StretchedLRFiniteness.Skeleton
