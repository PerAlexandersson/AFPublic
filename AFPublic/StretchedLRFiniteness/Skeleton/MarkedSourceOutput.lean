/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.InteriorLoss
public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SourceFreeChart

import AFPublic.StretchedLRFiniteness.Skeleton.InteriorPoint
import AFPublic.StretchedLRFiniteness.Skeleton.MarkedEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartScalars
import AFPublic.Shared.RingTheory.MvPolynomial.DropCoordinate
import AFPublic.Shared.RingTheory.MvPolynomial.JointComplement
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # A generic target output over the source chart -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

/-- The free marked extension has a target output independent after dropping one coordinate. -/
theorem exists_source_output {Q : FiniteAcyclicQuiver} {a b c : Q.Vertex → ℕ} {k K : Type}
    [Field k] [Field K] [Algebra ℂ k] [Algebra k K] [Algebra ℂ K] [IsScalarTower ℂ k K]
    (hr : InteriorRank ⟨Q, a + b, b + c⟩ a b c)
    (x : RepVar (a + b) → k) (y : RepVar (b + c) → k)
    (hi : AlgebraicIndependent ℂ (Sum.elim x y))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim x y))) k)
    (z : ChartVar a b → K) (t : SourceExtra b c → K) (hx : chartMap z = algebraMap k K ∘ x)
    (hz : AlgebraicIndependent ℂ (Sum.elim (Sum.elim z t) (algebraMap k K ∘ y))) :
    ∃ (v : RepVar (b + c) → K) (i : RepVar (b + c)),
      Sum.elim (algebraMap k K ∘ x) v ∈ rankLocus (k := K) (a + b) (b + c) b ∧
        AlgebraicIndependent k (fun j : {j // j ≠ i} ↦ v j) := by
  let E := IntermediateField.adjoin ℂ (Set.range (algebraMap k K ∘ y))
  have hzE : AlgebraicIndependent E (Sum.elim z t) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (AlgebraicIndependent.sumElim_iff.mp hz).2
  obtain ⟨m, v, hm, hmap⟩ := exists_marked_over_source (k := E) c z t hzE
  have hy : AlgebraicIndependent ℂ y := hi.comp Sum.inr Sum.inr_injective
  have hm' := AlgebraicIndependent.joint_of_adjoin hy hm
  have hmC : AlgebraicIndependent ℂ m := hm'.comp Sum.inl Sum.inl_injective
  have hmap' : markedMap m = Sum.elim (algebraMap k K ∘ x) v := by rw [hmap, hx]
  obtain ⟨τ, hτ, hcl⟩ := hr.locus
  have hk (q : MvPolynomial (RepVar (a + b) ⊕ RepVar (b + c)) ℂ) :
      aeval (Sum.elim (algebraMap k K ∘ x) v) q = 0 ↔ determinantPolynomial τ ∣ q := by
    rw [← hmap']
    exact marked_aeval_eq_zero_iff hτ hcl hmC q
  have hxC : AlgebraicIndependent ℂ (algebraMap k K ∘ x) :=
    (hi.comp Sum.inl Sum.inl_injective).map' (f := IsScalarTower.toAlgHom ℂ k K)
      (algebraMap k K).injective
  have hd := exists_independent_drop_right hτ.ne_zero hxC hk
  have hv (i : RepVar (b + c)) : v i ∈ IntermediateField.adjoin ℂ (Set.range m) := by
    simpa only [hmap', Sum.elim_inr] using markedMap_mem_adjoin (k := ℂ) m (Sum.inr i)
  have hxm (i : RepVar (a + b)) : algebraMap k K (x i) ∈
      IntermediateField.adjoin ℂ (Set.range m) := by
    simpa only [hmap', Sum.elim_inl, Function.comp_apply] using
      markedMap_mem_adjoin (k := ℂ) m (Sum.inl i)
  obtain ⟨i, hi⟩ := AlgebraicIndependent.drop_over_outputs ha hm' hv hxm hd
  have hrank := rankLocus_marked_independent hmC
  rw [hmap'] at hrank
  exact ⟨v, i, hrank, hi⟩

end StretchedLRFiniteness.Skeleton
