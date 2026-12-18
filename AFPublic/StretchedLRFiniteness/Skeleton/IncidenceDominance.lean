/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DivisorTransfer
import all AFPublic.StretchedLRFiniteness.Skeleton.DivisorTransfer
import all AFPublic.StretchedLRFiniteness.Skeleton.GeometricParameters
import AFPublic.StretchedLRFiniteness.Skeleton.MarkedSourceOutput
import AFPublic.StretchedLRFiniteness.Skeleton.MarkedTargetOutput
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeRankLocus
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartScalars
import AFPublic.Shared.RingTheory.MvPolynomial.JointComplement
import Mathlib.Tactic

/-!
# Dominance of both marked incidence charts

For `sec:kernel` we retain one generic flag and vary the remaining blocks.
The original complex constants act through the marked ground field while
we prove independence. We then pass to its algebraic closure.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace Quiver.RepSpace.Reduction

private theorem reverse_rank_point {Q : FiniteAcyclicQuiver}
    {s t b : Q.Vertex → ℕ} {k K : Type} [Field k] [Field K] [Algebra k K]
    (y : RepVar t → k) (v : RepVar s → K)
    (hr : Sum.elim v (algebraMap k K ∘ y) ∈ rankLocus (k := K) s t b)
    (hi : ∃ i : RepVar s, AlgebraicIndependent k (fun j : {j // j ≠ i} ↦ v j)) :
    let q := reciprocalPair ⟨Q, s, t⟩
    ∃ (u : RepVar q.target → K) (i : RepVar q.target),
      Sum.elim (algebraMap k K ∘ (y ∘ (oppositeRepVarEquiv t).symm)) u ∈
        rankLocus (k := K) q.source q.target (fun j ↦ b j.unop) ∧
        AlgebraicIndependent k (fun j : {j // j ≠ i} ↦ u j) := by
  intro q
  let e := oppositeRepVarEquiv s
  let f := oppositeRepVarEquiv t
  obtain ⟨i, hi⟩ := AlgebraicIndependent.drop_reindex e hi
  refine ⟨v ∘ e.symm, i, ?_, hi⟩
  have he : Sum.elim v (algebraMap k K ∘ y) ∘
      ((Equiv.sumCongr e f).trans (Equiv.sumComm _ _)).symm =
      Sum.elim (algebraMap k K ∘ (y ∘ f.symm)) (v ∘ e.symm) := by
    funext j
    cases j <;> rfl
  have hr' := rankLocus_opposite s t b _ hr
  exact he ▸ (show Sum.elim v (algebraMap k K ∘ y) ∘
    ((Equiv.sumCongr e f).trans (Equiv.sumComm _ _)).symm ∈
    rankLocus (k := K) q.source q.target (fun j ↦ b j.unop) from hr')

/-- Each rank chart supplies the required point of the fixed divisor. -/
theorem incidenceDominance : IncidenceDominance := by
  classical
  intro Q a b c p _ hr N k _ _ _ _ _ _ _ _ _ z w hd x y hi hx hy ha
  have hz : AlgebraicIndependent ℂ (Sum.elim z (algebraMap k N ∘ y)) := by
    apply hd.joint.sum_replace_right
    · exact (hi.comp Sum.inr Sum.inr_injective).map' (f := IsScalarTower.toAlgHom ℂ k N)
        (algebraMap k N).injective
    · rw [hy]
      exact chartMap_mem_adjoin w
  have hw : AlgebraicIndependent ℂ (Sum.elim w (algebraMap k N ∘ x)) := by
    apply hd.joint.sum_reverse.sum_replace_right
    · exact (hi.comp Sum.inl Sum.inl_injective).map' (f := IsScalarTower.toAlgHom ℂ k N)
        (algebraMap k N).injective
    · rw [hx]
      exact chartMap_mem_adjoin z
  constructor
  · refine HasRankPoint.sweeps (J := SourceExtra b c) ?_ hr.image_ne
    intro M K _ _ _ _ _ _ f t ht
    let _ : Algebra ℂ M := ((algebraMap k M).comp (algebraMap ℂ k)).toAlgebra
    let _ : Algebra ℂ K := ((algebraMap k K).comp (algebraMap ℂ k)).toAlgebra
    let _ : IsScalarTower ℂ k M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower ℂ k K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower ℂ M K := IsScalarTower.of_algebraMap_eq fun d ↦
      IsScalarTower.algebraMap_apply k M K (algebraMap ℂ k d)
    obtain ⟨z', hz', hzt⟩ := exists_geometric_parameters z x y hx hz f t ht
    exact exists_source_output hr x y hi ha z' t hz' hzt
  · have hb : (fun i : Q.Vertexᵒᵖ ↦ b i.unop) ≠ 0 :=
      fun h ↦ hr.image_ne (funext fun i ↦ congrFun h (Opposite.op i))
    refine HasRankPoint.sweeps (J := InteriorExtra a b) ?_ hb
    intro M K _ _ _ _ _ _ f t ht
    let _ : Algebra ℂ M := ((algebraMap k M).comp (algebraMap ℂ k)).toAlgebra
    let _ : Algebra ℂ K := ((algebraMap k K).comp (algebraMap ℂ k)).toAlgebra
    let _ : IsScalarTower ℂ k M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower ℂ k K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower ℂ M K := IsScalarTower.of_algebraMap_eq fun d ↦
      IsScalarTower.algebraMap_apply k M K (algebraMap ℂ k d)
    obtain ⟨w', hw', hwt⟩ := exists_geometric_parameters w y x hy hw f t ht
    obtain ⟨v, i, hv, hvi⟩ := exists_target_output hr x y hi ha w' t hw' hwt
    exact reverse_rank_point (Q := Q) y v hv ⟨i, hvi⟩

/-- Only the estimate for forms on the fixed complex divisor remains. -/
theorem TerminalDivisorBounds.logRecovery (h : TerminalDivisorBounds) : LogRecovery :=
  LogRecovery.of_divisor h incidenceDominance

end StretchedLRFiniteness.Skeleton
