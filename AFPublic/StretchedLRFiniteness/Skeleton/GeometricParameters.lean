/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.DivisorTransfer
public import AFPublic.StretchedLRFiniteness.Skeleton.MarkedEvaluation
import all AFPublic.StretchedLRFiniteness.Skeleton.DivisorTransfer
import AFPublic.Shared.FieldTheory.JointParameters
import AFPublic.Shared.FieldTheory.FreeParameters
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartScalars
import Mathlib.Tactic

/-! # Free parameters over a geometric chart field -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial IntermediateField

variable {N k I J H : Type} [Field N] [Field k] [Algebra k N]

/-- A rank point over the original marked field, with arbitrary independent
parameters and a specified embedding of the chart over the fixed outputs. -/
def HasRankPoint (p : Pair) (k : Type) [Field k] [Algebra k N] (z : I → N)
    (x : RepVar p.source → k) (b : p.quiver.Vertex → ℕ) (J : Type) : Prop :=
  let L := adjoin k (Set.range z)
  ∀ (M K : Type) [Field M] [Field K] [Algebra k M] [Algebra M K]
    [Algebra k K] [IsScalarTower k M K] (_ : L →ₐ[k] M) (t : J → K),
    AlgebraicIndependent M t →
    ∃ (v : RepVar p.target → K) (i : RepVar p.target),
      Sum.elim (algebraMap k K ∘ x) v ∈ rankLocus (k := K) p.source p.target b ∧
        AlgebraicIndependent k (fun j : {j // j ≠ i} ↦ v j)

/-- Passing from the marked field to the complex coefficients preserves
independence and turns the rank condition into the determinant equation. -/
theorem HasRankPoint.sweeps [Finite J] {p : Pair} {z : I → N}
    {x : RepVar p.source → k} {b : p.quiver.Vertex → ℕ}
    (h : HasRankPoint p k z x b J) (hb : b ≠ 0) : SweepsDivisor p k z x := by
  classical
  intro τ U _ _ _ he M _ _ _ _ _ _ _
  let L := adjoin k (Set.range z)
  let R := MvPolynomial J M
  let K := FractionRing R
  let t (j : J) := algebraMap R K (X j)
  obtain ⟨ht, hg⟩ := free_parameters M J
  obtain ⟨v, i, hv, hi⟩ := h M K (IsScalarTower.toAlgHom k L M) t ht
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, J, inferInstance,
    t, ht, hg, v, i, ?_, hi.extendScalars ℂ⟩
  apply aeval_right_of_rankLocus τ U hb v
  rw [← he, ← Function.comp_assoc, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  exact hv

/-- Move a chart along the prescribed embedding and append independent variables.
The chart output stays fixed and the second output stays independent. -/
theorem exists_geometric_parameters {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}
    [Algebra ℂ N] [Algebra ℂ k] [IsScalarTower ℂ k N]
    {M K : Type} [Field M] [Field K] [Algebra k M] [Algebra M K]
    [Algebra k K] [IsScalarTower k M K] [Algebra ℂ M] [Algebra ℂ K]
    [IsScalarTower ℂ k M] [IsScalarTower ℂ k K] [IsScalarTower ℂ M K]
    (z : ChartVar a b → N) (x : RepVar (a + b) → k) (y : H → k)
    (hx : algebraMap k N ∘ x = chartMap z)
    (hz : AlgebraicIndependent ℂ (Sum.elim z (algebraMap k N ∘ y)))
    (f : adjoin k (Set.range z) →ₐ[k] M) (t : J → K) (ht : AlgebraicIndependent M t) :
    ∃ w : ChartVar a b → K, chartMap w = algebraMap k K ∘ x ∧
      AlgebraicIndependent ℂ (Sum.elim (Sum.elim w t) (algebraMap k K ∘ y)) := by
  let L := adjoin k (Set.range z)
  have hm (i) : z i ∈ L := subset_adjoin k _ ⟨i, rfl⟩
  let u : ChartVar a b → L := fun i ↦ ⟨z i, hm i⟩
  have he : chartMap u = algebraMap k L ∘ x := by
    apply Function.Injective.comp_left L.val.injective
    change L.val.toRingHom ∘ chartMap u = _
    rw [← chartMap_comp L.val.toRingHom u]
    exact hx.symm
  refine ⟨algebraMap M K ∘ (f ∘ u), ?_, ?_⟩
  · rw [chartMap_comp, show chartMap (f ∘ u) = f ∘ chartMap u from
      chartMap_comp f.toRingHom u, he]
    funext j
    exact (congrArg (algebraMap M K) (f.commutes (x j))).trans
      (IsScalarTower.algebraMap_apply k M K (x j)).symm
  · have hi := (hz.chart_image L hm f).insert_parameters ht
    rw [← Function.comp_assoc (algebraMap M K) (algebraMap k M), ← RingHom.coe_comp,
      ← IsScalarTower.algebraMap_eq] at hi
    exact hi

end StretchedLRFiniteness.Skeleton
