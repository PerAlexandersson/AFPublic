/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.JointParameters
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic

/-! # Independent complements after fixing the two chart outputs -/

public section

namespace AlgebraicIndependent

variable {R k K I J H B : Type} [Field R] [Field k] [Field K]
  [Algebra R k] [Algebra R K] [Algebra k K] [IsScalarTower R k K]

/-- From a point over the field of the second output, recover a jointly independent
list with that output. -/
theorem joint_of_adjoin {y : J → k} {m : B → K} (hy : AlgebraicIndependent R y)
    (hm : AlgebraicIndependent
      (IntermediateField.adjoin R (Set.range (algebraMap k K ∘ y))) m) :
    AlgebraicIndependent R (Sum.elim m (algebraMap k K ∘ y)) := by
  have hy' : AlgebraicIndependent R (algebraMap k K ∘ y) :=
    hy.map' (f := IsScalarTower.toAlgHom R k K) (algebraMap k K).injective
  exact hy'.sumElim (IntermediateField.algebraicIndependent_adjoin_iff.mp hm)

/-- In a family of rational functions of the marked variables, an independent
complement to a single equation remains independent after fixing both outputs. -/
theorem drop_over_outputs {x : I → k} {y : J → k} {v : H → K} {m : B → K}
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin R (Set.range (Sum.elim x y))) k)
    (hm : AlgebraicIndependent R (Sum.elim m (algebraMap k K ∘ y)))
    (hv : ∀ i, v i ∈ IntermediateField.adjoin R (Set.range m))
    (hx : ∀ i, algebraMap k K (x i) ∈ IntermediateField.adjoin R (Set.range m))
    (hc : ∃ i : H, AlgebraicIndependent R
      (Sum.elim (fun j : {j : H // j ≠ i} ↦ v j) (algebraMap k K ∘ x))) :
    ∃ i : H, AlgebraicIndependent k (fun j : {j : H // j ≠ i} ↦ v j) := by
  obtain ⟨i, hi⟩ := hc
  refine ⟨i, over_two_outputs (sum_reverse (hm.sum_reverse.sum_replace_right hi ?_)) ha⟩
  rintro (j | j)
  · exact hv j
  · exact hx j

/-- Transposition only reindexes the omitted coordinate and its complement. -/
theorem drop_reindex {v : H → K} (e : H ≃ I)
    (hc : ∃ i : H, AlgebraicIndependent k (fun j : {j : H // j ≠ i} ↦ v j)) :
    ∃ i : I, AlgebraicIndependent k (fun j : {j : I // j ≠ i} ↦ (v ∘ e.symm) j) := by
  obtain ⟨i, hi⟩ := hc
  let f (j : {j : I // j ≠ e i}) : {j : H // j ≠ i} :=
    ⟨e.symm j.val, fun he ↦ j.property (e.symm_apply_eq.mp he)⟩
  exact ⟨e i, hi.comp f fun _ _ he ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val he))⟩

end AlgebraicIndependent
