/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic

/-! # Independent outputs after fixing generic parameters -/

public section

namespace AlgebraicIndependent

variable {R F K I J H : Type} [Field R] [Field F] [Field K] [Algebra R K]

/-- Exchange two independent lists of coordinates. -/
theorem sum_reverse {x : I → K} {y : J → K} (h : AlgebraicIndependent R (Sum.elim x y)) :
    AlgebraicIndependent R (Sum.elim y x) := by
  have he : Sum.elim x y ∘ Equiv.sumComm J I = Sum.elim y x := by
    simp_all
  rw [← he]
  exact h.comp _ (Equiv.sumComm J I).injective

/-- Replace a block of independent variables by independent rational functions of
those variables. Independence jointly with the other block is preserved. -/
theorem sum_replace_right {x : I → K} {y : J → K} {z : H → K}
    (h : AlgebraicIndependent R (Sum.elim x y)) (hz : AlgebraicIndependent R z)
    (hm : ∀ i, z i ∈ IntermediateField.adjoin R (Set.range y)) :
    AlgebraicIndependent R (Sum.elim x z) := by
  let E := IntermediateField.adjoin R (Set.range y)
  have he : AlgebraicIndependent E x :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (sumElim_iff.mp h).2
  exact hz.sumElim_of_tower (by rintro _ ⟨i, rfl⟩; exact ⟨⟨z i, hm i⟩, rfl⟩) he

variable [Algebra R F] [Algebra F K] [IsScalarTower R F K]

/-- Once a list of independent parameters is fixed, the remaining coordinates
are independent over any algebraic extension of the parameter field. -/
theorem over_output {x : I → F} {y : J → K}
    (h : AlgebraicIndependent R (Sum.elim y (algebraMap F K ∘ x)))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin R (Set.range x)) F) :
    AlgebraicIndependent F y := by
  let E := IntermediateField.adjoin R (Set.range x)
  let D := IntermediateField.adjoin R (Set.range (algebraMap F K ∘ x))
  have hd : AlgebraicIndependent D y :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr (sumElim_iff.mp h).2
  let φ := IsScalarTower.toAlgHom R F K
  have he : E.map φ = D := by
    rw [show E = IntermediateField.adjoin R (Set.range x) from rfl,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hm (a : E) : φ a ∈ D := by
    rw [← he, IntermediateField.mem_map]
    exact ⟨a, a.property, rfl⟩
  let f : E →ₐ[R] D := (φ.comp E.val).codRestrict D.toSubalgebra hm
  let _ : Algebra E D := f.toAlgebra
  let _ : IsScalarTower E D K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra.IsAlgebraic E F := ha
  exact (hd.restrictScalars f.injective).extendScalars F

/-- Group the two marked outputs into the ground field after removing one
dependent coordinate from the moving output. -/
theorem over_two_outputs {x : I → F} {y : J → F} {v : H → K}
    (h : AlgebraicIndependent R
      (Sum.elim (Sum.elim v (algebraMap F K ∘ x)) (algebraMap F K ∘ y)))
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin R (Set.range (Sum.elim x y))) F) :
    AlgebraicIndependent F v := by
  refine over_output ?_ ha
  have he : Sum.elim (Sum.elim v (algebraMap F K ∘ x)) (algebraMap F K ∘ y) ∘
      (Equiv.sumAssoc H I J).symm = Sum.elim v (algebraMap F K ∘ Sum.elim x y) := by
    funext j
    rcases j with _ | (_ | _) <;> rfl
  rw [← he]
  exact h.comp _ (Equiv.sumAssoc H I J).symm.injective

end AlgebraicIndependent
