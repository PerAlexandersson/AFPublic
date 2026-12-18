/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Splitting off one parameter of a rational function field -/

public section

namespace AlgebraicIndependent

/-- One parameter generates a rational subfield. The other parameters are still
algebraically independent over that subfield and generate the original field. -/
theorem split_off_parameter {L K I : Type} [Field L] [Field K] [Algebra L K]
    {x : I → K} (hi : AlgebraicIndependent L x)
    (hg : IntermediateField.adjoin L (Set.range x) = ⊤) (i : I) :
    ∃ (M : IntermediateField L K) (t : M), Transcendental L t ∧
      IntermediateField.adjoin L ({t} : Set M) = ⊤ ∧
      AlgebraicIndependent M (fun j : ↥(({i} : Set I)ᶜ) ↦ x j) ∧
      IntermediateField.adjoin M (Set.range (fun j : ↥(({i} : Set I)ᶜ) ↦ x j)) = ⊤ := by
  let M := IntermediateField.adjoin L ({x i} : Set K)
  let t : M := ⟨x i, IntermediateField.mem_adjoin_simple_self L (x i)⟩
  let y (j : ↥(({i} : Set I)ᶜ)) := x j
  have he : x '' ({i} : Set I) = {x i} := Set.image_singleton
  have hrange : Set.range y = x '' ({i} : Set I)ᶜ := (Set.image_eq_range _ _).symm
  refine ⟨M, t, ?_, ?_, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff (R := L) (a := t) (algebraMap M K).injective).mp
      (hi.transcendental i)
  · apply IntermediateField.lift_injective M
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  · change AlgebraicIndependent (IntermediateField.adjoin L ({x i} : Set K)) y
    rw [← he]
    exact IntermediateField.algebraicIndependent_adjoin_iff.mpr
      (hi.adjoin_of_disjoint (show Disjoint ({i} : Set I) ({i} : Set I)ᶜ by simp))
  · apply IntermediateField.restrictScalars_injective L
    rw [IntermediateField.restrictScalars_top]
    change (IntermediateField.adjoin (IntermediateField.adjoin L ({x i} : Set K))
      (Set.range y)).restrictScalars L = ⊤
    rw [IntermediateField.adjoin_adjoin_left, hrange, ← he,
      Set.image_union_image_compl_eq_range, hg]

end AlgebraicIndependent
