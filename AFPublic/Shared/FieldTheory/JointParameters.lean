/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.IndependentOutput
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic

/-! # Transport of a chart and auxiliary parameters to a geometric field -/

public section

namespace AlgebraicIndependent

variable {R k N M K I J H : Type} [Field R] [Field k] [Field N] [Field M] [Field K]

/-- Joint independence of chart coordinates and parameters in the ground field
persists under any embedding of the chart over the ground field. -/
theorem chart_image [Algebra R k] [Algebra R N] [Algebra k N] [IsScalarTower R k N]
    [Algebra R M] [Algebra k M] [IsScalarTower R k M]
    {z : I → N} {y : J → k} (h : AlgebraicIndependent R (Sum.elim z (algebraMap k N ∘ y)))
    (E : IntermediateField k N) (hz : ∀ i, z i ∈ E) (f : E →ₐ[k] M) :
    AlgebraicIndependent R (Sum.elim (fun i ↦ f ⟨z i, hz i⟩) (algebraMap k M ∘ y)) := by
  let v : I ⊕ J → E := Sum.elim (fun i ↦ ⟨z i, hz i⟩) (algebraMap k E ∘ y)
  have he : E.val ∘ v = Sum.elim z (algebraMap k N ∘ y) := by
    funext j
    cases j <;> rfl
  have hi : AlgebraicIndependent R v :=
    AlgebraicIndependent.of_comp (E.val.restrictScalars R) (by rwa [← he] at h)
  have hm : f ∘ v = Sum.elim (fun i ↦ f ⟨z i, hz i⟩) (algebraMap k M ∘ y) := by
    funext j
    rcases j with i | i
    · rfl
    · exact f.commutes (y i)
  rw [← hm]
  exact hi.map' (f := f.restrictScalars R) f.injective

/-- Adjoin free parameters to the first block, retaining joint independence
of the enlarged block and the remaining parameters. -/
theorem insert_parameters [Algebra R M] [Algebra R K] [Algebra M K] [IsScalarTower R M K]
    {z : I → M} {y : J → M} {t : H → K} (h : AlgebraicIndependent R (Sum.elim z y))
    (ht : AlgebraicIndependent M t) :
    AlgebraicIndependent R
      (Sum.elim (Sum.elim (algebraMap M K ∘ z) t) (algebraMap M K ∘ y)) := by
  let e := (Equiv.sumAssoc I H J).trans ((Equiv.sumCongr (Equiv.refl I)
    (Equiv.sumComm H J)).trans (Equiv.sumAssoc I J H).symm)
  have he : Sum.elim (algebraMap M K ∘ Sum.elim z y) t ∘ e =
      Sum.elim (Sum.elim (algebraMap M K ∘ z) t) (algebraMap M K ∘ y) := by
    funext j
    rcases j with (_ | _) | _ <;> rfl
  rw [← he]
  exact (h.sumElim_comp ht).sum_reverse.comp e e.injective

end AlgebraicIndependent
