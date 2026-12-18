/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-! # The actual graph presentation of a polynomial map -/

public section

noncomputable section

namespace MvPolynomial

variable {k α β : Type*} [CommRing k]

/-- Evaluate the base variables by the polynomial map and retain all target variables. -/
@[expose] def polynomialGraphEval (f : α → MvPolynomial β k) :
    MvPolynomial β (MvPolynomial α k) →+* MvPolynomial β k :=
  eval₂Hom (eval₂Hom C f) X

/-- The actual graph equations over the source coordinate ring. -/
@[expose] def polynomialGraphRelation (f : α → MvPolynomial β k) (i : α) :
    MvPolynomial β (MvPolynomial α k) := C (X i) - map C (f i)

/-- The polynomial lift is a right inverse, so the graph map is surjective. -/
theorem polynomialGraphEval_map_C (f : α → MvPolynomial β k) (p : MvPolynomial β k) :
    polynomialGraphEval f (map C p) = p := by
  have he : (polynomialGraphEval f).comp (map C) = RingHom.id _ := by
    apply ringHom_ext <;> simp [polynomialGraphEval]
  exact DFunLike.congr_fun he p

/-- These equations generate the whole kernel over the source polynomial ring. -/
theorem ker_polynomialGraphEval (f : α → MvPolynomial β k) :
    RingHom.ker (polynomialGraphEval f) = Ideal.span (Set.range (polynomialGraphRelation f)) := by
  let I := Ideal.span (Set.range (polynomialGraphRelation f))
  let q := Ideal.Quotient.mk I
  have hrel (i : α) : q (C (X i)) = q (map C (f i)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hbase : q.comp C = (q.comp (map C)).comp (eval₂Hom C f) := by
    apply ringHom_ext
    · intro c
      simp
    · intro i
      simpa only [RingHom.comp_apply, eval₂Hom_X'] using hrel i
  have hq : q = (q.comp (map C)).comp (polynomialGraphEval f) := by
    apply ringHom_ext
    · intro c
      simpa only [RingHom.comp_apply, polynomialGraphEval, eval₂Hom_C] using
        DFunLike.congr_fun hbase c
    · intro i
      simp [polynomialGraphEval]
  apply le_antisymm
  · intro p hp
    change polynomialGraphEval f p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [show q p = _ from DFunLike.congr_fun hq p, RingHom.comp_apply, hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change polynomialGraphEval f (polynomialGraphRelation f i) = 0
    simp only [polynomialGraphRelation, map_sub, polynomialGraphEval, eval₂Hom_C, eval₂Hom_X']
    rw [show eval₂Hom (eval₂Hom C f) X (map C (f i)) = f i from
      polynomialGraphEval_map_C f (f i), sub_self]

/-- The source coordinate ring acts through this particular polynomial map. -/
@[expose, instance_reducible] def polynomialMapAlgebra (f : α → MvPolynomial β k) :
    Algebra (MvPolynomial α k) (MvPolynomial β k) := (eval₂Hom C f).toAlgebra

/-- A complete graph presentation, retaining every original target coordinate. -/
@[expose] def polynomialGraphPresentation (f : α → MvPolynomial β k) :
    let _ := polynomialMapAlgebra f
    Algebra.Presentation (MvPolynomial α k) (MvPolynomial β k) β α := by
  let _ := polynomialMapAlgebra f
  refine
    { val := X
      σ' := map C
      aeval_val_σ' := ?_
      relation := polynomialGraphRelation f
      span_range_relation_eq_ker := ?_ }
  · intro p
    exact polynomialGraphEval_map_C f p
  · exact (ker_polynomialGraphEval f).symm

end MvPolynomial
