/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ParameterCurve

import Mathlib.Data.Fintype.EquivFin

/-! # Projected closed forms for columns indexed by a finite type -/

public section

namespace ParameterCurve

open Derivation Derivation.LineFrame

variable {k F E : Type} [Field k] [Field F] [Field E]
  [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

/-- The two affine charts give dual columns whose connection difference projects to regular
closed forms on the coefficient field. -/
@[expose] def HasProjectedForms (T : IntermediateField k E) (t : T)
    {I : Type} [Fintype I] (w : I → E) : Prop :=
  let U := ((integralClosure (Algebra.adjoin k {t}) T).restrictScalars k).map T.val
  let V := ((integralClosure (Algebra.adjoin k {t⁻¹}) T).restrictScalars k).map T.val
  ∃ (a b : I → E) (D : Derivation ℤ F F → Derivation ℤ E E),
    (∑ i, w i * a i) = 1 ∧ (∑ i, w i * b i) = 1 ∧
    (∀ i j, a i * w j ∈ chart (⊤ : Subalgebra k F) U.toSubring) ∧
    (∀ i j, b i * w j ∈ chart (⊤ : Subalgebra k F) V.toSubring) ∧
    (∀ X ∈ relative k F, ∀ x, D X (algebraMap F E x) = algebraMap F E (X x)) ∧
    (∀ X ∈ relative k F, ∀ x ∈ T, D X x = 0) ∧
    ∀ q : E →ₗ[k] k, (∀ u ∈ U, q u = 0) → (∀ v ∈ V, q v = 0) →
      ∃ (p : E →ₗ[F] F) (ω : KaehlerDifferential k F),
        (∀ x ∈ T, p x = algebraMap k F (q x)) ∧
        KaehlerDifferential.ValuativelyRegular ω ∧ KaehlerDifferential.TensorClosed ω ∧
        ∀ X ∈ relative k F, kaehlerEval k F ω X =
          p ((∑ i, b i * D X (w i)) - ∑ i, a i * D X (w i))

/-- The parameter-curve construction applies to a nonzero column indexed by any finite type. -/
theorem projected_forms [CharZero k] [IsAlgClosed k]
    (T : IntermediateField k E) [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
    [Module.Finite (RatFunc k) T] (hd : T.LinearDisjoint F)
    (ht : IntermediateField.adjoin F (T : Set E) = ⊤)
    (t : T) (ht' : Transcendental k t)
    {I : Type} [Fintype I] (w : I → E) (hw : ∃ i, w i ≠ 0) :
    HasProjectedForms (F := F) T t w := by
  let e := Fintype.equivFin I
  have hw' : ∃ j, w (e.symm j) ≠ 0 := by
    obtain ⟨i, hi⟩ := hw
    exact ⟨e i, by simpa only [Equiv.symm_apply_apply] using hi⟩
  obtain ⟨a, b, D, ha, hb, hU, hV, hDF, hDT, hforms⟩ :=
    parameter_differentials T hd ht t ht' (fun j ↦ w (e.symm j)) hw'
  have hsum (f : I → E) : (∑ i, f i) = ∑ j, f (e.symm j) :=
    (Equiv.sum_comp e.symm f).symm
  unfold HasProjectedForms
  refine ⟨fun i ↦ a (e i), fun i ↦ b (e i), D, ?_, ?_, ?_, ?_, hDF, hDT, ?_⟩
  · rw [hsum (fun i ↦ w i * a (e i))]
    simpa only [Equiv.apply_symm_apply] using ha
  · rw [hsum (fun i ↦ w i * b (e i))]
    simpa only [Equiv.apply_symm_apply] using hb
  · intro i j
    simpa only [Equiv.symm_apply_apply] using hU (e i) (e j)
  · intro i j
    simpa only [Equiv.symm_apply_apply] using hV (e i) (e j)
  · intro q hqU hqV
    obtain ⟨p, ω, hp, hreg, hclosed, hω⟩ := hforms q hqU hqV
    refine ⟨p, ω, hp, hreg, hclosed, fun X hX ↦ ?_⟩
    rw [hsum (fun i ↦ b (e i) * D X (w i)), hsum (fun i ↦ a (e i) * D X (w i))]
    simpa only [Equiv.apply_symm_apply] using hω X hX

end ParameterCurve
