/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.CoefficientSplit
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import AFPublic.Shared.RingTheory.Derivation.ColumnCoefficients
import AFPublic.Shared.RingTheory.Derivation.ConstantExtensionDerivation
import AFPublic.Shared.RingTheory.Derivation.VelocityExpansion

/-! # Simultaneous expansion of a column along parameter curves -/

public section

namespace ParameterCurve

open Derivation

variable {B K F : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra B F]
  [Algebra K F] [IsScalarTower B K F]

theorem IsParameterDirection.relative_base {S s : Set K} {i : s} {Y : Derivation ℤ K K}
    (h : IsParameterDirection B S s i Y) : Y ∈ relative B K := by
  obtain ⟨E, _, _, _, hE, _⟩ := h
  refine (mem_relative _).mpr fun b ↦ ?_
  rw [IsScalarTower.algebraMap_apply B E K]
  exact (mem_relative _).mp hE _

/-- All velocity derivations are expanded on the same finite family of curves.
The coefficients are their values on the selected independent parameters. -/
theorem column_directions [CharZero B] [IsAlgClosed K] {I : Type} [Finite I]
    (L : IntermediateField B F) (hl : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) (w : I → F) :
    ∃ (S s : Set K) (_ : Fintype s) (Y : s → Derivation ℤ K K) (Z : s → Derivation ℤ F F),
      S.Finite ∧ s ⊆ S ∧ AlgebraicIndependent B (Subtype.val : s → K) ∧
      (∀ j, w j ∈ IntermediateField.adjoin L (algebraMap K F '' S)) ∧
      (∀ i, IsParameterDirection B S s i (Y i)) ∧
      (∀ i, ∀ x ∈ L, Z i x = 0) ∧
      (∀ i a, Z i (algebraMap K F a) = algebraMap K F (Y i a)) ∧
      ∀ (D : Derivation ℤ F F) (d : Derivation ℤ K K), (∀ x ∈ L, D x = 0) →
        (∀ a, D (algebraMap K F a) = algebraMap K F (d a)) →
        ∀ j, D (w j) = ∑ i : s, algebraMap K F (d i.val) * Z i (w j) := by
  obtain ⟨S, hS, hw⟩ := exists_column_coefficients L ht w
  obtain ⟨s, hs, Y, hsub, hi, hy, he⟩ := coefficient_split B S hS
  obtain ⟨extend, hK, hL, _⟩ := exists_constant_extension L hl ht
  let Z (i : s) := extend (Y i)
  have hz (i : s) : ∀ x ∈ L, Z i x = 0 := hL _ (hy i).relative_base
  have hc (i : s) (a : K) : Z i (algebraMap K F a) = algebraMap K F (Y i a) :=
    hK _ (hy i).relative_base a
  refine ⟨S, s, hs, Y, Z, hS, hsub, hi, hw, hy, hz, hc, ?_⟩
  intro D d hD hd j
  have hr : d ∈ relative B K := by
    refine (mem_relative _).mpr fun b ↦ ?_
    apply (algebraMap K F).injective
    rw [← hd, ← IsScalarTower.algebraMap_apply, map_zero]
    exact hD _ (L.algebraMap_mem b)
  exact velocity_expansion L S s Y Z hz hc D d hD hd (he d hr) (hw j)

end ParameterCurve
