/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# Galois extensions by adjoining algebraic constants
-/

public section

/-- Adjoining the image of an algebraic closure of the ground field gives a Galois extension in
characteristic zero. -/
theorem IsAlgClosure.isGalois_compositum {k C L M : Type} [Field k] [CharZero k]
    [Field C] [Field L] [Field M] [Algebra k C] [Algebra k L] [Algebra k M]
    [Algebra C M] [Algebra L M] [IsScalarTower k C M] [IsScalarTower k L M]
    [IsAlgClosure k C]
    (hg : IntermediateField.adjoin L (Set.range (algebraMap C M)) = ⊤) : IsGalois L M := by
  let : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  let S := Set.range (algebraMap C M)
  have hS (x : M) (hx : x ∈ S) :
      IsIntegral L x ∧ ((minpoly L x).map (algebraMap L M)).Splits := by
    obtain ⟨c, rfl⟩ := hx
    have hc : IsIntegral k c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
    have hint : IsIntegral k (algebraMap C M c) := hc.algebraMap
    have hsplit : ((minpoly k c).map (algebraMap k M)).Splits := by
      rw [IsScalarTower.algebraMap_eq k C M, ← Polynomial.map_map]
      exact IsAlgClosed.splits_domain _
    refine ⟨hint.tower_top, hsplit.of_dvd (Polynomial.map_ne_zero (minpoly.ne_zero hc)) ?_⟩
    rw [IsScalarTower.algebraMap_eq k L M, ← Polynomial.map_map]
    exact map_dvd (Polynomial.mapRingHom (algebraMap L M))
      (minpoly.dvd_map_of_isScalarTower' k L M c)
  have hgen : IntermediateField.adjoin L S = ⊤ := hg
  have hA : Algebra.adjoin L S = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x hx ↦ (hS x hx).1.isAlgebraic)).mp hgen
  let : Algebra.IsIntegral L (Algebra.adjoin L S) :=
    Algebra.IsIntegral.adjoin (fun x hx ↦ (hS x hx).1)
  have hint (x : M) : IsIntegral L x := by
    have hx : x ∈ Algebra.adjoin L S := by
      rw [hA]
      exact Algebra.mem_top
    have hy : IsIntegral L (⟨x, hx⟩ : Algebra.adjoin L S) :=
      Algebra.IsIntegral.isIntegral _
    exact hy.map (Algebra.adjoin L S).val
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : Algebra.IsIntegral L M := ⟨hint⟩
  refine isGalois_iff.mpr ⟨inferInstance, normal_iff.mpr fun x ↦ ⟨hint x, ?_⟩⟩
  apply IntermediateField.splits_of_mem_adjoin L M hS
  rw [hgen]
  exact IntermediateField.mem_top
