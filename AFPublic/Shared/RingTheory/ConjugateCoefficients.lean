/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import AFPublic.Shared.FieldTheory.Galois.OrbitSpan
import Mathlib.Tactic

/-! # Extracting coefficients by conjugation of the constants -/

public section

open IntermediateField

namespace IsGalois

variable {k C L M : Type} [Field k] [Field C] [Field L] [Field M]
  [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
  [IsScalarTower k C M] [IsScalarTower k L M] [Normal k C] [IsGalois L M]

omit [IsGalois L M] in
/-- Restrict an automorphism over the function field to the normal constant field. -/
theorem restrict_constants_apply (σ : M ≃ₐ[L] M) (x : C) :
    algebraMap C M (restrictRestrictAlgEquivMapHom k C L M σ x) = σ (algebraMap C M x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) C x

/-- When the original field of constants is relatively algebraically closed,
the restrictions of the automorphisms have precisely that fixed field. -/
theorem fixed_constants (h : algebraicClosure k L = ⊥) (x : C)
    (hx : ∀ σ ∈ (restrictRestrictAlgEquivMapHom k C L M).range, σ x = x) :
    x ∈ Set.range (algebraMap k C) := by
  have hx' : algebraMap C M x ∈ Set.range (algebraMap L M) := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
    rw [← restrict_constants_apply (k := k), hx _ ⟨σ, rfl⟩]
  obtain ⟨y, hy⟩ := hx'
  have hy' : y ∈ algebraicClosure k L := by
    rw [mem_algebraicClosure_iff, ← isAlgebraic_algebraMap_iff (algebraMap L M).injective,
      hy, isAlgebraic_algebraMap_iff (algebraMap C M).injective]
    exact Algebra.IsAlgebraic.isAlgebraic x
  rw [h] at hy'
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hy'
  refine ⟨a, (algebraMap C M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply k C M, IsScalarTower.algebraMap_apply k L M, hy]

/-- A linear condition satisfied by all conjugate sums holds coefficient by
coefficient. The vectors can be rational functions or differential forms. -/
theorem mem_of_conjugate_sums {I W : Type} [Fintype I] [AddCommGroup W] [Module C W]
    (h : algebraicClosure k L = ⊥) {c : I → C} (hc : LinearIndependent k c)
    (P : Submodule C W) (w : I → W)
    (hw : ∀ σ : M ≃ₐ[L] M, (∑ i, restrictRestrictAlgEquivMapHom k C L M σ (c i) • w i) ∈ P)
    (i : I) : w i ∈ P := by
  classical
  let H := (restrictRestrictAlgEquivMapHom k C L M).range
  let S := (fun σ : C ≃ₐ[k] C ↦ fun j ↦ σ (c j)) '' (H : Set (C ≃ₐ[k] C))
  have hs : Submodule.span C S = ⊤ := span_orbit_eq_top H (fixed_constants (C := C) (M := M) h) hc
  let f := Fintype.linearCombination C w
  have hle : Submodule.span C S ≤ P.comap f := Submodule.span_le.mpr <| by
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact hw σ
  rw [hs] at hle
  have hi : f (Pi.single i 1) ∈ P := hle Submodule.mem_top
  simpa only [f, Fintype.linearCombination_apply_single, one_smul] using hi

end IsGalois
