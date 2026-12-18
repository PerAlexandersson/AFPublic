/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
import AFPublic.Shared.RingTheory.Derivation.FieldLift
import AFPublic.Shared.RingTheory.Derivation.FixedFactors
import AFPublic.Shared.LinearAlgebra.FactorThrough

/-! # Lifting a derivation while fixing finitely many functions -/

public section

namespace Derivation

open KaehlerDifferential

/-- The obstructions to fixing a finite list in a field extension are detected
by finitely many constants. Subtract a relative derivation from any lift. -/
theorem lift_fixing (K : Type) {E : Type} [Field K] [Field E] [Algebra K E]
    (S : Set E) (hs : S.Finite) :
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [CharZero k] [Algebra k K],
      s ⊆ Set.range (algebraMap k K) → ∀ X : Derivation k K K,
        ∃ Y : Derivation ℤ E E, (∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) ∧
          ∀ z ∈ S, Y z = 0 := by
  obtain ⟨s, hfin, h⟩ := fixed_factors K S hs
  refine ⟨s, hfin, ?_⟩
  intro k _ _ _ hk X
  obtain ⟨Y, he⟩ := field_lift (E := E) X
  have hy (z : K) (hz : z ∈ s) : Y (algebraMap K E z) = 0 := by
    obtain ⟨a, rfl⟩ := hk hz
    rw [he, X.map_algebraMap, map_zero]
  let M := Submodule.span E (D ℤ E '' S)
  obtain ⟨q, hq⟩ := LinearMap.exists_comp_of_ker_le
    ((KaehlerDifferential.map ℤ K E E).comp M.subtype)
    (Y.liftKaehlerDifferential.comp M.subtype) (fun u hu ↦ h Y hy u u.property hu)
  let Z := q.compDer (D K E)
  refine ⟨Y - Z.restrictScalars ℤ, ?_, ?_⟩
  · intro z
    change Y _ - Z (algebraMap K E z) = _
    rw [Z.map_algebraMap, sub_zero, he]
  · intro z hz
    have hr := LinearMap.congr_fun hq ⟨D ℤ E z, Submodule.subset_span (Set.mem_image_of_mem _ hz)⟩
    change q (map ℤ K E E (D ℤ E z)) = Y.liftKaehlerDifferential (D ℤ E z) at hr
    rw [map_D, liftKaehlerDifferential_comp_D] at hr
    exact sub_eq_zero.mpr hr.symm

end Derivation
