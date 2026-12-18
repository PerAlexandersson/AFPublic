/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import AFPublic.Shared.RingTheory.Derivation.RegularForm
import AFPublic.Shared.RingTheory.Derivation.ChartTrace
import all AFPublic.Shared.RingTheory.Derivation.RegularAlternating
import all AFPublic.Shared.RingTheory.Derivation.RegularForm

/-! # Regular forms kill directions of a rational extension -/

public section

namespace Derivation

open IntermediateField

/-- A regular form over the smaller field vanishes on the relative
derivations of a purely transcendental extension of the larger field. -/
theorem RegularForm.rational_vertical {k L K I : Type} [Field k] [Field L] [Field K]
    [CharZero L] [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K] [Finite I]
    {α : Module.Dual K (Derivation ℤ K K)} (h : RegularForm k α) {x : I → K}
    (hi : AlgebraicIndependent L x) (hg : adjoin L (Set.range x) = ⊤)
    (X : Derivation ℤ K K) (hX : X ∈ relative L K) : α X = 0 := by
  let E := adjoin L (Set.range x)
  have hm (y : K) : y ∈ E := by
    change y ∈ adjoin L (Set.range x)
    rw [hg]
    exact mem_top
  let : FiniteDimensional E K :=
    Module.Finite.of_surjective (Algebra.linearMap E K) fun y ↦ ⟨⟨y, hm y⟩, rfl⟩
  let ω : (Derivation ℤ K K) [⋀^Unit]→ₗ[K] K :=
    AlternatingMap.ofSubsingleton K (Derivation ℤ K K) K () α
  have hω : RegularAlternating L ω := by
    intro S hS hS' Y hY hYS
    let : IsDiscreteValuationRing (S.restrictScalars k) := hS
    let : IsFractionRing (S.restrictScalars k) K := hS'
    have hrel : Y () ∈ relative k K := by
      apply (mem_relative _).mpr
      intro a
      rw [IsScalarTower.algebraMap_apply k L K]
      exact (mem_relative _).mp (hY ()) _
    change α (Y ()) ∈ S
    exact h (S.restrictScalars k) (Y ()) hrel (hYS ())
  change ω (fun _ : Unit ↦ X) = 0
  exact hω.zero_of_chart hi (fun Y _ _ ↦ hm (ω Y)) (fun _ ↦ X) (fun _ ↦ hX)

end Derivation
