/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ChartDirections
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import AFPublic.Shared.RingTheory.Derivation.PrescribedValues

/-! # Dimension bounds from fixed rational chart coordinates -/

public section

namespace Derivation

open Module

variable {F K I J : Type} [Field F] [Field K] [Algebra F K]

/-- Independent parameters have arbitrary first-order variations. -/
theorem chartEval_surjective [CharZero F] [Finite I] {x : I → K}
    (hx : AlgebraicIndependent F x) : Function.Surjective (chartEval (relative F K) x) := by
  intro w
  obtain ⟨D, hD⟩ := hx.exists_derivation w
  exact ⟨⟨D.restrictScalars ℤ, (mem_relative _).mpr D.map_algebraMap⟩, funext hD⟩

/-- The possible changes in a rational chart while fixing an independent family
occupy at most the difference of the two coordinate counts. -/
theorem chart_bound [CharZero F] [Fintype I] [Fintype J] (x : I → K) (y : J → K)
    (hx : AlgebraicIndependent F x) (hy : AlgebraicIndependent F y)
    (hm : ∀ j, y j ∈ IntermediateField.adjoin F (Set.range x))
    (V A : Submodule K (Derivation ℤ K K)) [FiniteDimensional K V]
    (hV : V ≤ relative F K) (hA : A ≤ V) (hv : ∀ D ∈ V, ∀ j, D (y j) = 0)
    (ha : ∀ D ∈ V, (∀ i, D (x i) = 0) → D ∈ A)
    {r : ℕ} (hr : finrank K A + r = finrank K V) : r + Fintype.card J ≤ Fintype.card I := by
  let ex := chartEval (relative F K) x
  let ey := chartEval (relative F K) y
  have hxS : Function.Surjective ex := chartEval_surjective hx
  have hyS : Function.Surjective ey := chartEval_surjective hy
  have hker : LinearMap.ker ex ≤ LinearMap.ker ey := by
    intro D hD
    rw [LinearMap.mem_ker] at hD ⊢
    funext j
    exact apply_eq_zero_of_mem_adjoin D.property (fun i ↦ congrFun hD i) (hm j)
  let g := ex.liftOfSurjective hxS ⟨ey, hker⟩
  have hg (D : relative F K) : g (ex D) = ey D :=
    LinearMap.equivOfSurjective_apply hxS hker
  have hgS : Function.Surjective g := by
    intro z
    obtain ⟨D, hD⟩ := hyS z
    exact ⟨ex D, (hg D).trans hD⟩
  let f := chartEval V x
  have hR : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨D, rfl⟩
    change g (ex ⟨D.val, hV D.property⟩) = 0
    rw [hg]
    exact funext fun j ↦ hv D.val D.property j
  have hK : finrank K (LinearMap.ker f) ≤ finrank K A := by
    let _ : FiniteDimensional K A :=
      Module.Finite.of_injective (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
    let e := (V.subtype.comp (LinearMap.ker f).subtype).codRestrict A fun D ↦
      ha D.val.val D.val.property (fun i ↦ congrFun (LinearMap.mem_ker.mp D.property) i)
    refine LinearMap.finrank_le_finrank_of_injective (f := e) fun D E he ↦ ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z : A ↦ z.val) he))
  have hgdim := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hgS, finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hgdim
  have hfdim := f.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono hR
  lia

end Derivation
