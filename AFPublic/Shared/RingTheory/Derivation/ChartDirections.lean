/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Choose
import AFPublic.Shared.RingTheory.Derivation.PrescribedValues
import TauCeti.RingTheory.Derivation.Algebraic

/-! # Coordinate directions for relative derivations -/

public section

namespace Derivation

section

variable {F K I : Type} [Field F] [Field K] [Algebra F K]

/-- A relative derivation that annihilates the generators also annihilates
their generated intermediate field. -/
theorem apply_eq_zero_of_mem_adjoin {x : I → K} {D : Derivation ℤ K K}
    (hD : D ∈ relative F K) (hx : ∀ i, D (x i) = 0) {a : K}
    (ha : a ∈ IntermediateField.adjoin F (Set.range x)) : D a = 0 := by
  refine IntermediateField.adjoin_induction F (motive := fun b _ ↦ D b = 0)
    ?_ ((mem_relative D).mp hD) ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    exact hx i
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a _ ha
    rw [leibniz_inv, ha, smul_zero]
  · intro a b _ _ ha hb
    rw [leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- Evaluate a tangent vector on a family of chart parameters. -/
@[expose] def chartEval (V : Submodule K (Derivation ℤ K K)) (x : I → K) :
    V →ₗ[K] (I → K) where
  toFun D i := D.val (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Agreement on the chart determines the derivative of each element algebraic
over its coordinates, regardless of the other parameters in the ambient field. -/
theorem eq_on_chart_algebraic [CharZero K] {x : I → K} {X Y : Derivation ℤ K K}
    (hX : X ∈ relative F K) (hY : Y ∈ relative F K) (hxy : ∀ i, X (x i) = Y (x i))
    {z : K} (hz : IsAlgebraic (IntermediateField.adjoin F (Set.range x)) z) :
    X z = Y z := by
  let L := IntermediateField.adjoin F (Set.range x)
  exact sub_eq_zero.mp ((X - Y).apply_eq_zero_of_isAlgebraic
    (B := L.toSubalgebra.restrictScalars ℤ)
    (fun _ ha ↦ apply_eq_zero_of_mem_adjoin (x := x) ((relative F K).sub_mem hX hY)
      (fun i ↦ sub_eq_zero.mpr (hxy i)) ha) hz)

/-- Coordinate directions recover a derivation on the algebraic part of the chart. -/
theorem chart_expansion [CharZero K] [Fintype I] [DecidableEq I] {x : I → K}
    (Y : I → Derivation ℤ K K) (hy : ∀ i, Y i ∈ relative F K)
    (hval : ∀ i j, Y i (x j) = if j = i then 1 else 0)
    {X : Derivation ℤ K K} (hX : X ∈ relative F K)
    {z : K} (hz : IsAlgebraic (IntermediateField.adjoin F (Set.range x)) z) :
    X z = ∑ i, X (x i) * Y i z := by
  let V := ∑ i, X (x i) • Y i
  have hV : V ∈ relative F K := Submodule.sum_mem _ fun i _ ↦ (relative F K).smul_mem _ (hy i)
  have he (a : K) : V a = ∑ i, X (x i) * Y i a := by
    change (↑(∑ i, X (x i) • Y i) : K →ₗ[ℤ] K) a = _
    simp only [coe_sum_linearMap, LinearMap.sum_apply, coeFn_coe, _root_.smul_apply, smul_eq_mul]
  rw [← he]
  apply eq_on_chart_algebraic (x := x) hX hV _ hz
  intro i
  simp only [he, hval, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]

end

/-- Relative derivations are determined by their values on a family of field
generators over which the field extension is finite. -/
theorem eq_of_chart_values {k K J : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] {x : J → K}
    [FiniteDimensional (IntermediateField.adjoin k (Set.range x)) K]
    {X V : Derivation ℤ K K} (hX : X ∈ relative k K) (hV : V ∈ relative k K)
    (hv : ∀ i, X (x i) = V (x i)) : X = V := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact Derivation.ext fun a ↦ eq_on_chart_algebraic (x := x) hX hV hv
    (Algebra.IsAlgebraic.isAlgebraic a)

/-- Coordinate derivations for an independent family span the relative derivations
when the field is finite over the field of those coordinates. -/
theorem exists_chart_directions {k K J : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Finite J] [DecidableEq J] {x : J → K} (hx : AlgebraicIndependent k x)
    [FiniteDimensional (IntermediateField.adjoin k (Set.range x)) K] :
    ∃ Y : J → Derivation ℤ K K, (∀ j, Y j ∈ relative k K) ∧
      (∀ j l, Y j (x l) = if l = j then 1 else 0) ∧
      relative k K ≤ Submodule.span K (Set.range Y) := by
  let : Fintype J := Fintype.ofFinite J
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose C hC using fun j : J ↦ hx.exists_derivation (fun l ↦ if l = j then 1 else 0)
  let Y (j : J) : Derivation ℤ K K := (C j).restrictScalars ℤ
  have hr (j : J) : Y j ∈ relative k K := (mem_relative _).mpr (C j).map_algebraMap
  have hy (j l : J) : Y j (x l) = if l = j then 1 else 0 := hC j l
  refine ⟨Y, hr, hy, ?_⟩
  intro X hX
  have he : X = ∑ j, X (x j) • Y j := by
    apply Derivation.ext
    intro a
    change X a = (↑(∑ j, X (x j) • Y j) : K →ₗ[ℤ] K) a
    simp only [coe_sum_linearMap, LinearMap.sum_apply, coeFn_coe, _root_.smul_apply, smul_eq_mul]
    exact chart_expansion (x := x) Y hr hy hX (Algebra.IsAlgebraic.isAlgebraic a)
  rw [he]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

end Derivation
