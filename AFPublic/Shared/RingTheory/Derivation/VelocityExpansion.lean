/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Derivation.Basic
import AFPublic.Shared.RingTheory.Derivation.ChartBound

/-! # Expanding coefficient velocities in parameter directions -/

public section

namespace ParameterCurve

/-- An expansion on coefficient generators determines the velocity throughout the field
they generate over the fixed subfield. -/
theorem velocity_expansion {B K F : Type} [Field B] [Field K] [Field F]
    [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F]
    (L : IntermediateField B F) (S s : Set K) [Fintype s]
    (Y : s → Derivation ℤ K K) (Z : s → Derivation ℤ F F)
    (hz : ∀ i, ∀ x ∈ L, Z i x = 0)
    (hy : ∀ i a, Z i (algebraMap K F a) = algebraMap K F (Y i a))
    (D : Derivation ℤ F F) (d : Derivation ℤ K K) (hD : ∀ x ∈ L, D x = 0)
    (hd : ∀ a, D (algebraMap K F a) = algebraMap K F (d a))
    (he : ∀ a ∈ S, d a = ∑ i : s, d i.val * Y i a) {w : F}
    (hw : w ∈ IntermediateField.adjoin L (algebraMap K F '' S)) :
    D w = ∑ i : s, algebraMap K F (d i.val) * Z i w := by
  let D' : Derivation ℤ F F := ∑ i : s, algebraMap K F (d i.val) • Z i
  have heval (a : F) : D' a = ∑ i : s, algebraMap K F (d i.val) * Z i a := by
    let ev : Derivation ℤ F F →+ F :=
      { toFun := fun X ↦ X a
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change ev (∑ i : s, algebraMap K F (d i.val) • Z i) = _
    rw [map_sum]
    rfl
  have hL : D - D' ∈ Derivation.relative L F := by
    refine (Derivation.mem_relative _).mpr fun a ↦ ?_
    change (D - D') a.val = 0
    have hZ (i : s) : Z i a.val = 0 := hz i _ a.property
    simp only [_root_.sub_apply, hD _ a.property, heval, hZ,
      mul_zero, Finset.sum_const_zero, sub_self]
  have hgen (a : S) : (D - D') (algebraMap K F a.val) = 0 := by
    rw [_root_.sub_apply, hd, he a.val a.property, map_sum, heval]
    simp only [map_mul, hy, sub_self]
  rw [Set.image_eq_range] at hw
  have h := Derivation.apply_eq_zero_of_mem_adjoin hL hgen hw
  rw [_root_.sub_apply, heval] at h
  exact sub_eq_zero.mp h

end ParameterCurve
