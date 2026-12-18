/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Conductor membership for a rank-one column jet -/

public section

namespace Matrix

variable {F I : Type*} [Field F] [Fintype I]

/-- At a primitive column, the original matrix and its first derivative
control the conductor membership of the row contribution. -/
theorem columnJet_conductor (S : Subring F) (C : Submodule S F) (B D : Matrix I I F)
    (w v l m : I → F) (hB : B = vecMulVec w l)
    (hD : D = vecMulVec v l + vecMulVec w m)
    (hBC : ∀ i j, B i j ∈ C) (hDC : ∀ i j, D i j ∈ C)
    (hw : ∀ i, w i ∈ S) (hv : ∀ i, v i ∈ S)
    (hprim : ∃ t : I → S, ∑ i, (t i : F) * w i = 1) :
    ∀ i j, vecMulVec w m i j ∈ C := by
  obtain ⟨t, ht⟩ := hprim
  have row_mem (r : I → F) (hr : ∀ i j, w i * r j ∈ C) (j : I) : r j ∈ C := by
    have hs : (∑ i, t i • (w i * r j)) ∈ C :=
      C.sum_mem fun i _ ↦ C.smul_mem (t i) (hr i j)
    simpa only [Subring.smul_def, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, ht, one_mul] using
      hs
  have hl := row_mem l (fun i j ↦ by simpa only [hB, vecMulVec_apply] using hBC i j)
  have hm := row_mem m (fun i j ↦ by
    have hvC : v i * l j ∈ C := C.smul_mem (⟨v i, hv i⟩ : S) (hl j)
    have hsum : v i * l j + w i * m j ∈ C := by
      rw [hD] at hDC
      exact hDC i j
    simpa only [add_sub_cancel_left] using C.sub_mem hsum hvC)
  intro i j
  rw [vecMulVec_apply]
  exact C.smul_mem (⟨w i, hw i⟩ : S) (hm j)

end Matrix
