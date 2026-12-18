/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # Determinant of a two-term complex with a fixed subcomplex -/

@[expose] public section

namespace LinearMap

variable {k V W : Type*} [Field k]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- A subcomplex and its quotient determine the determinant, without any condition on
the off-diagonal component. -/
theorem det_of_subcomplex (f : (V × W) →ₗ[k] (V × W)) (a : V →ₗ[k] V) (b : W →ₗ[k] W)
    (ha : ∀ v, f (v, 0) = (a v, 0)) (hb : ∀ w, (f (0, w)).2 = b w) :
    f.det = a.det * b.det := by
  classical
  let e := Module.finBasis k V
  let e' := Module.finBasis k W
  let c := (LinearMap.fst k V W).comp (f.comp (LinearMap.inr k V W))
  have hm : LinearMap.toMatrix (e.prod e') (e.prod e') f =
      Matrix.fromBlocks (LinearMap.toMatrix e e a) (LinearMap.toMatrix e' e c)
        0 (LinearMap.toMatrix e' e' b) := by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, ha]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, c]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, ha]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, hb]
  rw [← LinearMap.det_toMatrix (e.prod e'), hm, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

end LinearMap
