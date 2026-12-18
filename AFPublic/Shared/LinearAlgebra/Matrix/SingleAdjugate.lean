/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Divisibility.Units

/-! # The single-adjugate criterion for a matrix presentation -/

public section

namespace Matrix

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- A boundary after multiplication by a scalar gives adjugate ideal membership
after multiplication by the same scalar. -/
theorem single_adjugate_mem_pair_of_smul_eq (A : Matrix I I R) (d u : R)
    {V S T : Matrix I J R} (h : u • V = A * S + d • T) :
    ∀ i j, u * (A.adjugate * V) i j ∈ Ideal.span {A.det, d} := by
  have he : u • (A.adjugate * V) = A.det • S + d • (A.adjugate * T) := by
    simpa only [Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc, adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul] using congrArg (fun Z ↦ A.adjugate * Z) h
  intro i j
  apply Ideal.mem_span_pair.mpr
  refine ⟨S i j, (A.adjugate * T) i j, ?_⟩
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using
    (congrFun (congrFun he i) j).symm

/-- If the determinant and the scalar are relatively prime, adjugate ideal
membership characterizes the boundaries modulo that scalar. -/
theorem single_adjugate_mem_pair_iff [IsDomain R] [DecompositionMonoid R]
    (A : Matrix I I R) (d : R) (hA : A.det ≠ 0) (hc : IsRelPrime A.det d)
    (V : Matrix I J R) :
    (∀ i j, (A.adjugate * V) i j ∈ Ideal.span {A.det, d}) ↔
      ∃ S T : Matrix I J R, V = A * S + d • T := by
  constructor
  · intro hn
    have hsplit i j := Ideal.mem_span_pair.mp (hn i j)
    choose S₀ W₀ hSW using hsplit
    let S : Matrix I J R := S₀
    let W : Matrix I J R := W₀
    have hN : A.adjugate * V = A.det • S + d • W := by
      ext i j
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using (hSW i j).symm
    have hleft : A.det • (V - A * S) = d • (A * W) := by
      have he : A.det • V = A.det • (A * S) + d • (A * W) := by
        simpa only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate,
          Matrix.smul_mul, Matrix.one_mul] using congrArg (fun Z ↦ A * Z) hN
      rw [smul_sub, he, add_sub_cancel_left]
    have hdvd (i : I) (j : J) : A.det ∣ (A * W) i j :=
      hc.dvd_of_dvd_mul_left ⟨(V - A * S) i j, (congrFun (congrFun hleft i) j).symm⟩
    choose T₀ hT using hdvd
    let T : Matrix I J R := T₀
    have hv : V - A * S = d • T := by
      ext i j
      apply mul_left_cancel₀ hA
      change A.det * (V - A * S) i j = A.det * (d * T i j)
      calc
        _ = d * (A * W) i j := congrFun (congrFun hleft i) j
        _ = d * (A.det * T i j) := by rw [hT i j]
        _ = _ := mul_left_comm _ _ _
    exact ⟨S, T, sub_eq_iff_eq_add'.mp hv⟩
  · rintro ⟨S, T, h⟩
    have he : (1 : R) • V = A * S + d • T := by rwa [one_smul]
    simpa only [one_mul] using single_adjugate_mem_pair_of_smul_eq A d 1 he

end Matrix
