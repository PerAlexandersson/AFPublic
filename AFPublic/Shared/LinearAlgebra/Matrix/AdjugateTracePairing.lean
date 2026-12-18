/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Bilinear
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
import Mathlib.Tactic

/-! # The two-extension adjugate trace pairing -/

public noncomputable section

namespace Matrix

variable {R I J : Type*} [CommRing R]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

@[expose] def adjugateTracePairing (A : Matrix I I R) (B : Matrix J J R) :
    Matrix I J R →ₗ[R] Matrix J I R →ₗ[R] R where
  toFun H :=
    { toFun := fun K ↦ -trace (A.adjugate * H * B.adjugate * K)
      map_add' := by intros; simp [Matrix.mul_add, trace_add, add_comm]
      map_smul' := by intros; simp [Matrix.mul_smul, trace_smul] }
  map_add' H H' := by ext K; simp [Matrix.mul_add, Matrix.add_mul, trace_add, add_comm]
  map_smul' c H := by ext K; simp [Matrix.mul_smul, Matrix.smul_mul, trace_smul]

theorem adjugateTracePairing_apply (A : Matrix I I R) (B : Matrix J J R)
    (H : Matrix I J R) (K : Matrix J I R) :
    adjugateTracePairing A B H K = -trace (A.adjugate * H * B.adjugate * K) := rfl

theorem adjugateTracePairing_swap (A : Matrix I I R) (B : Matrix J J R)
    (H : Matrix I J R) (K : Matrix J I R) :
    adjugateTracePairing A B H K = adjugateTracePairing B A K H := by
  simp only [adjugateTracePairing_apply]
  congr 1
  simpa only [Matrix.mul_assoc] using trace_mul_comm (A.adjugate * H) (B.adjugate * K)

theorem adjugateTracePairing_boundary_left (A : Matrix I I R) (B : Matrix J J R)
    (S T : Matrix I J R) (K : Matrix J I R) :
    adjugateTracePairing A B (A * S + T * B) K =
      -(A.det * trace (S * B.adjugate * K)) - B.det * trace (A.adjugate * T * K) := by
  have hb : A.adjugate * (A * S + T * B) * B.adjugate =
      A.det • (S * B.adjugate) + B.det • (A.adjugate * T) := by
    simpa only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, sub_neg_eq_add, add_comm] using
      adjugate_extension_boundary A B (-S) T
  rw [adjugateTracePairing_apply, hb, Matrix.add_mul]
  simp only [Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  ring

theorem adjugateTracePairing_boundary_right (A : Matrix I I R) (B : Matrix J J R)
    (H : Matrix I J R) (S T : Matrix J I R) :
    adjugateTracePairing A B H (B * S + T * A) =
      -(B.det * trace (S * A.adjugate * H)) - A.det * trace (B.adjugate * T * H) := by
  rw [adjugateTracePairing_swap, adjugateTracePairing_boundary_left]

theorem adjugateTracePairing_map {S : Type*} [CommRing S] (φ : R →+* S)
    (A : Matrix I I R) (B : Matrix J J R) (H : Matrix I J R) (K : Matrix J I R) :
    φ (adjugateTracePairing A B H K) =
      adjugateTracePairing (A.map φ) (B.map φ) (H.map φ) (K.map φ) := by
  have ha : A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate A
  have hb : B.adjugate.map φ = (B.map φ).adjugate := φ.map_adjugate B
  simp only [adjugateTracePairing_apply, map_neg, AddMonoidHom.map_trace φ,
    Matrix.map_mul, ha, hb]

end Matrix
