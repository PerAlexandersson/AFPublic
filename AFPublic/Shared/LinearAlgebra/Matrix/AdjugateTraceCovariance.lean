/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateTracePairing
import Mathlib.Tactic

/-! # The doubled character of a two-extension trace -/

public noncomputable section

namespace Matrix

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

private theorem adjugate_left_action (P A H : Matrix I I R) :
    (P * A).adjugate * (P * H) = P.det • (A.adjugate * H) := by
  rw [adjugate_mul_distrib]
  calc
    _ = A.adjugate * ((P.adjugate * P) * H) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

private theorem adjugate_right_action (H B Q : Matrix I I R) :
    (H * Q) * (B * Q).adjugate = Q.det • (H * B.adjugate) := by
  rw [adjugate_mul_distrib]
  calc
    _ = H * ((Q * Q.adjugate) * B.adjugate) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

theorem adjugateTracePairing_left_mul (P A B H K : Matrix I I R) :
    adjugateTracePairing (P * A) (P * B) (P * H) (P * K) =
      P.det ^ 2 * adjugateTracePairing A B H K := by
  have he : (P * A).adjugate * (P * H) * (P * B).adjugate * (P * K) =
      P.det ^ 2 • (A.adjugate * H * B.adjugate * K) := by
    rw [Matrix.mul_assoc ((P * A).adjugate * (P * H)), adjugate_left_action,
      adjugate_left_action, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [pow_two, Matrix.mul_assoc]
  rw [adjugateTracePairing_apply, he, trace_smul, adjugateTracePairing_apply, smul_eq_mul]
  ring

theorem adjugateTracePairing_right_mul (Q A B H K : Matrix I I R) :
    adjugateTracePairing (A * Q) (B * Q) (H * Q) (K * Q) =
      Q.det ^ 2 * adjugateTracePairing A B H K := by
  have he : trace ((A * Q).adjugate * (H * Q) * (B * Q).adjugate * (K * Q)) =
      Q.det ^ 2 * trace (A.adjugate * H * B.adjugate * K) := by
    calc
      _ = trace (((H * Q) * (B * Q).adjugate) * ((K * Q) * (A * Q).adjugate)) := by
        simpa only [Matrix.mul_assoc] using
          trace_mul_comm (A * Q).adjugate ((H * Q) * (B * Q).adjugate * (K * Q))
      _ = Q.det ^ 2 * trace (H * B.adjugate * K * A.adjugate) := by
        rw [adjugate_right_action, adjugate_right_action, Matrix.smul_mul, Matrix.mul_smul,
          trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
        simp only [pow_two, mul_assoc]
      _ = _ := by
        congr 1
        simpa only [Matrix.mul_assoc] using trace_mul_comm (H * B.adjugate * K) A.adjugate
  rw [adjugateTracePairing_apply, he, adjugateTracePairing_apply]
  ring

theorem adjugateTracePairing_covariance (P Q A B H K : Matrix I I R) :
    adjugateTracePairing (P * A * Q) (P * B * Q) (P * H * Q) (P * K * Q) =
      (P.det * Q.det) ^ 2 * adjugateTracePairing A B H K := by
  rw [adjugateTracePairing_right_mul, adjugateTracePairing_left_mul]
  ring

end Matrix
