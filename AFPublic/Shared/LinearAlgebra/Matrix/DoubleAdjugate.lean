/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The double-adjugate kernel of a raw matrix extension -/

@[expose] public section

noncomputable section

namespace Matrix

variable {R I J : Type*} [CommRing R] [IsDomain R]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem scalar_cancel_matrix {c : R} (hc : c ≠ 0) {X Y : Matrix I J R}
    (h : c • X = c • Y) : X = Y := by
  ext i j
  exact mul_left_cancel₀ hc (congrFun (congrFun h i) j)

omit [Fintype J] [DecidableEq J] in
/-- Nonzero determinant gives cancellation also on rectangular matrices. -/
theorem left_matrix_cancel_of_det_ne_zero (A : Matrix I I R) (hA : A.det ≠ 0)
    {X Y : Matrix I J R} (h : A * X = A * Y) : X = Y := by
  have he := congrArg (fun Z ↦ A.adjugate * Z) h
  simp only [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at he
  exact scalar_cancel_matrix hA he

omit [IsDomain R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem matrix_divisible {c : R} (X : Matrix I J R)
    (h : ∀ i j, c ∣ X i j) : ∃ Y : Matrix I J R, c • Y = X := by
  choose Y hY using h
  exact ⟨Y, funext fun i ↦ funext fun j ↦ (hY i j).symm⟩

/-- Every entry of the double adjugate belongs to the two-determinant ideal exactly
when the actual rectangular block is a polynomial matrix boundary. -/
theorem double_adjugate_mem_pair_iff [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hc : IsRelPrime A.det B.det) (H : Matrix I J R) :
    (∀ i j, (A.adjugate * H * B.adjugate) i j ∈ Ideal.span {A.det, B.det}) ↔
      ∃ S T : Matrix I J R, H = A * S + T * B := by
  constructor
  · intro hn
    have hsplit i j := Ideal.mem_span_pair.mp (hn i j)
    choose U₀ V₀ hUV using hsplit
    let U : Matrix I J R := U₀
    let V : Matrix I J R := V₀
    have hN : A.adjugate * H * B.adjugate = A.det • U + B.det • V := by
      ext i j
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using (hUV i j).symm
    have hleft : A.det • (H * B.adjugate - A * U) = B.det • (A * V) := by
      have he := congrArg (fun Z ↦ A * Z) hN
      have he' : A.det • (H * B.adjugate) =
          A.det • (A * U) + B.det • (A * V) := by
        simpa only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate,
          Matrix.smul_mul, Matrix.one_mul] using he
      rw [smul_sub, he', add_sub_cancel_left]
    obtain ⟨T, hT⟩ := matrix_divisible (H * B.adjugate - A * U) (fun i j ↦
      hc.symm.dvd_of_dvd_mul_left ⟨(A * V) i j, congrFun (congrFun hleft i) j⟩)
    have hTV : A.adjugate * T = V := by
      apply scalar_cancel_matrix hB
      calc
        B.det • (A.adjugate * T) = A.adjugate * (B.det • T) := (Matrix.mul_smul _ _ _).symm
        _ = A.adjugate * H * B.adjugate - A.det • U := by
          rw [hT, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul,
            Matrix.smul_mul, Matrix.one_mul]
        _ = B.det • V := by rw [hN, add_sub_cancel_left]
    have hright : B.det • (A.adjugate * H - V * B) = A.det • (U * B) := by
      have he := congrArg (fun Z ↦ Z * B) hN
      have he' : B.det • (A.adjugate * H) =
          A.det • (U * B) + B.det • (V * B) := by
        simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul,
          Matrix.mul_smul, Matrix.mul_one] using he
      rw [smul_sub, he', add_sub_cancel_right]
    obtain ⟨S, hS⟩ := matrix_divisible (A.adjugate * H - V * B) (fun i j ↦
      hc.dvd_of_dvd_mul_left ⟨(U * B) i j, congrFun (congrFun hright i) j⟩)
    have hfinal : A.adjugate * H = A.adjugate * (A * S + T * B) := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc A.adjugate A S, adjugate_mul, Matrix.smul_mul,
        Matrix.one_mul,
        ← Matrix.mul_assoc A.adjugate T B, hTV, hS, sub_add_cancel]
    have he := congrArg (fun Z ↦ A * Z) hfinal
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul] at he
    exact ⟨S, T, scalar_cancel_matrix hA he⟩
  · rintro ⟨S, T, rfl⟩
    have he := adjugate_extension_boundary A B (-S) T
    have hN : A.adjugate * (A * S + T * B) * B.adjugate =
        A.det • (S * B.adjugate) + B.det • (A.adjugate * T) := by
      simpa only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, sub_neg_eq_add, add_comm] using he
    intro i j
    rw [hN]
    exact Ideal.mem_span_pair.mpr ⟨(S * B.adjugate) i j, (A.adjugate * T) i j, by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩

/-- The polynomial boundary map, with both rectangular splitting matrices retained. -/
def rawMatrixBoundary (A : Matrix I I R) (B : Matrix J J R) :
    (Matrix I J R × Matrix I J R) →ₗ[R] Matrix I J R where
  toFun P := A * P.1 + P.2 * B
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- The actual raw extension quotient, before restriction or target localization. -/
abbrev RawExtensionQuotient (A : Matrix I I R) (B : Matrix J J R) :=
  Matrix I J R ⧸ LinearMap.range (rawMatrixBoundary A B)

/-- The double-adjugate map on the raw quotient is injective, with its exact formula. -/
theorem rawExtensionQuotient_embedding [DecompositionMonoid R]
    (A : Matrix I I R) (B : Matrix J J R) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hc : IsRelPrime A.det B.det) :
    ∃ F : RawExtensionQuotient A B →ₗ[R] (I → J → R ⧸ Ideal.span {A.det, B.det}),
      Function.Injective F ∧ ∀ H i j,
        F ((LinearMap.range (rawMatrixBoundary A B)).mkQ H) i j =
          Ideal.Quotient.mk _ ((A.adjugate * H * B.adjugate) i j) := by
  let K := Ideal.span {A.det, B.det}
  let N : Matrix I J R →ₗ[R] Matrix I J R :=
    { toFun := fun H ↦ A.adjugate * H * B.adjugate
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp [Matrix.mul_smul, Matrix.smul_mul] }
  let q : Matrix I J R →ₗ[R] (I → J → R ⧸ K) :=
    LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
      (K : Submodule R R).mkQ.comp ((LinearMap.proj j).comp ((LinearMap.proj i).comp N))
  have hk : LinearMap.ker q = LinearMap.range (rawMatrixBoundary A B) := by
    ext H
    simp only [LinearMap.mem_ker, q, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, funext_iff, Pi.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (∀ i j, (A.adjugate * H * B.adjugate) i j ∈ K) ↔ _
    rw [double_adjugate_mem_pair_iff A B hA hB hc H]
    exact ⟨fun ⟨S, T, h⟩ ↦ ⟨(S, T), h.symm⟩, fun ⟨⟨S, T⟩, h⟩ ↦ ⟨S, T, h.symm⟩⟩
  let F := (LinearMap.range (rawMatrixBoundary A B)).liftQ q hk.ge
  exact ⟨F, LinearMap.ker_eq_bot.mp
    ((LinearMap.range (rawMatrixBoundary A B)).ker_liftQ_eq_bot q hk.ge hk.le),
      fun _ _ _ ↦ rfl⟩

end Matrix
