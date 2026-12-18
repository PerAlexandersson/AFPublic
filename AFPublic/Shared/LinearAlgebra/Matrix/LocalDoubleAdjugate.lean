/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Choose
import AFPublic.Shared.LinearAlgebra.Matrix.ResidueCycle

/-!
# Clearing denominators in the double-adjugate criterion

When vanishing at a point means membership in a two-determinant ideal after clearing a
denominator, vanishing of the evaluated double adjugate implies that one denominator
makes the entire rectangular matrix a boundary.
-/

public section

namespace Matrix

private theorem gcd_smul_boundary_of_mem_pair {R I J : Type} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I R) (B : Matrix J J R) (H : Matrix I J R)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hn : ∀ i j, (A.adjugate * H * B.adjugate) i j ∈ Ideal.span {A.det, B.det}) :
    ∃ S T : Matrix I J R, GCDMonoid.gcd A.det B.det • H = A * S + T * B := by
  let c := GCDMonoid.gcd A.det B.det
  have divide (a b : R) (X Y : Matrix I J R) (h : a • X = b • Y) :
      ∃ Z : Matrix I J R, b • Z = GCDMonoid.gcd a b • X := by
    have hdvd (i : I) (j : J) : b ∣ GCDMonoid.gcd a b * X i j := by
      rw [gcd_comm a b]
      exact dvd_gcd_mul_of_dvd_mul ⟨Y i j, congrFun (congrFun h i) j⟩
    choose Z hZ using hdvd
    exact ⟨Z, funext fun i ↦ funext fun j ↦ (hZ i j).symm⟩
  have cancel {a : R} (ha₀ : a ≠ 0) {X Y : Matrix I J R} (h : a • X = a • Y) : X = Y :=
    funext fun i ↦ funext fun j ↦ mul_left_cancel₀ ha₀ (congrFun (congrFun h i) j)
  have hsplit i j := Ideal.mem_span_pair.mp (hn i j)
  choose U₀ V₀ hUV using hsplit
  let U : Matrix I J R := U₀
  let V : Matrix I J R := V₀
  have hN : A.adjugate * H * B.adjugate = A.det • U + B.det • V := by
    ext i j
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using (hUV i j).symm
  have hleft : A.det • (H * B.adjugate - A * U) = B.det • (A * V) := by
    have he := congrArg (fun Z ↦ A * Z) hN
    have he' : A.det • (H * B.adjugate) = A.det • (A * U) + B.det • (A * V) := by
      simpa only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul] using he
    rw [smul_sub, he', add_sub_cancel_left]
  obtain ⟨T, hT⟩ := divide A.det B.det _ _ hleft
  have hright : B.det • (A.adjugate * H - V * B) = A.det • (U * B) := by
    have he := congrArg (fun Z ↦ Z * B) hN
    have he' : B.det • (A.adjugate * H) = A.det • (U * B) + B.det • (V * B) := by
      simpa only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul,
        Matrix.mul_smul, Matrix.mul_one] using he
    rw [smul_sub, he', add_sub_cancel_right]
  obtain ⟨S, hS⟩ := divide B.det A.det _ _ hright
  rw [gcd_comm B.det A.det] at hS
  change B.det • T = c • (H * B.adjugate - A * U) at hT
  change A.det • S = c • (A.adjugate * H - V * B) at hS
  have hTV : A.det • T = c • (A * V) := by
    apply cancel hb
    calc
      B.det • (A.det • T) = A.det • (B.det • T) := smul_comm _ _ _
      _ = c • (A.det • (H * B.adjugate - A * U)) := by rw [hT, smul_comm A.det c]
      _ = B.det • (c • (A * V)) := by rw [hleft, smul_comm c B.det]
  refine ⟨S, T, cancel ha ?_⟩
  have he := congrArg (fun Z ↦ A * Z) hS
  have hAS : A.det • (A * S) = c • (A.det • H - (A * V) * B) := by
    simpa only [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul] using he
  calc
    A.det • (c • H) = c • (A.det • H) := smul_comm _ _ _
    _ = c • (A.det • H - (A * V) * B) + c • ((A * V) * B) := by
      rw [smul_sub, sub_add_cancel]
    _ = A.det • (A * S + T * B) := by
      rw [smul_add, hAS, ← Matrix.smul_mul A.det T B, hTV, Matrix.smul_mul]

/-- A locally vanishing double adjugate gives a matrix boundary after multiplying
by a single scalar nonvanishing at the point. The common determinant factors may
be absorbed into this scalar. -/
theorem exists_smul_boundary_of_local_pair {R K I J : Type} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ : R →+* K) (A : Matrix I I R) (B : Matrix J J R) (H : Matrix I J R)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hc : ∀ c : R, c ∣ A.det → c ∣ B.det → φ c ≠ 0)
    (hp : ∀ q : R, φ q = 0 ↔ ∃ r : R, φ r ≠ 0 ∧ r * q ∈ Ideal.span {A.det, B.det})
    (hz : (φ.mapMatrix A).adjugate * H.map φ * (φ.mapMatrix B).adjugate = 0) :
    ∃ r : R, φ r ≠ 0 ∧ ∃ S T : Matrix I J R, r • H = A * S + T * B := by
  let N := A.adjugate * H * B.adjugate
  have hN : N.map φ = 0 := by
    change (A.adjugate * H * B.adjugate).map φ = 0
    rw [map_adjugate_extension_residue]
    exact hz
  have he (ij : I × J) : φ (N ij.1 ij.2) = 0 :=
    congrFun (congrFun hN ij.1) ij.2
  choose r hr hm using fun ij : I × J ↦ (hp (N ij.1 ij.2)).mp (he ij)
  let d := ∏ ij, r ij
  have hd : φ d ≠ 0 := by
    unfold d
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun ij _ ↦ hr ij
  have hpair (i : I) (j : J) :
      (A.adjugate * (d • H) * B.adjugate) i j ∈ Ideal.span {A.det, B.det} := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mem_of_dvd _
      (mul_dvd_mul_right (Finset.dvd_prod_of_mem r (Finset.mem_univ (i, j))) _) (hm (i, j))
  obtain ⟨S, T, hST⟩ := gcd_smul_boundary_of_mem_pair A B (d • H) ha hb hpair
  refine ⟨GCDMonoid.gcd A.det B.det * d, ?_, S, T, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (hc _ (gcd_dvd_left _ _) (gcd_dvd_right _ _)) hd
  · simpa only [smul_smul] using hST

end Matrix
