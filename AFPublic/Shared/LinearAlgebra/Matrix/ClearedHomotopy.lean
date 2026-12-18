/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.RawExtensionHomotopy
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Polynomial numerators for the obstruction to gluing splittings -/

public section

namespace Matrix

variable {R I J ι : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The cocycle law with all three denominators cleared. -/
theorem exists_cleared_homotopy (A : Matrix I I R) (B : Matrix J J R)
    (hA : A.det ≠ 0) (hc : IsRelPrime A.det B.det) (H : Matrix I J R)
    (d : ι → R) (P : ι → Matrix I J R × Matrix I J R)
    (hP : ∀ i, rawMatrixBoundary A B (P i) = d i • H) :
    ∃ L : ι → ι → Matrix I J R,
      (∀ i j, rawMatrixHomotopy A B (L i j) = d i • P j - d j • P i) ∧
      ∀ i j k, d i • L j k + d k • L i j = d j • L i k := by
  have he (i j) : ∃ L, rawMatrixHomotopy A B L = d i • P j - d j • P i := by
    apply ((rawMatrixHomotopy_exact A B hA hc) _).mp
    rw [map_sub, map_smul, map_smul, hP, hP, smul_comm, sub_self]
  choose L hL using he
  refine ⟨L, hL, fun i j k => ?_⟩
  apply rawMatrixHomotopy_injective A B hA
  simp only [map_add, map_smul, hL, smul_sub, smul_smul]
  rw [mul_comm (d k) (d i), mul_comm (d j) (d i), mul_comm (d k) (d j)]
  abel

omit [IsDomain R] [DecompositionMonoid R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] in
/-- Each chart may require its own extra denominator power. -/
@[expose] def HasClearedPrimitive (d : ι → R) (L : ι → ι → Matrix I J R) : Prop :=
  ∃ (n : ι → ℕ) (M : ι → Matrix I J R), ∀ i j,
    (d i ^ n i * d j ^ n j) • L i j =
      d i ^ (n i + 1) • M j - d j ^ (n j + 1) • M i

omit [IsDomain R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem clear_pair {x y : R} (hc : IsRelPrime x y)
    (P Q : Matrix I J R) (he : x • Q = y • P) :
    ∃ Z : Matrix I J R, P = x • Z := by
  have hd (i : I) (j : J) : x ∣ P i j := by
    apply hc.dvd_of_dvd_mul_left
    exact ⟨Q i j, (congrFun (congrFun he i) j).symm⟩
  choose Z hZ using hd
  exact ⟨Matrix.of Z, Matrix.ext fun i j => hZ i j⟩

omit [DecidableEq I] [DecidableEq J] in
/-- Two relatively prime charts suffice for polynomial descent once the
specific homotopy cocycle has a regular primitive. -/
theorem boundary_of_cleared_primitive (A : Matrix I I R) (B : Matrix J J R)
    (H : Matrix I J R) (d : ι → R) (P : ι → Matrix I J R × Matrix I J R)
    (hP : ∀ i, rawMatrixBoundary A B (P i) = d i • H)
    (L : ι → ι → Matrix I J R)
    (hL : ∀ i j, rawMatrixHomotopy A B (L i j) = d i • P j - d j • P i)
    (i j : ι) (hi : d i ≠ 0) (hc : IsRelPrime (d i) (d j))
    (h : HasClearedPrimitive d L) :
    H ∈ LinearMap.range (rawMatrixBoundary A B) := by
  obtain ⟨n, M, hM⟩ := h
  let Q := fun u => d u ^ n u • P u - rawMatrixHomotopy A B (M u)
  have he : d i ^ (n i + 1) • Q j = d j ^ (n j + 1) • Q i := by
    have hh := congrArg (rawMatrixHomotopy A B) (hM i j)
    rw [map_smul, hL, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul,
      mul_right_comm, ← pow_succ, mul_assoc, ← pow_succ, mul_comm (d i ^ n i)] at hh
    simp only [Q, smul_sub, smul_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp hh
  have hc' : IsRelPrime (d i ^ (n i + 1)) (d j ^ (n j + 1)) := hc.pow
  obtain ⟨S, hS⟩ := clear_pair hc' (Q i).1 (Q j).1 (congrArg Prod.fst he)
  obtain ⟨T, hT⟩ := clear_pair hc' (Q i).2 (Q j).2 (congrArg Prod.snd he)
  have hQ : Q i = d i ^ (n i + 1) • (S, T) := Prod.ext hS hT
  have hz : rawMatrixBoundary A B (Q i) = d i ^ (n i + 1) • H := by
    simp only [Q, map_sub, map_smul, hP, rawMatrixBoundary_homotopy, sub_zero, smul_smul,
      pow_succ]
  rw [hQ, map_smul] at hz
  exact ⟨(S, T), Matrix.ext fun u v => mul_left_cancel₀ (pow_ne_zero _ hi)
    (congrFun (congrFun hz u) v)⟩

/-- Adjoin the two determinant charts to any collection of principal opens.
The original chart equations may be raised to arbitrary positive powers. -/
@[expose] def splittingDenominators (A : Matrix I I R) (B : Matrix J J R)
    (c : ι → R) (n : ι → ℕ) : Bool ⊕ ι → R
  | .inl false => A.det
  | .inl true => B.det
  | .inr i => c i ^ (n i + 1)

/-- Vanishing is required only for the cocycles of the specified block,
not for every matrix-valued cocycle on the chart collection. -/
@[expose] def SplittingCocycleVanishing (A : Matrix I I R) (B : Matrix J J R)
    (H : Matrix I J R) (c : ι → R) : Prop :=
  ∀ (n : ι → ℕ) (P : Bool ⊕ ι → Matrix I J R × Matrix I J R)
    (L : Bool ⊕ ι → Bool ⊕ ι → Matrix I J R),
    let d := splittingDenominators A B c n
    (∀ i, rawMatrixBoundary A B (P i) = d i • H) →
    (∀ i j, rawMatrixHomotopy A B (L i j) = d i • P j - d j • P i) →
    (∀ i j k, d i • L j k + d k • L i j = d j • L i k) →
    HasClearedPrimitive d L

/-- Descent from arbitrary local boundary expressions with the one
geometric vanishing input explicit. The two extra local splittings
come from the adjugates and require no geometric hypothesis. -/
theorem boundary_of_splittingCocycleVanishing (A : Matrix I I R) (B : Matrix J J R)
    (hA : A.det ≠ 0) (hc : IsRelPrime A.det B.det) (H : Matrix I J R) (c : ι → R)
    (hv : SplittingCocycleVanishing A B H c)
    (hl : ∀ i, ∃ (n : ℕ) (S T : Matrix I J R), (c i ^ n) • H = A * S + T * B) :
    H ∈ LinearMap.range (rawMatrixBoundary A B) := by
  choose n S T h using hl
  let d := splittingDenominators A B c n
  let P : Bool ⊕ ι → Matrix I J R × Matrix I J R
    | .inl false => (A.adjugate * H, 0)
    | .inl true => (0, H * B.adjugate)
    | .inr i => c i • (S i, T i)
  have hP (i) : rawMatrixBoundary A B (P i) = d i • H := by
    rcases i with (_ | _) | i
    · change A * (A.adjugate * H) + (0 : Matrix I J R) * B = A.det • H
      rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
        Matrix.zero_mul, add_zero]
    · change A * (0 : Matrix I J R) + H * B.adjugate * B = B.det • H
      rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_zero, zero_add]
    · change rawMatrixBoundary A B (c i • (S i, T i)) = c i ^ (n i + 1) • H
      rw [map_smul, pow_succ', mul_smul, h]
      rfl
  obtain ⟨L, hL, hz⟩ := exists_cleared_homotopy A B hA hc H d P hP
  exact boundary_of_cleared_primitive A B H d P hP L hL (.inl false) (.inl true) hA hc
    (hv n P L hP hL hz)

end Matrix
