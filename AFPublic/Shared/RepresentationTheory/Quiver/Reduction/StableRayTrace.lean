/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic

/-! # Finite trace detection for stable-ray coordinates -/

@[expose] public section

noncomputable section

namespace Matrix

open Module

variable {k n I : Type*} [Field k] [Fintype n]

/-- Trace nondegeneracy can be tested on any basis of the full matrix algebra. -/
theorem eq_zero_of_trace_mul_basis (W : Basis I k (Matrix n n k))
    {M : Matrix n n k} (h : ∀ i, trace (M * W i) = 0) : M = 0 := by
  classical
  let t : Matrix n n k →ₗ[k] k :=
    (traceLinearMap n k k).comp (LinearMap.mulLeft k M)
  have ht : t = 0 := W.ext h
  refine ext_iff_trace_mul_right.mpr fun X ↦ ?_
  have hx := LinearMap.congr_fun ht X
  simpa [t] using hx

/-- Every linear derivation of a full matrix algebra is inner. For a chosen coordinate
`o`, the implementing matrix has entries `H i j = D(E_{j,o}) i o`. -/
theorem exists_inner_of_leibniz (o : n) (D : Matrix n n k →ₗ[k] Matrix n n k)
    (hD : ∀ X Y, D (X * Y) = D X * Y + X * D Y) :
    ∃ H : Matrix n n k, ∀ X, D X = H * X - X * H := by
  classical
  let H : Matrix n n k := fun i j ↦ D (single j o 1) i o
  have hr (M : Matrix n n k) (a b i j : n) :
      (M * single a b (1 : k) : Matrix n n k) i j = if j = b then M i a else 0 := by
    by_cases hj : j = b
    · subst j
      simp
    · simp [hj]
  have hl (M : Matrix n n k) (a b i j : n) :
      (single a b (1 : k) * M : Matrix n n k) i j = if i = a then M b j else 0 := by
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]
  have hsingle (a b : n) : D (single a b 1) = H * single a b 1 - single a b 1 * H := by
    ext i j
    change D (single a b 1) i j =
      (H * single a b (1 : k) : Matrix n n k) i j -
        (single a b (1 : k) * H : Matrix n n k) i j
    rw [hr, hl]
    rw [show (j = b) ↔ (b = j) from eq_comm]
    have h := congrArg (fun M : Matrix n n k ↦ M i o)
      (hD (single a b 1) (single j o 1))
    by_cases hbj : b = j <;> by_cases hia : i = a
    all_goals
      simp [hbj, hia, H] at h ⊢
      linear_combination -h
  let C : Matrix n n k →ₗ[k] Matrix n n k :=
    LinearMap.mulLeft k H - LinearMap.mulRight k H
  have hDC : D = C := by
    apply (stdBasis k n n).ext
    rintro ⟨a, b⟩
    change D ((stdBasis k n n) (a, b)) = H * _ - _ * H
    rw [stdBasis_eq_single]
    exact hsingle a b
  exact ⟨H, fun X ↦ LinearMap.congr_fun hDC X⟩

private def pairTraceLinear (D : Matrix n n k →ₗ[k] Matrix n n k) :
    Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] k where
  toFun X := {
    toFun := fun Y ↦ trace (D X * Y + X * D Y)
    map_add' := by intro Y Z; simp [map_add, mul_add]; ring
    map_smul' := by intro c Y; simp [← smul_add] }
  map_add' := by
    intro X Y
    ext Z
    simp [map_add, add_mul]
    ring
  map_smul' := by
    intro c X
    ext Y
    simp [smul_mul_assoc, ← smul_add]

private def leibnizDefect (D : Matrix n n k →ₗ[k] Matrix n n k) :
    Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] Matrix n n k where
  toFun X := {
    toFun := fun Y ↦ D X * Y + X * D Y - D (X * Y)
    map_add' := by intro Y Z; simp [map_add, mul_add]; abel
    map_smul' := by intro c Y; simp [← smul_add, ← smul_sub] }
  map_add' := by
    intro X Y
    ext i j
    simp [map_add, add_mul]
    abel
  map_smul' := by
    intro c X
    ext i j
    simp [smul_mul_assoc, ← smul_add, ← smul_sub]

/-- Pair and triple trace derivatives on a matrix basis force the linear map to
satisfy Leibniz. This is the finite trace calculation in the stable-ray blueprint. -/
theorem leibniz_of_pair_triple_traces (W : Basis I k (Matrix n n k))
    (D : Matrix n n k →ₗ[k] Matrix n n k)
    (hpair : ∀ i j, trace (D (W i) * W j + W i * D (W j)) = 0)
    (htriple : ∀ i j l, trace ((D (W i) * W j + W i * D (W j)) * W l +
      (W i * W j) * D (W l)) = 0) :
    ∀ X Y, D (X * Y) = D X * Y + X * D Y := by
  have hp : pairTraceLinear D = 0 := W.ext fun i ↦ W.ext (hpair i)
  have hpall (X Y : Matrix n n k) : trace (D X * Y + X * D Y) = 0 := by
    exact congrArg (fun F : Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] k ↦ F X Y) hp
  have hd : leibnizDefect D = 0 := by
    refine W.ext fun i ↦ W.ext fun j ↦ eq_zero_of_trace_mul_basis W fun l ↦ ?_
    have ht := htriple i j l
    have hp := hpall (W i * W j) (W l)
    change trace ((D (W i) * W j + W i * D (W j) - D (W i * W j)) * W l) = 0
    simp only [sub_mul, trace_sub, trace_add] at ht hp ⊢
    linear_combination ht - hp
  intro X Y
  have h := congrArg
    (fun F : Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] Matrix n n k ↦ F X Y) hd
  exact (sub_eq_zero.mp h).symm

/-- A generator jet whose mixed traces agree with a trace derivation is its image
under that derivation. No spanning condition on the generators is needed here. -/
theorem eq_of_mixed_pair_traces (W : Basis I k (Matrix n n k))
    (D : Matrix n n k →ₗ[k] Matrix n n k)
    (hpair : ∀ X Y, trace (D X * Y + X * D Y) = 0)
    (X dX : Matrix n n k)
    (hmixed : ∀ j, trace (dX * W j + X * D (W j)) = 0) : dX = D X := by
  apply sub_eq_zero.mp
  refine eq_zero_of_trace_mul_basis W fun j ↦ ?_
  have h := hmixed j
  have hp := hpair X (W j)
  simp only [sub_mul, trace_sub, trace_add] at h hp ⊢
  linear_combination h - hp

/-- The finite pair, triple, and generator-word traces detect simultaneous
conjugation of every generator. -/
theorem exists_inner_of_finite_trace_jets (o : n) (W : Basis I k (Matrix n n k))
    (D : Matrix n n k →ₗ[k] Matrix n n k) {J : Type*}
    (X dX : J → Matrix n n k)
    (hpair : ∀ i j, trace (D (W i) * W j + W i * D (W j)) = 0)
    (htriple : ∀ i j l, trace ((D (W i) * W j + W i * D (W j)) * W l +
      (W i * W j) * D (W l)) = 0)
    (hmixed : ∀ l j, trace (dX l * W j + X l * D (W j)) = 0) :
    ∃ H : Matrix n n k, ∀ l, dX l = H * X l - X l * H := by
  have hp : pairTraceLinear D = 0 := W.ext fun i ↦ W.ext (hpair i)
  have hpall (A B : Matrix n n k) : trace (D A * B + A * D B) = 0 := by
    exact congrArg (fun F : Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] k ↦ F A B) hp
  obtain ⟨H, hH⟩ := exists_inner_of_leibniz o D (leibniz_of_pair_triple_traces W D hpair htriple)
  refine ⟨H, fun l ↦ ?_⟩
  rw [eq_of_mixed_pair_traces W D hpall (X l) (dX l) (hmixed l), hH]

end Matrix
