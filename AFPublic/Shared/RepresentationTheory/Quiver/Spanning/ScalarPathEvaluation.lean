/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathCoefficients
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathRelationRecovery
import Mathlib.Tactic

/-! # Linear path-coefficient evaluation and its endpoint identities -/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q : Type*} [Field k] [Quiver Q]

/-- Coefficients of an arbitrary formal family, indexed by arrow monomials. -/
abbrev ArrowCoefficients (Q M : Type*) [Quiver Q] := (ScalarArrow Q →₀ ℕ) → M

open scoped Classical in
/-- Multiplication by one scalar variable, at the level of coefficients. -/
@[expose]
def coefficientShift {M : Type*} [AddCommGroup M] [Module k M] (a : ScalarArrow Q) :
    ArrowCoefficients Q M →ₗ[k] ArrowCoefficients Q M where
  toFun C n := if n a = 0 then 0 else C (n - Finsupp.single a 1)
  map_add' C E := by funext n; split <;> simp_all
  map_smul' c C := by funext n; split <;> simp_all

/-- This formal coefficient operator agrees with actual scalar polynomial multiplication. -/
theorem coefficientShift_polynomial (a : ScalarArrow Q)
    (P : MvPolynomial (ScalarArrow Q) k) :
    coefficientShift (k := k) a (fun n ↦ P.coeff n) =
      fun n ↦ (MvPolynomial.X a * P).coeff n := by
  classical
  funext n
  simp only [coefficientShift, LinearMap.coe_mk, AddHom.coe_mk,
    MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff]
  split <;> simp_all

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- An appended occurrence removes exactly one multiplier exponent. -/
theorem coefficientShift_append (C : ArrowCoefficients Q M)
    {i j t : Q} (p : Path i j) (a : j ⟶ t) :
    coefficientShift (k := k) ⟨j, t, a⟩ C (scalarArrowCounts (p.cons a)) =
      C (scalarArrowCounts p) := by
  classical
  simp [coefficientShift]

/-- A prepended occurrence removes exactly one multiplier exponent. -/
theorem coefficientShift_prepend (C : ArrowCoefficients Q M)
    {i j t : Q} (a : i ⟶ j) (p : Path j t) :
    coefficientShift (k := k) ⟨i, j, a⟩ C (scalarArrowCounts (a.toPath.comp p)) =
      C (scalarArrowCounts p) := by
  classical
  simp [coefficientShift, scalarArrowCounts_comp, Hom.toPath, add_comm]

variable {height : Q → ℕ} (hQ : ∀ i j : Q, (i ⟶ j) → height i < height j)

include hQ in
/-- All other terminal-arrow contributions vanish, even for an arbitrary coefficient family. -/
theorem coefficientShift_zero_not_append (C : ArrowCoefficients Q M)
    {i s t : Q} (a : s ⟶ t) (p : Path i t)
    (hp : ∀ q : Path i s, p ≠ q.cons a) :
    coefficientShift (k := k) ⟨s, t, a⟩ C (scalarArrowCounts p) = 0 := by
  simp [coefficientShift, scalarArrowCounts_eq_zero_of_not_append hQ a p hp]

include hQ in
/-- All other initial-arrow contributions vanish. -/
theorem coefficientShift_zero_not_prepend (C : ArrowCoefficients Q M)
    {i s t : Q} (a : i ⟶ s) (p : Path i t)
    (hp : ∀ q : Path s t, p ≠ a.toPath.comp q) :
    coefficientShift (k := k) ⟨i, s, a⟩ C (scalarArrowCounts p) = 0 := by
  simp [coefficientShift, scalarArrowCounts_eq_zero_of_not_prepend hQ a p hp]

variable {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {Z Z' : Type*} [AddCommGroup Z] [Module k Z]
  [AddCommGroup Z'] [Module k Z']
variable [∀ i j : Q, Fintype (Path i j)]

/-- Replace path coefficients by actual path transport in `B`. -/
@[expose]
def coefficientPathEvaluation (B : RepSpace k Q V) (i t : Q) :
    ArrowCoefficients Q (Z →ₗ[k] V i) →ₗ[k] (Z →ₗ[k] V t) where
  toFun C := ∑ p : Path i t, (pathAction B p).comp (C (scalarArrowCounts p))
  map_add' C E := by simp [LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' c C := by simp [LinearMap.comp_smul, Finset.smul_sum]

include hQ in
/-- The terminal multiplier is actual postcomposition by its source arrow map. -/
theorem coefficientPathEvaluation_append (B : RepSpace k Q V) {i s t : Q}
    (a : s ⟶ t) (C : ArrowCoefficients Q (Z →ₗ[k] V i)) :
    coefficientPathEvaluation B i t (coefficientShift (k := k) ⟨s, t, a⟩ C) =
      (B s t a).comp (coefficientPathEvaluation B i s C) := by
  classical
  have hsum := Fintype.sum_of_injective (fun p : Path i s ↦ p.cons a)
    (fun p q h ↦ eq_of_heq (Path.cons.inj h).2.1)
    (fun p ↦ (pathAction B (p.cons a)).comp (C (scalarArrowCounts p)))
    (fun p ↦ (pathAction B p).comp
      (coefficientShift (k := k) ⟨s, t, a⟩ C (scalarArrowCounts p))) ?_ ?_
  · change (∑ p : Path i t, _) = _
    rw [← hsum]
    ext z
    simp [pathAction, coefficientPathEvaluation, LinearMap.sum_apply]
  · intro p hp
    rw [coefficientShift_zero_not_append (k := k) hQ C a p (fun q h ↦ hp ⟨q, h.symm⟩),
      LinearMap.comp_zero]
  · intro p
    rw [coefficientShift_append]

include hQ in
/-- Initial multipliers give the identical postcomposition terms on the two adjacent vertices. -/
theorem coefficientPathEvaluation_prepend (B : RepSpace k Q V) {i j t : Q}
    (a : i ⟶ j) (C : ArrowCoefficients Q (Z →ₗ[k] V i)) :
    coefficientPathEvaluation B i t (coefficientShift (k := k) ⟨i, j, a⟩ C) =
      coefficientPathEvaluation B j t (fun n ↦ (B i j a).comp (C n)) := by
  classical
  have hsum := Fintype.sum_of_injective (fun p : Path j t ↦ a.toPath.comp p)
    a.toPath.comp_injective_right
    (fun p ↦ (pathAction B p).comp ((B i j a).comp (C (scalarArrowCounts p))))
    (fun p ↦ (pathAction B p).comp
      (coefficientShift (k := k) ⟨i, j, a⟩ C (scalarArrowCounts p))) ?_ ?_
  · exact hsum.symm
  · intro p hp
    rw [coefficientShift_zero_not_prepend (k := k) hQ C a p (fun q h ↦ hp ⟨q, h.symm⟩),
      LinearMap.comp_zero]
  · intro p
    rw [coefficientShift_prepend, pathTransport_comp]
    rfl

/-- Right composition by a source map commutes with the linear coefficient extraction. -/
theorem coefficientPathEvaluation_comp (B : RepSpace k Q V) (i t : Q)
    (C : ArrowCoefficients Q (Z →ₗ[k] V i)) (f : Z' →ₗ[k] Z) :
    coefficientPathEvaluation B i t (fun n ↦ (C n).comp f) =
      (coefficientPathEvaluation B i t C).comp f := by
  ext z
  simp [coefficientPathEvaluation, LinearMap.sum_apply]

end Quiver.RepSpace.Spanning
