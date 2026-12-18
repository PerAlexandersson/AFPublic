/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic

/-! # Cramer descent from gcd-one maximal minors -/

public section

namespace IsFractionRing

variable {R K ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- A reduced denominator divides every multiplier; gcd one makes it a unit. -/
theorem isInteger_of_gcdOne_multiples (f : ι → R)
    (hgcd : ∀ a : R, (∀ i, a ∣ f i) → IsUnit a) (z : K)
    (h : ∀ i, IsLocalization.IsInteger R (algebraMap R K (f i) * z)) :
    IsLocalization.IsInteger R z := by
  have hz : z * algebraMap R K (den R z) = algebraMap R K (num R z) :=
    (num_mul_den_eq_num_iff_eq (A := R) (x := z) (y := z)).mpr rfl
  refine isInteger_of_isUnit_den (hgcd _ fun i ↦ ?_)
  refine (num_den_reduced R z).symm.dvd_of_dvd_mul_right ?_
  obtain ⟨r, hr⟩ := h i
  refine ⟨r, IsFractionRing.injective R K ?_⟩
  simp only [map_mul]
  rw [← hz, hr]
  ring

end IsFractionRing

namespace Matrix

variable {R K m n : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Fintype n] [DecidableEq n]

/-- Every square row submatrix clears each denominator, even when its determinant
vanishes. No chosen invertible minor or nonconstant prefactor is hidden. -/
theorem isInteger_of_mulVec_of_gcdOne_minors (M : Matrix m n R) (v : m → R)
    (r : n → K) (hr : M.map (algebraMap R K) *ᵥ r = fun i => algebraMap R K (v i))
    (hgcd : ∀ a : R, (∀ row : n → m, a ∣ (M.submatrix row id).det) → IsUnit a) :
    ∀ j, IsLocalization.IsInteger R (r j) := by
  intro j
  refine IsFractionRing.isInteger_of_gcdOne_multiples
    (fun row : n → m => (M.submatrix row id).det) hgcd (r j) fun row ↦ ?_
  let A := M.submatrix row id
  have hrow : A.map (algebraMap R K) *ᵥ r = fun i => algebraMap R K (v (row i)) :=
    funext fun i => congrFun hr (row i)
  have he := congrArg (fun w => (A.map (algebraMap R K)).adjugate *ᵥ w) hrow
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at he
  have he' := congrFun he j
  have hdet : (A.map (algebraMap R K)).det = algebraMap R K A.det :=
    ((algebraMap R K).map_det A).symm
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hdet] at he'
  refine ⟨(A.adjugate *ᵥ (fun i => v (row i))) j, ?_⟩
  rw [he']
  have hadj : (A.map (algebraMap R K)).adjugate = A.adjugate.map (algebraMap R K) :=
    ((algebraMap R K).map_adjugate A).symm
  simp only [hadj, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

/-- Gcd-one maximal minors make the full column module saturated in its fraction
space. This is stronger than descent for a single chosen constant relation. -/
theorem exists_mulVec_of_fraction_of_gcdOne_minors (M : Matrix m n R) (v : m → R)
    (r : n → K) (hr : M.map (algebraMap R K) *ᵥ r = fun i => algebraMap R K (v i))
    (hgcd : ∀ a : R, (∀ row : n → m, a ∣ (M.submatrix row id).det) → IsUnit a) :
    ∃ c : n → R, M *ᵥ c = v := by
  classical
  choose c hc using isInteger_of_mulVec_of_gcdOne_minors M v r hr hgcd
  refine ⟨c, funext fun i ↦ IsFractionRing.injective R K ?_⟩
  have he := congrFun hr i
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hc] using he

end Matrix
