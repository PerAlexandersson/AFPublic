/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod

/-! # Lifting matrices through a fraction map -/

public section

namespace Matrix

/-- Every finite matrix over the fraction values lifts after a common denominator. -/
theorem exists_fraction_lift {R F I : Type*} [CommRing R] [Field F] [Finite I]
    (φ : R →+* F) (hφ : ∀ x : F, ∃ a b : R, φ b ≠ 0 ∧ φ b * x = φ a)
    (M : Matrix I I F) :
    ∃ (s : R) (K : Matrix I I R), φ s ≠ 0 ∧ K.map φ = φ s • M := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hentry (p : I × I) := hφ (M p.1 p.2)
  choose a b hb he using hentry
  let s : R := ∏ p, b p
  let c (p : I × I) : R := ∏ q ∈ Finset.univ.erase p, b q
  refine ⟨s, Matrix.of (fun i j ↦ c (i, j) * a (i, j)), ?_, ?_⟩
  · unfold s
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ hb p
  · apply Matrix.ext
    intro i j
    let p : I × I := (i, j)
    have hs : c p * b p = s := Finset.prod_erase_mul _ _ (Finset.mem_univ _)
    change φ (c p * a p) = φ s * M p.1 p.2
    rw [map_mul, ← he p, ← mul_assoc, ← map_mul, hs]

/-- A principal scalar kernel gives an entrywise scalar factorization of a matrix. -/
theorem exists_smul_of_map_zero {R F I J : Type*} [CommRing R] [CommRing F]
    (φ : R →+* F) (f : R) (hker : ∀ r, φ r = 0 ↔ f ∣ r)
    (M : Matrix I J R) (h : M.map φ = 0) : ∃ N : Matrix I J R, M = f • N := by
  have he (i : I) (j : J) : f ∣ M i j :=
    (hker _).mp (congrFun (congrFun h i) j)
  choose N hN using he
  exact ⟨Matrix.of N, Matrix.ext fun i j ↦ hN i j⟩

end Matrix
