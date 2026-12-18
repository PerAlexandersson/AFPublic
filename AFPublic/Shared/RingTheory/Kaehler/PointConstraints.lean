/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.PointRelations
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SimpRw

/-! # Controlling every product specialization by a fixed number of constraints -/

public section

namespace KaehlerDifferential

/-- On each affine chart assume that the given absolute forms satisfy the same
linear relations in the relative differentials of the function field. One finite
set of constants then suffices for every product and every tuple of points. -/
theorem point_constraints {K F I J : Type} [Field K] [Field F] [Algebra K F]
    [Finite I] [Finite J] {d : ℕ} (A : I → Type) [∀ i, CommRing (A i)]
    [∀ i, IsDomain (A i)] [∀ i, Algebra K (A i)] [∀ i, Algebra (A i) F]
    [∀ i, IsScalarTower K (A i) F] [∀ i, IsFractionRing (A i) F]
    [∀ i, Algebra.FormallySmooth K (A i)]
    (ω : ∀ i, J → KaehlerDifferential ℤ (A i))
    (η : ∀ i, Fin d → KaehlerDifferential ℤ (A i)) (c : J → Fin d → K)
    (h : ∀ i j, map K K (A i) F (map ℤ K (A i) (A i) (ω i j)) =
      ∑ l, c j l • map K K (A i) F (map ℤ K (A i) (A i) (η i l))) :
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [Algebra k K],
      s ⊆ Set.range (algebraMap k K) →
      ∀ (n : ℕ) (u : Fin n → I) (y : ∀ r, A (u r) →ₐ[K] K),
        ∃ β : Derivation k K K →ₗ[K] (Fin d → K),
          ∀ X : Derivation k K K, β X = 0 →
            ∀ j, (∑ r, pointEvaluation k (y r) (ω (u r) j) X) = 0 := by
  choose t ht he using fun i j ↦ point_relation F (ω i j) (η i) (c j) (h i j)
  refine ⟨⋃ i, ⋃ j, t i j, Set.finite_iUnion (fun i ↦ Set.finite_iUnion (ht i)), ?_⟩
  intro k _ _ hs n u y
  let β : Derivation k K K →ₗ[K] (Fin d → K) :=
    LinearMap.pi fun l ↦ ∑ r, pointEvaluation k (y r) (η (u r) l)
  refine ⟨β, fun X hx j ↦ ?_⟩
  have hz (i : I) (z : K) (h : z ∈ t i j) : X z = 0 := by
    obtain ⟨a, rfl⟩ := hs (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩)
    exact X.map_algebraMap a
  have he' (r : Fin n) := he (u r) j k (y r) X (hz (u r))
  have hβ (l : Fin d) : (∑ r, pointEvaluation k (y r) (η (u r) l) X) = 0 := by
    rw [← LinearMap.sum_apply]
    exact congrFun hx l
  simp_rw [he']
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.mul_sum, hβ, mul_zero]

end KaehlerDifferential
