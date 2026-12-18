/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.PointEvaluation
public import AFPublic.Shared.RingTheory.Kaehler.GenericInjection
import AFPublic.Shared.RingTheory.Kaehler.FiniteConstants

/-! # Specializing generic relations between differentials -/

public section

namespace KaehlerDifferential

variable {K A : Type} [Field K] [CommRing A] [IsDomain A]
  [Algebra K A] [Algebra.FormallySmooth K A]

/-- A generic relation among the relative images of absolute differentials
can be evaluated at any point, after fixing finitely many constants. -/
theorem point_relation (F : Type) [Field F] [Algebra K F] [Algebra A F]
    [IsScalarTower K A F] [IsFractionRing A F] {d : ℕ}
    (ω : KaehlerDifferential ℤ A) (η : Fin d → KaehlerDifferential ℤ A) (c : Fin d → K)
    (h : map K K A F (map ℤ K A A ω) =
      ∑ i, c i • map K K A F (map ℤ K A A (η i))) :
    ∃ s : Set K, s.Finite ∧ ∀ (k : Type) [Field k] [Algebra k K] (y : A →ₐ[K] K)
      (X : Derivation k K K), (∀ z ∈ s, X z = 0) →
      pointEvaluation k y ω X = ∑ i, c i * pointEvaluation k y (η i) X := by
  have he : map ℤ K A A (ω - ∑ i, c i • η i) = 0 := by
    apply generic_injective K A F
    simp only [map_sub, map_sum, LinearMap.map_smul_of_tower, h, sub_self, map_zero]
  obtain ⟨s, hs, hω⟩ := finite_constants _ he
  refine ⟨s, hs, fun k _ _ y X hx ↦ ?_⟩
  have hz := pointEvaluation_zero k y X hx hω
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply] at hz
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hz

end KaehlerDifferential
