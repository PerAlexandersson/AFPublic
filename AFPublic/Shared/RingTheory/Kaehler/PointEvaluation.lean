/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic

/-! # Evaluating an absolute differential along a point -/

public section

namespace KaehlerDifferential

variable (k : Type) {K A : Type} [Field k] [Field K] [CommRing A] [Algebra K A] [Algebra k K]

/-- Pull an absolute differential back to the residue field and contract with derivations
of that field over the small constants. -/
noncomputable def pointEvaluation (y : A →ₐ[K] K) :
    KaehlerDifferential ℤ A →ₗ[K] (Derivation k K K →ₗ[K] K) :=
  letI : Algebra A K := y.toRingHom.toAlgebra
  letI : IsScalarTower K A K := IsScalarTower.of_algHom y
  let f := (map ℤ k A K).restrictScalars K
  (linearMapEquivDerivation (M := K) k K).symm.toLinearMap.flip.comp f

theorem pointEvaluation_D (y : A →ₐ[K] K) (z : A) (X : Derivation k K K) :
    pointEvaluation k y (D ℤ A z) X = X (y z) := by
  let : Algebra A K := y.toRingHom.toAlgebra
  change X.liftKaehlerDifferential (map ℤ k A K (D ℤ A z)) = _
  rw [map_D, Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem pointEvaluation_smul (y : A →ₐ[K] K) (z : A) (ω : KaehlerDifferential ℤ A)
    (X : Derivation k K K) :
    pointEvaluation k y (z • ω) X = y z * pointEvaluation k y ω X := by
  let : Algebra A K := y.toRingHom.toAlgebra
  change X.liftKaehlerDifferential (map ℤ k A K (z • ω)) =
    y z * X.liftKaehlerDifferential (map ℤ k A K ω)
  rw [map_smul, ← IsScalarTower.algebraMap_smul K z, map_smul, smul_eq_mul]
  rfl

/-- Only the specified constant derivatives can contribute on their span. -/
theorem pointEvaluation_zero (y : A →ₐ[K] K) (X : Derivation k K K)
    {s : Set K} (hs : ∀ c ∈ s, X c = 0) {ω : KaehlerDifferential ℤ A}
    (hω : ω ∈ Submodule.span A ((fun c : K ↦ D ℤ A (algebraMap K A c)) '' s)) :
    pointEvaluation k y ω X = 0 := by
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    rw [pointEvaluation_D, y.commutes]
    exact hs c hc
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, zero_add]
  | smul a b _ hb => rw [pointEvaluation_smul, hb, mul_zero]

end KaehlerDifferential
