/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.PointEvaluation
public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval

/-! # Finite expressions for connection differences -/

public section

namespace Derivation.LineFrame

/-- Each term is an absolute differential `a db` times a function `w` on the overlap. -/
structure ConnectionTerms (A E : Type) where
  idx : Type
  fin : Fintype idx
  a : idx → A
  b : idx → A
  w : idx → E

attribute [instance] ConnectionTerms.fin

namespace ConnectionTerms

open KaehlerDifferential

variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  {A : Subalgebra K F}

/-- The generic connection difference evaluated on a velocity of the base. -/
@[expose] def genericValue (C : ConnectionTerms A E) (X : Derivation ℤ F F) : E :=
  ∑ i, algebraMap F E ((C.a i : F) * X (C.b i : F)) * C.w i

/-- Project to an absolute form before evaluating at a point. -/
@[expose] noncomputable def form [Algebra K E] (C : ConnectionTerms A E) (q : E →ₗ[K] K) :
    KaehlerDifferential ℤ A :=
  ∑ i, q (C.w i) • (C.a i • D ℤ A (C.b i))

/-- The same finite expression after evaluating the base variables. -/
@[expose] def pointValue [Algebra K E] {k : Type} [Field k] [Algebra k K]
    (C : ConnectionTerms A E) (y : A →ₐ[K] K) (X : Derivation k K K) : E :=
  ∑ i, (y (C.a i) * X (y (C.b i))) • C.w i

variable [Algebra K E]

omit [Algebra F E] in
theorem point_form {k : Type} [Field k] [Algebra k K] (C : ConnectionTerms A E)
    (q : E →ₗ[K] K) (y : A →ₐ[K] K) (X : Derivation k K K) :
    pointEvaluation k y (C.form q) X = q (C.pointValue y X) := by
  simp only [form, pointValue, map_sum, LinearMap.sum_apply, LinearMap.map_smul,
    LinearMap.smul_apply, smul_eq_mul, pointEvaluation_smul, pointEvaluation_D]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- A projection extending the scalar functional on the finitely many overlap
functions recovers the generic relative image of the absolute form. -/
theorem generic_form (C : ConnectionTerms A E) (q : E →ₗ[K] K)
    (p : E →ₗ[F] F) (hp : ∀ i, p (C.w i) = algebraMap K F (q (C.w i)))
    (X : Derivation ℤ F F) (hX : X ∈ relative K F) :
    kaehlerEval K F (KaehlerDifferential.map K K A F
      (KaehlerDifferential.map ℤ K A A (C.form q))) X = p (C.genericValue X) := by
  simp only [form, genericValue, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Algebra.smul_def, p.map_smul, hp, smul_eq_mul,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply, Algebra.smul_def,
    LinearMap.map_smul, LinearMap.map_smul, ← IsScalarTower.algebraMap_smul F (C.a i),
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, map_D, map_D, kaehlerEval_D hX]
  exact mul_comm _ _

end ConnectionTerms

end Derivation.LineFrame
