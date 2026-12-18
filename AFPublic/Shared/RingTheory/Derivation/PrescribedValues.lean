/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import AFPublic.Shared.LinearAlgebra.FactorThrough
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Prescribing velocities on algebraically independent coordinates -/

public section

namespace AlgebraicIndependent

variable {k K I : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] {x : I → K}

/-- The differentials of algebraically independent coordinates are linearly independent.
A coordinate derivation recovers each coefficient of a finite relation. -/
theorem linearIndependent_differentials (hx : AlgebraicIndependent k x) :
    LinearIndependent K (fun i ↦ KaehlerDifferential.D k K (x i)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c h j hj
  obtain ⟨D, hD⟩ := exists_derivation_apply_eq_single hx j
  have he := congrArg D.liftKaehlerDifferential h
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at he
  simpa [hD, hj] using he

/-- Assign arbitrary velocities to an independent family, even an infinite one.
We extend a linear functional from the span of the differentials. See `lem:zeros`. -/
theorem exists_derivation (hx : AlgebraicIndependent k x) (u : I → K) :
    ∃ D : Derivation k K K, ∀ i, D (x i) = u i := by
  let f := Finsupp.linearCombination K (fun i ↦ KaehlerDifferential.D k K (x i))
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hx.linearIndependent_differentials
  obtain ⟨q, hq⟩ := LinearMap.exists_comp_of_ker_le f (Finsupp.linearCombination K u)
    (hf.trans_le bot_le)
  refine ⟨q.compDer (KaehlerDifferential.D k K), fun i ↦ ?_⟩
  have hi := LinearMap.congr_fun hq (Finsupp.single i 1)
  simpa [f] using hi

end AlgebraicIndependent
