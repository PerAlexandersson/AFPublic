/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Derivation.Basic

import AFPublic.Shared.RingTheory.Kaehler.FieldInjection
import AFPublic.Shared.LinearAlgebra.FactorThrough
import Mathlib.Algebra.CharP.Algebra

/-! # Extending derivations to larger fields -/

public section

namespace Derivation

open scoped TensorProduct

/-- A derivation with values in an extension field extends to that field.
We extend a linear functional along the injective pullback of differentials. -/
theorem exists_field_extension {k K E : Type*} [Field k] [Field K] [Field E] [CharZero K]
    [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E] (X : Derivation k K E) :
    ∃ Y : Derivation k E E, ∀ z, Y (algebraMap K E z) = X z := by
  let f := KaehlerDifferential.mapBaseChange k K E
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (KaehlerDifferential.mapBaseChange_injective_of_charZero_field k K E)
  obtain ⟨q, hq⟩ := LinearMap.exists_comp_of_ker_le f (X.liftKaehlerDifferential.liftBaseChange E)
    (hf.trans_le bot_le)
  refine ⟨q.compDer (KaehlerDifferential.D k E), fun z ↦ ?_⟩
  change q (KaehlerDifferential.D k E (algebraMap K E z)) = X z
  have h := LinearMap.congr_fun hq (1 ⊗ₜ[K] KaehlerDifferential.D k K z)
  simpa only [f, LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul,
    KaehlerDifferential.map_D, LinearMap.liftBaseChange_tmul, one_smul,
    liftKaehlerDifferential_comp_D] using h

/-- A derivation on a field of characteristic zero extends along a field embedding. -/
theorem field_lift {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]
    [Algebra k K] [Algebra K E] (X : Derivation k K K) :
    ∃ Y : Derivation ℤ E E, ∀ z, Y (algebraMap K E z) = algebraMap K E (X z) := by
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨Y, hY⟩ := exists_field_extension ((Algebra.linearMap K E).compDer X)
  exact ⟨Y.restrictScalars ℤ, hY⟩

end Derivation
