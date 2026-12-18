/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! # Contraction of Kähler differentials with relative derivations -/

public section

namespace Derivation

variable (k K : Type) [Field k] [Field K] [Algebra k K]

private noncomputable def overConstants : relative k K →ₗ[K] Derivation k K K where
  toFun X :=
    { toLinearMap :=
        { toFun := X.val
          map_add' := X.val.map_add
          map_smul' := fun a x ↦ by
            change X.val (a • x) = a • X.val x
            rw [Algebra.smul_def a x, leibniz, (mem_relative _).mp X.property a, smul_zero,
              add_zero, smul_eq_mul, Algebra.smul_def a (X.val x)] }
      map_one_eq_zero' := X.val.map_one_eq_zero
      leibniz' := X.val.leibniz }
  map_add' _ _ := Derivation.ext fun _ ↦ rfl
  map_smul' _ _ := Derivation.ext fun _ ↦ rfl

private noncomputable def pairing : relative k K →ₗ[K] Module.Dual K (KaehlerDifferential k K) :=
  (KaehlerDifferential.linearMapEquivDerivation (M := K) k K).symm.toLinearMap.comp
    (overConstants k K)

/-- We extend the contraction from relative derivations to all derivations.
Its values on relative derivations are independent of this choice. -/
noncomputable def kaehlerEval :
    KaehlerDifferential k K →ₗ[K] Module.Dual K (Derivation ℤ K K) :=
  (pairing k K).exists_extend.choose.flip

variable {k K}

theorem kaehlerEval_D {X : Derivation ℤ K K} (hX : X ∈ relative k K) (a : K) :
    kaehlerEval k K (KaehlerDifferential.D k K a) X = X a := by
  have he := LinearMap.congr_fun (pairing k K).exists_extend.choose_spec ⟨X, hX⟩
  change (pairing k K).exists_extend.choose X = _ at he
  rw [kaehlerEval, LinearMap.flip_apply, he]
  exact liftKaehlerDifferential_comp_D (overConstants k K ⟨X, hX⟩) a

/-- Relative derivations separate the rational differentials. -/
theorem exists_kaehlerEval_ne_zero {ω : KaehlerDifferential k K} (hω : ω ≠ 0) :
    ∃ X ∈ relative k K, kaehlerEval k K ω X ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hω
  let d := f.compDer (KaehlerDifferential.D k K)
  let X := d.restrictScalars ℤ
  have hx : X ∈ relative k K := (mem_relative _).mpr d.map_algebraMap
  have he : (kaehlerEval k K).flip X = f := by
    apply Derivation.liftKaehlerDifferential_unique
    exact Derivation.ext fun a ↦ kaehlerEval_D hx a
  exact ⟨X, hx, fun h ↦ hf ((LinearMap.congr_fun he ω).symm.trans h)⟩

end Derivation
