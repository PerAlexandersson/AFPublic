/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval
public import AFPublic.Shared.RingTheory.Derivation.Conjugate
import AFPublic.Shared.RingTheory.Derivation.ChartBound

/-! # Evaluation of differentials pulled back from a chart field -/

namespace Derivation

variable {k K I : Type} [Field k] [Field K] [Algebra k K] (z : I → K)

local notation "L" => IntermediateField.adjoin k (Set.range z)

/-- A pulled-back differential annihilates a relative derivation that fixes
every chart coordinate. -/
public theorem kaehlerEval_map_eq_zero (ω : KaehlerDifferential k L)
    {X : Derivation ℤ K K} (hX : X ∈ relative k K) (hz : ∀ i, X (z i) = 0) :
    kaehlerEval k K (KaehlerDifferential.map k k L K ω) X = 0 := by
  have hω : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D k L)) := by
    simp only [KaehlerDifferential.span_range_derivation, Submodule.mem_top]
  induction hω using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨a, rfl⟩ := hγ
    rw [KaehlerDifferential.map_D, kaehlerEval_D hX]
    exact apply_eq_zero_of_mem_adjoin hX hz a.property
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add α β _ _ ha hb =>
    simp only [_root_.map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul a α _ ha =>
    rw [LinearMap.map_smul]
    change (kaehlerEval k K
      (algebraMap L K a • KaehlerDifferential.map k k L K α)) X = 0
    simp only [LinearMap.map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- Pullback from a chart field commutes with conjugation by automorphisms
that fix every chart coordinate. -/
public theorem kaehlerEval_map_conjDeriv (ω : KaehlerDifferential k L)
    (g : K ≃ₐ[k] K) (hg : ∀ i, g (z i) = z i)
    {X : Derivation ℤ K K} (hX : X ∈ relative k K) :
    kaehlerEval k K (KaehlerDifferential.map k k L K ω) (conjDeriv g X) =
      g (kaehlerEval k K (KaehlerDifferential.map k k L K ω) X) := by
  have hfix (a : L) : g (algebraMap L K a) = algebraMap L K a := by
    change g a.val = a.val
    refine IntermediateField.adjoin_induction k (motive := fun b _ ↦ g b = b)
      ?_ g.commutes ?_ ?_ ?_ a.property
    · rintro _ ⟨i, rfl⟩
      exact hg i
    · intro a b _ _ ha hb
      rw [map_add, ha, hb]
    · intro a _ ha
      rw [map_inv₀, ha]
    · intro a b _ _ ha hb
      rw [map_mul, ha, hb]
  have hY := (conjDeriv_mem_relative g X).mpr hX
  have hω : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D k L)) := by
    simp only [KaehlerDifferential.span_range_derivation, Submodule.mem_top]
  induction hω using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨a, rfl⟩ := hγ
    rw [KaehlerDifferential.map_D, kaehlerEval_D hY, kaehlerEval_D hX, conjDeriv_apply,
      g.symm_apply_eq.mpr (hfix a).symm]
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add α β _ _ ha hb =>
    simp only [_root_.map_add, LinearMap.add_apply, ha, hb]
  | smul a α _ ha =>
    simp only [LinearMap.map_smul]
    change (kaehlerEval k K
      (algebraMap L K a • KaehlerDifferential.map k k L K α)) (conjDeriv g X) =
      g ((kaehlerEval k K (algebraMap L K a • KaehlerDifferential.map k k L K α)) X)
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, hfix, ha]

end Derivation
