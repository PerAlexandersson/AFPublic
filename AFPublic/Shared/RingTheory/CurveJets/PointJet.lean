/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.DualNumber
public import AFPublic.Shared.RingTheory.Branch.MovingFrames
import Mathlib.Tactic.Choose

/-! # The value and first derivative at a marked parameter point -/

public section

namespace ParameterCurve

/-- The marked value and parameter derivative on the first curve chart both lie
in the constant field and together define a dual-number evaluation. -/
theorem MarkedFrames.point_jet {K F E I : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    {w : I → F} {Z : Derivation ℤ F F} (M : MarkedFrames K w Z E) :
    ∃ J : M.U →ₐ[K] DualNumber K, ∀ a : M.U,
      algebraMap K F (J a).fst = M.ρ ⟨_, M.mark a.property⟩ ∧
      algebraMap K F (J a).snd = M.ρ ⟨_, M.stable _ (M.mark a.property)⟩ := by
  let e : M.U →+* M.P := Subring.inclusion M.mark
  let v (a : M.U) : M.P := ⟨M.δ (a : E), M.stable _ (M.mark a.property)⟩
  have hT (a : M.U) : (a : E) ∈ M.T := M.overlap (M.bounds.first a.property)
  choose p hp using fun a : M.U ↦ M.residue (e a) (hT a)
  choose q hq using fun a : M.U ↦ M.residue (v a) (M.constant _ (hT a))
  have hvzero : v 0 = 0 := Subtype.ext (map_zero M.δ)
  have hvone : v 1 = 0 := Subtype.ext M.δ.map_one_eq_zero
  have hvadd (a b : M.U) : v (a + b) = v a + v b := Subtype.ext (map_add M.δ _ _)
  have hvmul (a b : M.U) : v (a * b) = e a * v b + v a * e b := by
    apply Subtype.ext
    change M.δ ((a : E) * (b : E)) = (a : E) * M.δ (b : E) + M.δ (a : E) * (b : E)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (b : E)]
  have he (b : K) : M.ρ (e (algebraMap K M.U b)) = algebraMap K F b := by
    obtain ⟨a, ha, hr⟩ := M.scalars (algebraMap K F b)
    have heq : e (algebraMap K M.U b) = a := Subtype.ext
      ((IsScalarTower.algebraMap_apply K F E b).trans ha.symm)
    exact (congrArg M.ρ heq).trans hr
  have hv (b : K) : v (algebraMap K M.U b) = 0 := by
    apply Subtype.ext
    change M.δ (algebraMap K E b) = 0
    rw [IsScalarTower.algebraMap_apply K F E, Derivation.map_algebraMap]
  let J : M.U →ₐ[K] DualNumber K :=
    { toFun := fun a ↦ ⟨p a, q a⟩
      map_zero' := by
        apply TrivSqZeroExt.ext <;> apply (algebraMap K F).injective
        · change algebraMap K F (p 0) = algebraMap K F 0
          simp only [← hp, map_zero]
        · change algebraMap K F (q 0) = algebraMap K F 0
          simp only [← hq, hvzero, map_zero]
      map_one' := by
        apply TrivSqZeroExt.ext <;> apply (algebraMap K F).injective
        · change algebraMap K F (p 1) = algebraMap K F 1
          simp only [← hp, map_one]
        · change algebraMap K F (q 1) = algebraMap K F 0
          simp only [← hq, hvone, map_zero]
      map_add' := fun a b ↦ by
        apply TrivSqZeroExt.ext <;> apply (algebraMap K F).injective
        · change algebraMap K F (p (a + b)) = algebraMap K F (p a + p b)
          simp only [map_add, ← hp]
        · change algebraMap K F (q (a + b)) = algebraMap K F (q a + q b)
          simp only [map_add, ← hq, hvadd]
      map_mul' := fun a b ↦ by
        apply TrivSqZeroExt.ext <;> apply (algebraMap K F).injective
        · change algebraMap K F (p (a * b)) = algebraMap K F (p a * p b)
          simp only [map_mul, ← hp]
        · change algebraMap K F (q (a * b)) = algebraMap K F (p a * q b + q a * p b)
          simp only [map_add, map_mul, ← hp, ← hq, hvmul]
      commutes' := fun b ↦ by
        apply TrivSqZeroExt.ext <;> apply (algebraMap K F).injective
        · change algebraMap K F (p (algebraMap K M.U b)) = algebraMap K F b
          rw [← hp, he]
        · change algebraMap K F (q (algebraMap K M.U b)) = algebraMap K F 0
          simp only [← hq, hv, map_zero] }
  exact ⟨J, fun a ↦ ⟨(hp a).symm, (hq a).symm⟩⟩

end ParameterCurve

namespace ParameterCurve

theorem MovingFrames.point_jet {K F E I : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    {w : I → F} {Z : Derivation ℤ F F} (M : MovingFrames K w Z E) :
    ∃ J : M.U →ₐ[K] DualNumber K, ∀ a : M.U,
      algebraMap K F (J a).fst = M.ρ ⟨_, M.mark a.property⟩ ∧
      algebraMap K F (J a).snd = M.ρ ⟨_, M.stable _ (M.mark a.property)⟩ :=
  M.marked.point_jet

end ParameterCurve
