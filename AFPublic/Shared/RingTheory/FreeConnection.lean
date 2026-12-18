/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.DifferentialSolutionEvaluation

/-! # Evaluation in modules with commuting connections -/

public section

namespace DifferentialModule

/-- Prescribed values on the original generators extend to a linear map from the
free differential module which intertwines the connections. -/
theorem exists_connection_map {K ι J E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (δ : ι → Derivation ℤ K K) (D : ι → E →+ E)
    (hd : ∀ i j x, D i (D j x) = D j (D i x))
    (hs : ∀ i (a : K) (x : E), D i (a • x) = δ i a • x + a • D i x) (v : J → E) :
    ∃ f : Free K ι J →ₗ[K] E, (∀ j, f (Finsupp.single (j, 0) 1) = v j) ∧
      ∀ i x, f (connection δ i x) = D i (f x) := by
  let f : Free K ι J →ₗ[K] E :=
    Finsupp.linearCombination K fun a ↦ multiDerivative D a.2 (v a.1)
  have hf (a : J × (ι →₀ ℕ)) (c : K) :
      f (Finsupp.single a c) = c • multiDerivative D a.2 (v a.1) := by
    simp only [f, Finsupp.linearCombination_single]
  refine ⟨f, ?_, ?_⟩
  · intro j
    rw [hf, multiDerivative_zero D hd, AddMonoidHom.id_apply, one_smul]
  · intro i x
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single a c =>
      simp only [connection_single, map_add, hf, multiDerivative_step D hd,
        AddMonoidHom.comp_apply, hs]

end DifferentialModule
