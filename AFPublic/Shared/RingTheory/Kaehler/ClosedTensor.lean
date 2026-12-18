/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Closedness witnesses in the tensor square of Kähler differentials -/

namespace KaehlerDifferential

open scoped TensorProduct

/-- A tensor closedness witness writes the form as a sum of `u dv` and
requires the sum of the alternating tensors `du ⊗ dv - dv ⊗ du` to vanish. -/
@[expose] public def TensorClosed {k L : Type} [Field k] [Field L] [Algebra k L]
    (ω : KaehlerDifferential k L) : Prop :=
  ∃ (n : ℕ) (u v : Fin n → L), ω = ∑ i, u i • D k L (v i) ∧
    (∑ i, (D k L (u i) ⊗ₜ[L] D k L (v i) - D k L (v i) ⊗ₜ[L] D k L (u i))) = 0

/-- Pullback carries a tensor closedness witness to the extended field. -/
public theorem TensorClosed.map {k L K : Type} [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    {ω : KaehlerDifferential k L} (h : TensorClosed ω) :
    TensorClosed (KaehlerDifferential.map k k L K ω) := by
  obtain ⟨n, u, v, rfl, hs⟩ := h
  let f : KaehlerDifferential k L →ₛₗ[algebraMap L K] KaehlerDifferential k K :=
    { toFun := KaehlerDifferential.map k k L K
      map_add' := _root_.map_add _
      map_smul' := fun a η ↦
        ((KaehlerDifferential.map k k L K).map_smul a η).trans
          (IsScalarTower.algebraMap_smul K a _).symm }
  have hf (a : L) : f (D k L a) = D k K (algebraMap L K a) := map_D k k L K a
  refine ⟨n, algebraMap L K ∘ u, algebraMap L K ∘ v, ?_, ?_⟩
  · simp only [Function.comp_apply, _root_.map_sum, LinearMap.map_smul, map_D,
      IsScalarTower.algebraMap_smul]
  · have he := congrArg (TensorProduct.map f f) hs
    simpa only [Function.comp_apply, _root_.map_sum, _root_.map_sub,
      TensorProduct.map_tmul, _root_.map_zero, hf] using he

end KaehlerDifferential
