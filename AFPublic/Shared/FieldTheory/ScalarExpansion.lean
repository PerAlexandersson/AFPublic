/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Independent scalar coefficients in a span -/

public section

namespace Submodule

/-- Write a vector in the extended span using independent coefficients.
The vectors multiplying those coefficients remain in the original subspace. -/
theorem scalar_expansion {k K M : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    (V : Submodule k M) {x : M} (hx : x ∈ span K (V : Set M)) :
    ∃ (I : Type) (_ : Fintype I) (a : I → K) (v : I → M),
      LinearIndependent k a ∧ (∀ i, v i ∈ V) ∧ (∑ i, a i • v i) = x := by
  classical
  let b := Module.Free.chooseBasis k K
  let f := Finsupp.lsum k (fun i ↦ b i • V.subtype)
  have he : x ∈ LinearMap.range f := by
    induction hx using closure_induction with
    | zero => exact (LinearMap.range f).zero_mem
    | add _ _ _ _ h₁ h₂ => exact (LinearMap.range f).add_mem h₁ h₂
    | smul_mem c y hy =>
      have hc : (∑ i ∈ (b.repr c).support, b.repr c i • b i) = c := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr c
      rw [← hc, Finset.sum_smul]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [smul_assoc]
      exact (LinearMap.range f).smul_mem _ ⟨Finsupp.single i (⟨y, hy⟩ : V),
        Finsupp.lsum_single k _ i (⟨y, hy⟩ : V)⟩
  obtain ⟨u, hu⟩ := he
  refine ⟨u.support, inferInstance, b ∘ Subtype.val, fun i ↦ u i.val,
    b.linearIndependent.comp _ Subtype.val_injective, fun i ↦ (u i.val).property, ?_⟩
  change (∑ i : u.support, b i.val • (u i.val : M)) = x
  rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun i ↦ b i • (u i : M))]
  exact hu

end Submodule
