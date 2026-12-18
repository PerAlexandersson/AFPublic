/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.ScalarExpansion
public import AFPublic.Shared.FieldTheory.OrbitRows

/-! # Descent of invariant subspaces in a compositum -/

public section

namespace Submodule

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F]

/-- A subspace invariant under automorphisms of the scalars is spanned by
its vectors over the smaller field, provided the ambient space is so spanned. -/
theorem scalar_descent
    (hf : ∀ x : K, (∀ σ : K ≃ₐ[k] K, σ x = x) → x ∈ Set.range (algebraMap k K))
    (V : Submodule k F) (P : Submodule K F) (hp : P ≤ span K (V : Set F))
    (h : ∀ σ : K ≃ₐ[k] K, ∃ τ : F ≃+* F,
      (∀ a, τ (algebraMap K F a) = algebraMap K F (σ a)) ∧
      (∀ v ∈ V, τ v = v) ∧ ∀ x ∈ P, τ x ∈ P) :
    P = span K {x : F | x ∈ V ∧ x ∈ P} := by
  refine le_antisymm ?_ (span_le.mpr fun _ hx ↦ hx.2)
  intro x hx
  obtain ⟨I, _, a, v, ha, hv, he⟩ := V.scalar_expansion (hp hx)
  have he' (σ : K ≃ₐ[k] K) : (∑ i, σ (a i) • v i) ∈ P := by
    obtain ⟨τ, hτ, hv', hp'⟩ := h σ
    have hsum : τ (∑ i, a i • v i) = ∑ i, σ (a i) • v i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, hτ, hv' _ (hv i), Algebra.smul_def]
    rw [← hsum, he]
    exact hp' _ hx
  rw [← he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (subset_span (show v i ∈ {x : F | x ∈ V ∧ x ∈ P} from
      ⟨hv i, ha.mem_of_orbit_rows hf P v he' i⟩))

end Submodule
