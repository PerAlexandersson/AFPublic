/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ConnectionCoordinates
import AFPublic.Shared.LinearAlgebra.FiniteQuotientTest
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

/-! # A finite set of projections detects splitting across two affine charts -/

public section

namespace Derivation.LineFrame

open KaehlerDifferential

variable {K F E I : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  [Finite I] {A : I → Subalgebra K F}

/-- Finitely many scalar projections suffice simultaneously on all product charts.
When their summed evaluations vanish, the connection difference is a sum of
functions regular on the two affine opens. -/
theorem connection_splitting (U V : Subalgebra K E) (C : ∀ i, ConnectionTerms (A i) E) :
    ∃ (m : ℕ) (q : Fin m → E →ₗ[K] K),
      (∀ j, ∀ u ∈ U, q j u = 0) ∧ (∀ j, ∀ v ∈ V, q j v = 0) ∧
      ∀ (k : Type) [Field k] [Algebra k K] (n : ℕ) (u : Fin n → I)
        (y : ∀ r, A (u r) →ₐ[K] K) (X : Derivation k K K),
        (∀ j, (∑ r, pointEvaluation k (y r) ((C (u r)).form (q j)) X) = 0) →
          ∃ a ∈ U, ∃ b ∈ V, a + b = ∑ r, (C (u r)).pointValue (y r) X := by
  let S := ⋃ i, Set.range (C i).w
  have hs : S.Finite := Set.finite_iUnion fun i ↦ Set.finite_range _
  let M := U.toSubmodule ⊔ V.toSubmodule
  obtain ⟨m, q, hq, htest⟩ := M.finite_quotient_test S hs
  refine ⟨m, q, fun j a ha ↦ hq j a (Submodule.mem_sup_left ha),
    fun j b hb ↦ hq j b (Submodule.mem_sup_right hb), ?_⟩
  intro k _ _ n u y X hx
  change ∃ a ∈ U.toSubmodule, ∃ b ∈ V.toSubmodule,
    a + b = ∑ r, (C (u r)).pointValue (y r) X
  apply Submodule.mem_sup.mp
  apply htest
  · apply Submodule.sum_mem
    intro r _
    unfold ConnectionTerms.pointValue
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_iUnion.mpr ⟨u r, Set.mem_range_self i⟩))
  · intro j
    simpa only [ConnectionTerms.point_form, map_sum] using hx j

end Derivation.LineFrame
