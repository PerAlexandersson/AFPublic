/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.GroundMixed

/-! # Kernel detection by two mixed comparisons -/

public section

namespace Derivation

variable {K J ρ σ : Type} [Field K] [Fintype J] [Fintype ρ]

local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- The hypotheses of the ground-field mixed comparison, simultaneously for every form
of the second family. -/
structure MixedForms (k : Type) [Field k] [Algebra k K] [Fintype σ]
    (α : J → ρ → Ω) (β : J → σ → Ω) : Prop where
  closed : ∀ j r, IsClosedFormOn (relative k K) (α j r)
  independent : ∀ c : ρ → k, c ≠ 0 →
    ∃ X ∈ relative k K, ∃ j, groundFormCombination α c j X ≠ 0
  trace : ∀ X ∈ relative k K, ∀ r, ∑ j, α j r X = 0
  closed_right : ∀ j s, IsClosedFormOn (relative k K) (β j s)
  trace_right : ∀ X ∈ relative k K, ∀ s, ∑ j, β j s X = 0
  mixed : ∀ X ∈ relative k K, ∀ Y ∈ relative k K, ∀ r s,
    ∑ j, (α j r X * β j s Y - α j r Y * β j s X) = 0
  noExact : ∀ (s : σ) (c : ρ → k), c ≠ 0 →
    NoExactForms (firstIntegrals (groundFormKernel α c)
      (fun X hX ↦ (mem_relative X).mp hX.1)) (fun j ↦ β j s) (groundFormCombination α c)
  permutation : ∀ (s : σ) (c : ρ → k), c ≠ 0 → ∀ d : J → k,
    (∀ X ∈ groundFormKernel α c, ∑ j, algebraMap k K (d j) * β j s X = 0) →
    ∀ π : Equiv.Perm J, ∀ X ∈ groundFormKernel α c,
      ∑ j, algebraMap k K (d j) * β (π j) s X = 0

variable {k : Type} [Field k] [Algebra k K] [Fintype σ] [CharZero k]
  [Fact (algebraicClosure k K = ⊥)]
  {α : J → ρ → Module.Dual K (Derivation ℤ K K)}
  {β : J → σ → Module.Dual K (Derivation ℤ K K)}

private theorem MixedForms.vanishes_of_combination (h : MixedForms k α β) :
    ∀ c : ρ → k, c ≠ 0 → ∀ X ∈ relative k K,
      (∀ j, ∑ r, algebraMap k K (c r) * α j r X = 0) → ∀ j s, β j s X = 0 := by
  intro c hc X hX hz j s
  exact vanishes_on_ground_mixed_kernel α (fun i ↦ β i s) (MixedForms.closed h)
    (fun i ↦ MixedForms.closed_right h i s) (MixedForms.independent h) (MixedForms.trace h)
    (fun Y hY ↦ MixedForms.trace_right h Y hY s)
    (fun Y hY Z hZ r ↦ MixedForms.mixed h Y hY Z hZ r s)
    (MixedForms.noExact h s) (MixedForms.permutation h s) c hc X hX hz j

/-- Annihilating the first family annihilates the second family. -/
theorem MixedForms.vanishes [Nonempty ρ] (h : MixedForms k α β) :
    ∀ X ∈ relative k K, (∀ j r, α j r X = 0) → ∀ j s, β j s X = 0 := by
  intro X hX hz
  let c : ρ → k := fun _ ↦ 1
  have hc : c ≠ 0 := by
    intro he
    obtain ⟨r⟩ := ‹Nonempty ρ›
    exact one_ne_zero (congrFun he r)
  refine MixedForms.vanishes_of_combination h c hc X hX fun j ↦ ?_
  simp only [hz j, mul_zero, Finset.sum_const_zero]

/-- With the mixed comparison available in both directions, a nonzero ground-field
combination detects the whole common kernel. -/
theorem MixedForms.detect [Nonempty σ] (h : MixedForms k α β) (h' : MixedForms k β α) :
    ∀ c : ρ → k, c ≠ 0 → ∀ X ∈ relative k K,
      (∀ j, ∑ r, algebraMap k K (c r) * α j r X = 0) → ∀ j r, α j r X = 0 := by
  intro c hc X hX hz
  exact MixedForms.vanishes h' X hX (MixedForms.vanishes_of_combination h c hc X hX hz)

end Derivation
