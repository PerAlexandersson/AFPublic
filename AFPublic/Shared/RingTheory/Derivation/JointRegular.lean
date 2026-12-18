/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.GroundMixed
import all AFPublic.Shared.RingTheory.Derivation.MixedKernel

/-! # Exactness in the joint span of two families of forms -/

public section

namespace Derivation

variable {k K J ρ σ : Type} [Field K]

local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- Over every intermediate field, the joint span has no nonzero exact restriction. -/
@[expose] def JointRegular (k : Type) [Field k] [Algebra k K]
    (α : J → ρ → Ω) (β : J → σ → Ω) : Prop :=
  ∀ L : IntermediateField k K,
    NoExactForms L (fun p : J × ρ ↦ α p.1 p.2) (fun p : J × σ ↦ β p.1 p.2)

variable [Field k] [Algebra k K]
  {α : J → ρ → Module.Dual K (Derivation ℤ K K)}
  {β : J → σ → Module.Dual K (Derivation ℤ K K)}

theorem JointRegular.symm (h : JointRegular k α β) : JointRegular k β α := by
  exact fun L ω f hω hf ↦ h L ω f (by rwa [Set.union_comm]) hf

private theorem JointRegular.of_span (h : JointRegular k α β) (L : IntermediateField k K)
    {ι κ : Type} {s : ι → Ω} {t : κ → Ω}
    (hs : ∀ i, s i ∈ Submodule.span L
      (Set.range (fun p : J × ρ ↦ α p.1 p.2) ∪ Set.range (fun p : J × σ ↦ β p.1 p.2)))
    (ht : ∀ i, t i ∈ Submodule.span L
      (Set.range (fun p : J × ρ ↦ α p.1 p.2) ∪ Set.range (fun p : J × σ ↦ β p.1 p.2))) :
    NoExactForms L s t := by
  intro ω f hω hf
  apply h L ω f ?_ hf
  apply Submodule.span_le.mpr ?_ hω
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hs i
  · exact ht i

/-- Keeping selected labels of the first family preserves joint regularity. -/
theorem JointRegular.regular (h : JointRegular k α β) (L : IntermediateField k K)
    (S : Finset J) (i : J) : NoExactForms L (α i) (fun p : ↥S × ρ ↦ α p.1.val p.2) := by
  apply h.of_span L
  · exact fun r ↦ Submodule.subset_span (Or.inl ⟨(i, r), rfl⟩)
  · exact fun p ↦ Submodule.subset_span (Or.inl ⟨(p.1.val, p.2), rfl⟩)

/-- Ground-field combinations of the first family satisfy the mixed regularity test. -/
theorem JointRegular.noExact [Fintype ρ] (h : JointRegular k α β) (s : σ) (c : ρ → k) :
    NoExactForms (firstIntegrals (groundFormKernel α c)
      (fun X hX ↦ (mem_relative X).mp hX.1)) (fun j ↦ β j s) (groundFormCombination α c) := by
  let L : IntermediateField k K := firstIntegrals (groundFormKernel α c)
    (fun X hX ↦ (mem_relative X).mp hX.1)
  apply h.of_span L
  · exact fun j ↦ Submodule.subset_span (Or.inr ⟨(j, s), rfl⟩)
  · intro j
    change (∑ r, algebraMap k K (c r) • α j r) ∈ _
    apply Submodule.sum_mem
    intro r _
    exact Submodule.smul_mem _ (⟨algebraMap k K (c r), L.algebraMap_mem (c r)⟩ : L)
      (Submodule.subset_span (Or.inl ⟨(j, r), rfl⟩))

end Derivation
