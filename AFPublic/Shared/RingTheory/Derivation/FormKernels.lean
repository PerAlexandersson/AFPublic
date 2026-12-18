/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import AFPublic.Shared.RingTheory.Derivation.TransverseBracket
public import Mathlib.Data.Finset.BooleanAlgebra

/-! # Common kernels of labelled families of forms -/

public section

namespace Derivation

variable {K J ρ : Type} [Field K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- The ground-linear derivations annihilated by all forms at the selected labels. -/
@[expose] noncomputable def formKernel (k : Type) [Field k] [Algebra k K]
    (α : J → ρ → Ω) (S : Finset J) : Submodule K D :=
  relative k K ⊓ ⨅ j : S, ⨅ r : ρ, LinearMap.ker (α j r)

theorem mem_formKernel (k : Type) [Field k] [Algebra k K]
    (α : J → ρ → Ω) (S : Finset J) (X : D) :
    X ∈ formKernel k α S ↔ X ∈ relative k K ∧ ∀ j ∈ S, ∀ r, α j r X = 0 := by
  simp only [formKernel, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

theorem formKernel_le (k : Type) [Field k] [Algebra k K] (α : J → ρ → Ω) (S : Finset J) :
    formKernel k α S ≤ relative k K := inf_le_left

theorem formKernel_antitone (k : Type) [Field k] [Algebra k K] (α : J → ρ → Ω) :
    Antitone (formKernel k α) := by
  intro S T hST X hX
  obtain ⟨hrel, h⟩ := (mem_formKernel k α T X).mp hX
  exact (mem_formKernel k α S X).mpr ⟨hrel, fun j hj ↦ h j (hST hj)⟩

theorem formKernel_involutive (k : Type) [Field k] [Algebra k K] (α : J → ρ → Ω)
    (ha : ∀ j r, IsClosedFormOn (relative k K) (α j r))
    (S : Finset J) : IsInvolutive (formKernel k α S) := by
  intro X hX Y hY
  obtain ⟨hx, hx₀⟩ := (mem_formKernel k α S X).mp hX
  obtain ⟨hy, hy₀⟩ := (mem_formKernel k α S Y).mp hY
  refine (mem_formKernel k α S ⁅X, Y⁆).mpr
    ⟨vertical_bracket (⊥ : IntermediateField k K) X hx Y hy, ?_⟩
  intro j hj r
  rw [← ha j r X hx Y hy, hx₀ j hj r, hy₀ j hj r, map_zero, map_zero, sub_zero]

variable [DecidableEq J]

theorem mem_formKernel_insert (k : Type) [Field k] [Algebra k K]
    (α : J → ρ → Ω) (S : Finset J) (i : J) (X : D) :
    X ∈ formKernel k α (insert i S) ↔ X ∈ formKernel k α S ∧ ∀ r, α i r X = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact ⟨formKernel_antitone k α (Finset.subset_insert i S) h,
      ((mem_formKernel k α (insert i S) X).mp h).2 i (Finset.mem_insert_self i S)⟩
  · rintro ⟨h, hi⟩
    obtain ⟨hrel, hS⟩ := (mem_formKernel k α S X).mp h
    refine (mem_formKernel k α (insert i S) X).mpr ⟨hrel, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hS j hj

theorem formKernel_inf (k : Type) [Field k] [Algebra k K]
    (α : J → ρ → Ω) (S : Finset J) (i j : J) :
    formKernel k α (insert i S) ⊓ formKernel k α (insert j S) =
      formKernel k α (insert i (insert j S)) := by
  ext X
  simp only [Submodule.mem_inf, mem_formKernel_insert]
  constructor
  · exact fun ⟨⟨hS, hi⟩, ⟨_, hj⟩⟩ ↦ ⟨⟨hS, hj⟩, hi⟩
  · exact fun ⟨⟨hS, hj⟩, hi⟩ ↦ ⟨⟨hS, hi⟩, ⟨hS, hj⟩⟩

/-- Intersecting all one-label enlargements of a proper selection imposes every form. -/
theorem formKernel_iInf [Fintype J] (k : Type) [Field k] [Algebra k K]
    (α : J → ρ → Ω) (S : Finset J) {n : ℕ} [NeZero n]
    (e : Fin n ≃ ↥(Sᶜ : Finset J)) :
    (⨅ i, formKernel k α (insert (e i).val S)) = formKernel k α Finset.univ := by
  ext X
  rw [Submodule.mem_iInf]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hS := ((mem_formKernel_insert k α S (e i₀).val X).mp (h i₀)).1
    obtain ⟨hrel, hbase⟩ := (mem_formKernel k α S X).mp hS
    refine (mem_formKernel k α Finset.univ X).mpr ⟨hrel, ?_⟩
    intro j _ r
    by_cases hj : j ∈ S
    · exact hbase j hj r
    · let z : ↥(Sᶜ : Finset J) := ⟨j, Finset.mem_compl.mpr hj⟩
      have hz := ((mem_formKernel_insert k α S (e (e.symm z)).val X).mp (h (e.symm z))).2 r
      simpa only [e.apply_symm_apply] using hz
  · exact formKernel_antitone k α (Finset.subset_univ _) h

end Derivation
