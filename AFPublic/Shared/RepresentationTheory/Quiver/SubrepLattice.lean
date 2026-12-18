/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # The lattice and total dimension of actual quiver subrepresentations -/

public section

noncomputable section

namespace Quiver.RepSpace.Subrep

variable {k Q : Type*} [Field k] [Quiver Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {A : RepSpace k Q V}

/-- A subrepresentation is determined by its actual invariant subspaces. -/
theorem carrier_injective : Function.Injective (carrier : Subrep A → ∀ i, Submodule k (V i)) := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩ h
  cases h
  rfl

instance : PartialOrder (Subrep A) where
  le K L := ∀ i, K.carrier i ≤ L.carrier i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' i := (h i).trans (h' i)
  le_antisymm K L h h' := carrier_injective (funext fun i ↦ le_antisymm (h i) (h' i))

instance : Lattice (Subrep A) where
  sup K L := {
    carrier := K.carrier ⊔ L.carrier
    map_le i j a := by
      change (K.carrier i ⊔ L.carrier i).map _ ≤ K.carrier j ⊔ L.carrier j
      rw [Submodule.map_sup]
      exact sup_le ((K.map_le i j a).trans le_sup_left)
        ((L.map_le i j a).trans le_sup_right) }
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' i := sup_le (h i) (h' i)
  inf K L := {
    carrier := K.carrier ⊓ L.carrier
    map_le i j a := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨K.map_le i j a ⟨x, hx.1, rfl⟩, L.map_le i j a ⟨x, hx.2, rfl⟩⟩ }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' i := le_inf (h i) (h' i)

instance : OrderBot (Subrep A) where
  bot := ⟨fun _ ↦ ⊥, by simp⟩
  bot_le _ _ := bot_le

instance : OrderTop (Subrep A) where
  top := ⟨fun _ ↦ ⊤, by intros; exact le_top⟩
  le_top _ _ := le_top

@[simp] theorem bot_carrier (i : Q) : (⊥ : Subrep A).carrier i = ⊥ := rfl
@[simp] theorem top_carrier (i : Q) : (⊤ : Subrep A).carrier i = ⊤ := rfl
@[simp] theorem sup_carrier (K L : Subrep A) (i : Q) :
    (K ⊔ L).carrier i = K.carrier i ⊔ L.carrier i := rfl
@[simp] theorem inf_carrier (K L : Subrep A) (i : Q) :
    (K ⊓ L).carrier i = K.carrier i ⊓ L.carrier i := rfl

/-- Dimension at each vertex. -/
@[expose]
def dimensionVector (K : Subrep A) : Q → ℕ := fun i ↦ Module.finrank k (K.carrier i)

@[simp] theorem dimensionVector_bot : dimensionVector (⊥ : Subrep A) = 0 := by
  funext i
  simp [dimensionVector]

variable [Fintype Q] [∀ i, FiniteDimensional k (V i)]

/-- The sum of the actual vertex dimensions. -/
@[expose]
def totalDimension (K : Subrep A) : ℕ := ∑ i, K.dimensionVector i

/-- Strict containment cannot preserve total dimension in a finite-dimensional representation. -/
theorem totalDimension_strictMono : StrictMono (totalDimension (A := A)) := by
  intro K L hKL
  have hne : ∃ i, K.carrier i ≠ L.carrier i := by
    by_contra! h
    exact hKL.ne (carrier_injective (funext h))
  obtain ⟨i, hi⟩ := hne
  apply Finset.sum_lt_sum
  · intro j _
    exact Submodule.finrank_mono (hKL.le j)
  · exact ⟨i, Finset.mem_univ _,
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hKL.le i) hi)⟩

theorem totalDimension_mono : Monotone (totalDimension (A := A)) :=
  totalDimension_strictMono.monotone

/-- Equal total dimensions and containment identify the actual invariant subspaces. -/
theorem eq_of_le_of_totalDimension_eq {K L : Subrep A} (h : K ≤ L)
    (hd : K.totalDimension = L.totalDimension) : K = L := by
  by_contra hne
  exact (ne_of_lt (totalDimension_strictMono (lt_of_le_of_ne h hne))) hd

omit [∀ i, FiniteDimensional k (V i)] in
@[simp] theorem totalDimension_bot : totalDimension (⊥ : Subrep A) = 0 := by
  simp [totalDimension]

theorem totalDimension_eq_zero_iff (K : Subrep A) : K.totalDimension = 0 ↔ K = ⊥ := by
  constructor
  · intro h
    apply (eq_of_le_of_totalDimension_eq bot_le (by simpa using h.symm)).symm
  · rintro rfl
    exact totalDimension_bot

/-- Sum and intersection preserve the dimension valuation. -/
theorem totalDimension_sup_add_inf (K L : Subrep A) :
    (K ⊔ L).totalDimension + (K ⊓ L).totalDimension =
      K.totalDimension + L.totalDimension := by
  simp only [totalDimension, dimensionVector, sup_carrier, inf_carrier,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    Submodule.finrank_sup_add_finrank_inf_eq (K.carrier i) (L.carrier i)

end Quiver.RepSpace.Subrep
