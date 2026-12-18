/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! # Pairwise finite-dimensional coordinates with retained block labels -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k I J : Type} [Field k] (K : I → J → Type)
variable [∀ i j, AddCommGroup (K i j)] [∀ i j, Module k (K i j)]
variable [∀ i j, FiniteDimensional k (K i j)]

/-- Basis indices with their two block labels. -/
abbrev PairBlockIndex := Σ i : I, Σ j : J, Fin (Module.finrank k (K i j))

/-- Fixed finite coordinates chosen separately in every block. -/
def pairBlockCoordinates : (∀ i j, K i j) ≃ₗ[k] (PairBlockIndex (k := k) K → k) where
  toFun z j := (Module.finBasis k (K j.1 j.2.1)).equivFun (z j.1 j.2.1) j.2.2
  invFun f i j := (Module.finBasis k (K i j)).equivFun.symm (fun t ↦ f ⟨i, j, t⟩)
  left_inv z := by
    funext i j
    exact (Module.finBasis k (K i j)).equivFun.symm_apply_apply (z i j)
  right_inv f := by
    funext j
    exact congrFun ((Module.finBasis k (K j.1 j.2.1)).equivFun.apply_symm_apply
      (fun t ↦ f ⟨j.1, j.2.1, t⟩)) j.2.2
  map_add' z z' := by
    funext j
    exact congrFun ((Module.finBasis k (K j.1 j.2.1)).equivFun.map_add
      (z j.1 j.2.1) (z' j.1 j.2.1)) j.2.2
  map_smul' c z := by
    funext j
    exact congrFun ((Module.finBasis k (K j.1 j.2.1)).equivFun.map_smul c (z j.1 j.2.1)) j.2.2

/-- A zero block has zero coordinates. -/
theorem pairBlockCoordinates_zero_block (z : ∀ i j, K i j) (i : I) (j : J)
    (hz : z i j = 0) (t : Fin (Module.finrank k (K i j))) :
    pairBlockCoordinates K z ⟨i, j, t⟩ = 0 := by
  change (Module.finBasis k (K i j)).equivFun (z i j) t = 0
  rw [hz, map_zero]
  rfl

/-- A basis vector is supported only at its prescribed ordered block pair. -/
theorem pairBlockCoordinates_single_off_block [DecidableEq (PairBlockIndex (k := k) K)]
    (b : PairBlockIndex (k := k) K) (i : I) (j : J)
    (hij : i ≠ b.1 ∨ j ≠ b.2.1) :
    (pairBlockCoordinates K).symm (Pi.single b 1) i j = 0 := by
  classical
  change (Module.finBasis k (K i j)).equivFun.symm
    (fun t : Fin (Module.finrank k (K i j)) ↦
      (Pi.single b 1 : PairBlockIndex (k := k) K → k) ⟨i, j, t⟩) = 0
  have hz : (fun t : Fin (Module.finrank k (K i j)) ↦
      (Pi.single b 1 : PairBlockIndex (k := k) K → k) ⟨i, j, t⟩) = 0 := by
    funext t
    have hne : (⟨i, j, t⟩ : PairBlockIndex (k := k) K) ≠ b := by
      intro he
      have hi : i = b.1 := congrArg Sigma.fst he
      cases hij with
      | inl h => exact h hi
      | inr h =>
        subst i
        exact h (congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj he).2))
    simp [hne]
  rw [hz, map_zero]

end Quiver.RepSpace.Reduction
