/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import AFPublic.Shared.RepresentationTheory.Quiver.CoordinateVelocity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import AFPublic.Shared.RingTheory.MvPolynomial.HeightIndependent

/-! # Codimension of a pair with a varying target -/

public section

namespace Quiver.RepSpace

variable {Q : Type} [Quiver.{0} Q] [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] {a b : Q → ℕ}

/-- For a general source defined over `L`, the target's evaluation-kernel
height over `L` bounds the codimension of the pair velocity space. -/
theorem pairCodim_le_of_target_height {K L k : Type} [Field K] [CharZero K]
    [Field L] [Field k] [Algebra K L] [Algebra K k] [Algebra L k] [IsScalarTower K L k]
    {A : CoordRep k Q a} {B : CoordRep k Q b} {n : ℕ}
    (ha : AlgebraicIndependent K (arrowCoords a a k A))
    (hb : Set.range (arrowCoords a a k A) ⊆ Set.range (algebraMap L k))
    (h : (RingHom.ker (MvPolynomial.aeval (R := L) (arrowCoords b b k B)).toRingHom).height ≤ n) :
    pairCodim A B ≤ n := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  obtain ⟨ι, _, d, hd, hc⟩ := MvPolynomial.exists_independent_of_height_le h
  let e := Equiv.sumComm (RepVar a) ι
  have hi : AlgebraicIndependent K (coords A B ∘ Sum.map id d) := by
    convert (ha.sumElim_of_tower hb hd).comp e e.injective using 1
    funext j
    cases j <;> rfl
  have hv := pairCodim_le_of_independent A B (Sum.map id d) hi
  rw [Fintype.card_sum, Fintype.card_sum] at hv
  have h' := hv.trans (Nat.add_le_add_left hc (Fintype.card (RepVar a)))
  rw [← Nat.add_assoc (Fintype.card (RepVar a)) (Fintype.card ι) n,
    Nat.add_comm (pairCodim A B)] at h'
  exact Nat.le_of_add_le_add_left h'

end Quiver.RepSpace
