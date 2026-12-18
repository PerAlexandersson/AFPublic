/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularProjectives
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepeatedFactor
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SliceInput
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Source-slot rigidity from opposite transpose -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- The left Euler character on the opposite is the negative original right character. -/
theorem leftEulerWeight_op (b : Q → ℕ) (i : Qᵒᵖ) :
    leftEulerWeight (fun j : Qᵒᵖ ↦ b j.unop) i = -eulerWeightRight b i.unop := by
  classical
  have hc (j : Q) : Fintype.card (Opposite.op j ⟶ i) =
      Fintype.card (i.unop ⟶ j) := (Fintype.card_congr Quiver.Hom.opEquiv).symm
  have hs : (∑ j : Qᵒᵖ, (Fintype.card (j ⟶ i) : ℤ) * b j.unop) =
      ∑ j : Q, (Fintype.card (i.unop ⟶ j) : ℤ) * b j := by
    calc
      _ = ∑ j : Q, (Fintype.card (Opposite.op j ⟶ i) : ℤ) * b j :=
        (Equiv.sum_comp (Opposite.equivToOpposite (α := Q)) _).symm
      _ = _ := by simp_rw [hc]
  rw [leftEulerWeight, ← coordLeftEulerWeight_eq_eulerForm]
  simp only [coordLeftEulerWeight, hs, eulerWeightRight_apply]
  ring

variable [IsAlgClosed k] [CharZero k]

/-- Source-variable rigidity is the target-variable trace theorem on the opposite quiver. -/
theorem stable_source_rigid_of_one_dimensional_character_ray {a b : Q → ℕ}
    (hDSop : DeterminantalSpanning k (fun i : Qᵒᵖ ↦ a i.unop))
    (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hA : IsDimensionStable (eulerWeightRight b) A) (hs : schofieldDet τ A B ≠ 0)
    (hray : ∀ M : ℕ, 0 < M →
      Module.finrank k (semiInvariants k a (M • eulerWeightRight b)) = 1) :
    Subsingleton (extSpace A A) := by
  have hw : (fun i : Qᵒᵖ ↦ -eulerWeightRight b i.unop) =
      leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop) :=
    funext fun i ↦ (leftEulerWeight_op b i).symm
  have hop : IsDimensionStable (leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop))
      (opCoordRep A) := by
    simpa only [hw] using isDimensionStable_opCoordRep hA
  have hsop : schofieldDet (oppositeSchofieldIndex τ) (opCoordRep B) (opCoordRep A) ≠ 0 := by
    rw [schofieldDet_opCoordRep]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs
  have hrayop (M : ℕ) (hM : 0 < M) :
      Module.finrank k (semiInvariants k (fun i : Qᵒᵖ ↦ a i.unop)
        (M • leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop))) = 1 := by
    have he := (semiInvariantsOppositeEquiv (k := k) a (M • eulerWeightRight b)).finrank_eq
    have hm : (fun i : Qᵒᵖ ↦ -(M • eulerWeightRight b) i.unop) =
        M • leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop) := by
      ext i
      simp only [Pi.smul_apply, leftEulerWeight_op, smul_neg]
    rw [hm] at he
    exact he.symm.trans (hray M hM)
  have hExt := stable_rigid_of_one_dimensional_character_ray hDSop
    (oppositeSchofieldIndex τ) (opCoordRep B) (opCoordRep A) hop hsop hrayop
  let _ := hExt
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [← finrank_extSpace_opCoordRep A A]
  exact Module.finrank_zero_of_subsingleton

/-- Coefficient one supplies every source-space character multiple by generalized Fulton. -/
theorem stable_source_rigid_of_circ_one {height : Q → ℕ} (hQ : IsAcyclicBy height)
    {a b : Q → ℕ} (hDS : DeterminantalSpanning k a)
    (hDSop : DeterminantalSpanning k (fun i : Qᵒᵖ ↦ a i.unop))
    (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) (B : CoordRep k Q b)
    (hA : IsDimensionStable (eulerWeightRight b) A) (hs : schofieldDet τ A B ≠ 0)
    (h1 : circ k a b = 1) : Subsingleton (extSpace A A) := by
  refine stable_source_rigid_of_one_dimensional_character_ray hDSop τ A B hA hs fun M hM ↦ ?_
  have hh := circ_nsmul_eq_one hQ hDS h1 hM
  change Module.finrank k (semiInvariants k a (eulerWeightRight (M • b))) = 1 at hh
  rwa [eulerWeightRight_nsmul] at hh

end Quiver.RepSpace.Reduction
