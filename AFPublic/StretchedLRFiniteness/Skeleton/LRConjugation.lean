/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm
import AFPublic.Shared.SymmetricFunctions.Stable.LittlewoodRichardson
import AFPublic.Shared.SymmetricFunctions.Stable.JacobiTrudi
import AFPublic.Shared.TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import AFPublic.Shared.TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LittlewoodRichardson
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi

/-!
# Conjugation invariance of Littlewood--Richardson coefficients

## Main declarations

* `StretchedLRFiniteness.Skeleton.lrConjugation`: the `LRConjugation` input to P1.

We apply the omega algebra involution to the stable Littlewood--Richardson expansion and compare
Schur coordinates over the integers. This discharges the conjugation input in the companion's
`prelim-the-three-arm-calculation`; it does not supply the standard-pair multiplicity identity.
The symmetric-function ingredients are ported from Tau Ceti commit
`2843bb3f0450e701334fe1dddc734c847d207883` (Apache-2.0).
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open TauCeti TauCeti.SymmetricFunction YoungDiagram DirectSum

private theorem schur_mul_of_size (lam mu : YoungDiagram) (n : ℕ)
    (hn : lam.card + mu.card = n) :
    (of _ lam.card (stableSchur ℤ (shapePartition lam)) *
        of _ mu.card (stableSchur ℤ (shapePartition mu)) : SymmetricFunction ℤ) =
      ∑ rho : n.Partition, Nat.card (LRTableau lam (ofPartition rho) mu) •
        of _ n (stableSchur ℤ rho) := by
  subst n
  exact of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau lam mu

private theorem natCard_lrTableau_conjugate_partition (lam mu : YoungDiagram)
    (rho : (lam.card + mu.card).Partition) :
    Nat.card (LRTableau lam (ofPartition rho) mu) =
      Nat.card (LRTableau lam.transpose (ofPartition rho.conjugate) mu.transpose) := by
  classical
  have h := congrArg (omega ℤ)
    (of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau (R := ℤ) lam mu)
  simp only [map_mul, map_sum, map_nsmul] at h
  rw [omega_of_stableSchur_shapePartition lam, omega_of_stableSchur_shapePartition mu] at h
  simp only [omega_of_stableSchur] at h
  have htrans := schur_mul_of_size lam.transpose mu.transpose (lam.card + mu.card)
    (by simp only [YoungDiagram.card_transpose])
  rw [htrans] at h
  have hrepr (a b : (lam.card + mu.card).Partition) :
      (schurBasis ℤ).repr (of _ (lam.card + mu.card) (stableSchur ℤ a))
        ⟨lam.card + mu.card, b⟩ = if a = b then 1 else 0 := by
    rw [← schurBasis_apply (R := ℤ) ⟨lam.card + mu.card, a⟩,
      Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  have hc (a : (lam.card + mu.card).Partition) :
      a.conjugate = rho.conjugate ↔ a = rho := by
    constructor
    · intro ha
      have := congrArg Nat.Partition.conjugate ha
      simpa only [Nat.Partition.conjugate_conjugate] using this
    · rintro rfl
      rfl
  let coeff : SymmetricFunction ℤ →ₗ[ℤ] ℤ :=
    (Finsupp.lapply ⟨lam.card + mu.card, rho.conjugate⟩).comp
      (schurBasis ℤ).repr.toLinearMap
  have hcoeff (a : (lam.card + mu.card).Partition) :
      coeff (of _ (lam.card + mu.card) (stableSchur ℤ a)) =
        if a = rho.conjugate then 1 else 0 := hrepr a rho.conjugate
  have hcoef := congrArg coeff h
  simp only [map_sum, map_nsmul, hcoeff, hc] at hcoef
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hcoef
  exact_mod_cast hcoef.symm

/-- Conjugating all three Young diagrams preserves the ordinary LR coefficient. -/
theorem lrConjugation : LRConjugation := by
  intro lam mu nu
  by_cases h : nu.card = lam.card + mu.card
  · have hp := natCard_lrTableau_conjugate_partition lam mu (nu.toPartition h)
    simpa only [ofPartition_conjugate, ofPartition_toPartition] using hp
  · have ht : nu.transpose.card ≠ lam.transpose.card + mu.transpose.card := by
      simpa only [card_transpose] using h
    have := isEmpty_lrTableau_of_card_ne h
    have := isEmpty_lrTableau_of_card_ne ht
    simp

end StretchedLRFiniteness.Skeleton
