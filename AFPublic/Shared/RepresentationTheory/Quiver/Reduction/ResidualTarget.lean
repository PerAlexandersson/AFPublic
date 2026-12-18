/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Nonnegative residual target dimensions

## Main declarations

* `nonnegative_of_outgoing_recurrence_on_support`: backward induction on an acyclic quiver.
* `exists_residual_target`: the nonnegative residual in a supported Euler decomposition.
* `exists_constant_schofield_of_weight_zero_on_support`: a residual target has a
  nonzero constant determinant, using the proved fixed-target spanning comparison.

Source: companion `core-lemma-1`, residual-target construction. The final declaration
uses existential determinantal spanning explicitly. It avoids constructing particular
outgoing isomorphisms: complete prescribed-target spanning already supplies a nonzero
constant determinant when its character is zero on the source support.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- An integral outgoing recurrence propagates nonnegativity from the complement of
the source support. A maximal-height negative coordinate would be a sum of
nonnegative coordinates, since all its outgoing neighbors have greater height. -/
theorem nonnegative_of_outgoing_recurrence_on_support {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (a : Q → ℕ) (b : Q → ℤ)
    (hoff : ∀ i, a i = 0 → 0 ≤ b i)
    (hon : ∀ i, a i ≠ 0 → b i = ∑ j, (Fintype.card (i ⟶ j) : ℤ) * b j) :
    ∀ i, 0 ≤ b i := by
  classical
  by_contra hn
  push Not at hn
  let S := Finset.univ.filter fun i ↦ b i < 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image height hS
  have hbi : b i < 0 := (Finset.mem_filter.mp hi).2
  have hai : a i ≠ 0 := fun hz ↦ (not_le_of_gt hbi) (hoff i hz)
  have hsum : 0 ≤ ∑ j, (Fintype.card (i ⟶ j) : ℤ) * b j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hj : 0 ≤ b j
    · exact mul_nonneg (Int.natCast_nonneg _) hj
    · have hbj : b j < 0 := lt_of_not_ge hj
      have hji := hmax j (by simp [S, hbj])
      have : IsEmpty (i ⟶ j) := ⟨fun f ↦ by have := hQ i j ⟨f⟩; lia⟩
      simp
  rw [← hon i hai] at hsum
  exact (not_le_of_gt hbi) hsum

/-- Supported target dimensions representing the primitive character and the removed
gcd leave a nonnegative residual target. All character equations are restricted to the
source support; no ambient sincerity is required. -/
theorem exists_residual_target {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (a β e f : Q → ℕ) (χ γ : Q → ℤ) (M : ℕ)
    (he : ∀ i, a i = 0 → e i = 0) (hf : ∀ i, a i = 0 → f i = 0)
    (hχ : ∀ i, a i ≠ 0 → χ i = eulerWeightRight e i)
    (hγ : ∀ i, a i ≠ 0 → γ i = eulerWeightRight f i)
    (hw : ∀ i, a i ≠ 0 → eulerWeightRight β i - γ i = (M : ℤ) * χ i) :
    ∃ b₀ : Q → ℕ, β = b₀ + f + M • e ∧
      ∀ i, a i ≠ 0 → eulerWeightRight b₀ i = 0 := by
  classical
  let b : Q → ℤ := fun i ↦ (β i : ℤ) - (f i : ℤ) - (M : ℤ) * e i
  have hrec (i : Q) (hi : a i ≠ 0) :
      b i = ∑ j, (Fintype.card (i ⟶ j) : ℤ) * b j := by
    have heuler := hw i hi
    rw [hχ i hi, hγ i hi] at heuler
    simp only [eulerWeightRight_apply] at heuler
    have hsum : (∑ j, (Fintype.card (i ⟶ j) : ℤ) * b j) =
        (∑ j, (Fintype.card (i ⟶ j) : ℤ) * β j) -
        (∑ j, (Fintype.card (i ⟶ j) : ℤ) * f j) -
        (M : ℤ) * ∑ j, (Fintype.card (i ⟶ j) : ℤ) * e j := by
      simp only [b, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    dsimp only [b]
    linear_combination -heuler
  have hnonneg : ∀ i, 0 ≤ b i :=
    nonnegative_of_outgoing_recurrence_on_support hQ a b (fun i hi ↦ by
      simp only [b, he i hi, hf i hi, Nat.cast_zero, mul_zero, sub_zero]
      exact Int.natCast_nonneg _) hrec
  let b₀ : Q → ℕ := fun i ↦ (b i).toNat
  have hcast : ∀ i, (b₀ i : ℤ) = b i := fun i ↦ Int.toNat_of_nonneg (hnonneg i)
  refine ⟨b₀, ?_, ?_⟩
  · funext i
    have hi := hcast i
    change (b₀ i : ℤ) = (β i : ℤ) - f i - (M : ℤ) * e i at hi
    have hn : (β i : ℤ) = (b₀ i : ℤ) + f i + (M : ℤ) * e i := by lia
    exact_mod_cast hn
  · intro i hi
    rw [eulerWeightRight_apply, hcast, hrec i hi]
    simp only [hcast, neg_add_cancel]

/-- A zero supported character has a nonzero constant prescribed-target determinant.
This uses only existential DW spanning and acyclicity, via the established comparison. -/
theorem exists_constant_schofield_of_weight_zero_on_support {k : Type} [Field k]
    [IsAlgClosed k] [CharZero k] {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (hDS : ∀ a : Q → ℕ, DeterminantalSpanning k a) (a b : Q → ℕ)
    (hw : ∀ i, a i ≠ 0 → eulerWeightRight b i = 0)
    (τ : AIdx a b ≃ VIdx a b) :
    ∃ B : CoordRep k Q b, ∃ z : kˣ, schofieldPolyLeft τ B = MvPolynomial.C (z : k) := by
  have hspace : semiInvariants k a (eulerWeightRight b) = semiInvariants k a 0 :=
    semiInvariants_eq_of_weight_eq_on_support a _ _ hw
  have hne : semiInvariants k a (eulerWeightRight b) ≠ ⊥ := by
    rw [hspace]
    exact (Submodule.ne_bot_iff _).mpr ⟨1, one_mem_semiInvariants, one_ne_zero⟩
  obtain ⟨B, hB⟩ := exists_schofieldPolyLeft_ne_zero_of_span τ
    (sourceDeterminantalSpanningInput_of_acyclic hQ hDS a b τ) hne
  have hm := schofieldPolyLeft_mem_semiInvariants τ B
  rw [hspace] at hm
  obtain ⟨z, hz⟩ := (Set.ext_iff.mp (semiInvariants_zero_eq_range_C hQ) _).mp hm
  have hz0 : z ≠ 0 := fun h ↦ hB (by rw [← hz, h, map_zero])
  exact ⟨B, Units.mk0 z hz0, hz.symm⟩

end Quiver.RepSpace.Reduction
