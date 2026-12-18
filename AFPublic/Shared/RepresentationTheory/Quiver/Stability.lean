/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Numerical semistability for quiver representations -/

@[expose] public section

namespace Quiver.RepSpace

universe u v w t t'

variable {Q : Type v} [Fintype Q]

/-- Evaluation of an integral vertex weight on a natural dimension vector. -/
def weight (θ : Q → ℤ) (d : Q → ℕ) : ℤ := ∑ i, θ i * d i

variable [Quiver.{w} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The companion's right Euler weight, `-⟨·,β⟩`. -/
noncomputable def eulerWeightRight (β : Q → ℕ) : Q → ℤ := by
  classical
  exact fun i ↦ -eulerForm Q (Pi.single i 1) (fun j ↦ (β j : ℤ))

/-- The Euler weight has the usual outgoing-arrow formula. -/
theorem eulerWeightRight_apply (β : Q → ℕ) (i : Q) :
    eulerWeightRight β i = -(β i : ℤ) +
      ∑ j, (Fintype.card (i ⟶ j) : ℤ) * β j := by
  classical
  simp [eulerWeightRight, eulerForm, Pi.single_apply, Finset.sum_ite_irrel,
    sub_eq_add_neg, add_comm]

/-- Evaluating the Euler weight gives the negative Euler pairing. -/
theorem weight_eulerWeightRight (β d : Q → ℕ) :
    weight (eulerWeightRight β) d =
      -eulerForm Q (fun i ↦ (d i : ℤ)) (fun i ↦ (β i : ℤ)) := by
  classical
  simp only [weight, eulerWeightRight_apply, add_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_mul, eulerForm, neg_sub]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [mul_comm]

variable {k : Type u} [Field k]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- The numerical subrepresentation inequalities, with the companion's sign convention.
For King's semistability one also imposes weight zero on the whole representation. -/
def IsSemistable (θ : Q → ℤ) (A : RepSpace k Q V) : Prop :=
  ∀ K : Subrep A, weight θ (fun i ↦ Module.finrank k (K.carrier i)) ≤ 0

variable [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)] in
/-- Vanishing of extensions descends to subrepresentations in the source. -/
theorem subsingleton_extSpace_restrict {A : RepSpace k Q V} {B : RepSpace k Q W}
    (hE : Subsingleton (extSpace A B)) (K : Subrep A) :
    Subsingleton (extSpace K.restrict B) := by
  let := hE
  exact (extSpace_restrict_surjective K B).subsingleton

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)] in
/-- Vanishing of extensions descends to quotients in the target. -/
theorem subsingleton_extSpace_quotient {A : RepSpace k Q V} {B : RepSpace k Q W}
    (hE : Subsingleton (extSpace A B)) (L : Subrep B) :
    Subsingleton (extSpace A L.quotient) := by
  let := hE
  exact (extSpace_quotient_surjective A L).subsingleton

/-- Perpendicular representations have total Euler weight zero. -/
theorem weight_eq_zero_of_perp (A : RepSpace k Q V) (B : RepSpace k Q W)
    (hH : homSpace A B = ⊥) (hE : Subsingleton (extSpace A B)) :
    weight (eulerWeightRight (fun i ↦ Module.finrank k (W i)))
      (fun i ↦ Module.finrank k (V i)) = 0 := by
  let := hE
  have he := finrank_homSpace_sub_finrank_extSpace A B
  rw [hH, finrank_bot,
    Module.finrank_zero_of_subsingleton (R := k) (M := extSpace A B),
    Nat.cast_zero, sub_self] at he
  rw [weight_eulerWeightRight, ← he, neg_zero]

/-- The easy implication of King's criterion: a perpendicular pair gives the inequalities.
The target dimension vector is explicitly the dimension vector of `B`. -/
theorem isSemistable_of_perp (A : RepSpace k Q V) (B : RepSpace k Q W)
    (_hH : homSpace A B = ⊥) (hE : Subsingleton (extSpace A B)) :
    IsSemistable (eulerWeightRight (fun i ↦ Module.finrank k (W i))) A := by
  intro K
  let := subsingleton_extSpace_restrict hE K
  have he := finrank_homSpace_sub_finrank_extSpace K.restrict B
  rw [Module.finrank_zero_of_subsingleton (R := k) (M := extSpace K.restrict B),
    Nat.cast_zero, sub_zero] at he
  rw [weight_eulerWeightRight, ← he]
  exact neg_nonpos.mpr (Int.natCast_nonneg _)

/-- A subobject of the target of a one-dimensional Hom space has Euler pairing at most one.
This is the Hom-injection step in companion `local-lemma-2`. -/
theorem eulerForm_le_one_of_finrank_homSpace_eq_one
    (A : RepSpace k Q V) (B : RepSpace k Q W) (L : Subrep B)
    (h : Module.finrank k (homSpace A B) = 1) :
    eulerForm Q (fun i ↦ (Module.finrank k (V i) : ℤ))
      (fun i ↦ (Module.finrank k (L.carrier i) : ℤ)) ≤ 1 := by
  have hi := LinearMap.finrank_le_finrank_of_injective
    (f := homSubtypePush A L) (L.covariantSequence A).kerLeft_injective
  have he := finrank_homSpace_sub_finrank_extSpace A L.restrict
  rw [h] at hi
  lia

end Quiver.RepSpace
