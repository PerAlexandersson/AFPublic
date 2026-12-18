/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces

/-!
# Sincere representations detect finite-dimensional injectives

## Main declarations

* `eulerWeightRight_nonpos_of_injective`
* `injective_eq_zero_of_hom_zero_of_sincere`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q : Type} [Field k] [Fintype Q] [Quiver.{0} Q]
  [∀ i j : Q, Fintype (i ⟶ j)]
variable {W : Q → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, FiniteDimensional k (W i)]

/-- An injective representation has nonpositive right Euler character.
Only Ext vanishing against the vertex simples is used. -/
theorem eulerWeightRight_nonpos_of_injective [DecidableEq Q] (C : RepSpace k Q W)
    (hExt : ∀ i, Subsingleton (extSpace (0 : CoordRep k Q (Pi.single i (1 : ℕ))) C))
    (i : Q) : eulerWeightRight (fun j ↦ Module.finrank k (W j)) i ≤ 0 := by
  let := hExt i
  let ε : Q → ℕ := Pi.single i 1
  let d : Q → ℕ := fun j ↦ Module.finrank k (W j)
  have he := finrank_homSpace_sub_finrank_extSpace (0 : CoordRep k Q ε) C
  have hε : (fun j ↦ (Module.finrank k (Fin (ε j) → k) : ℤ)) =
      fun j ↦ (ε j : ℤ) := by simp
  rw [hε, Module.finrank_zero_of_subsingleton (R := k) (M := extSpace
    (0 : CoordRep k Q ε) C), Nat.cast_zero, sub_zero] at he
  rw [eulerWeightRight_apply]
  simp [eulerForm, ε, Pi.single_apply, Finset.sum_ite_irrel] at he
  lia

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A sincere representation detects every nonzero finite-dimensional injective by Hom.
This is the Euler argument needed to prove that the fixed map gamma is surjective. -/
theorem injective_eq_zero_of_hom_zero_of_sincere [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [DecidableEq Q] {a : Q → ℕ} {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i)
    (A : CoordRep k Q a) (C : RepSpace k Q W)
    (hH : Subsingleton (homSpace A C)) (hE : Subsingleton (extSpace A C))
    (hSimple : ∀ i, Subsingleton (extSpace (0 : CoordRep k Q (Pi.single i (1 : ℕ))) C)) :
    (fun i ↦ Module.finrank k (W i)) = 0 := by
  classical
  let _ := Fintype.ofFinite Q
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  let := hH
  let := hE
  let d : Q → ℕ := fun i ↦ Module.finrank k (W i)
  have he := finrank_homSpace_sub_finrank_extSpace A C
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  have hw : weight (eulerWeightRight d) a = 0 := by
    rw [weight_eulerWeightRight]
    exact neg_eq_zero.mpr he.symm
  have hn := eulerWeightRight_nonpos_of_injective C hSimple
  have hz : eulerWeightRight d = 0 := by
    funext i
    have hs : ∑ j, -(eulerWeightRight d j * (a j : ℤ)) = 0 := by
      simpa only [weight, Finset.sum_neg_distrib, neg_zero] using congrArg Neg.neg hw
    have ht : 0 ≤ -(eulerWeightRight d i * (a i : ℤ)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hn i) (Int.natCast_nonneg _))
    have hl := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hn j) (Int.natCast_nonneg (a j))))
      (Finset.mem_univ i)
    rw [hs] at hl
    have hp : eulerWeightRight d i * (a i : ℤ) = 0 := by lia
    have ha' : (a i : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (ha i))
    exact (mul_eq_zero.mp hp).resolve_right ha'
  apply eulerWeightRight_injective_of_acyclic hQ
  rw [hz]
  funext i
  simp [eulerWeightRight_apply]

end Quiver.RepSpace.Spanning
