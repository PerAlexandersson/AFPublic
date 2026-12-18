/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveGenericCharacter
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalOpen
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Connectivity
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice

/-!
# Integral finite-wall perturbation

## Main declarations

* `exists_uniform_weight_bound`: one integral bound for all bounded subdimensions.
* `exists_generic_integral_perturbation`: the actual balanced generic character.
* `exists_generic_character_stability_sandwich`: Euler-stable points remain stable and
  perturbed-semistable points remain Euler-semistable.

Source: companion revision 6b849680, `sec:models`, generic perturbation preceding
`models-proposition-1`. The character is N psi + nu with an explicitly bounded positive N.
The presenting character and the Euler character remain distinct.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q]

/-- There are finitely many bounded natural subdimensions, so their weights are uniformly
bounded by one positive integer. No restriction to actual subobjects is made. -/
theorem exists_uniform_weight_bound (b : Q → ℕ) (ν : Q → ℤ) :
    ∃ N : ℕ, 0 < N ∧ ∀ d : Q → ℕ, d ≤ b → |weight ν d| < (N : ℤ) := by
  classical
  let C := Finset.univ.sup (fun x : ∀ i, Fin (b i + 1) ↦
    (weight ν (fun i ↦ (x i).val)).natAbs)
  refine ⟨C + 1, Nat.succ_pos _, fun d hd ↦ ?_⟩
  let x : ∀ i, Fin (b i + 1) := fun i ↦ ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  have h : (weight ν d).natAbs ≤ C :=
    Finset.le_sup (f := fun x : ∀ i, Fin (b i + 1) ↦
      (weight ν (fun i ↦ (x i).val)).natAbs) (Finset.mem_univ x)
  rw [← Int.natCast_natAbs (weight ν d)]
  exact_mod_cast Nat.lt_succ_of_le h

/-- Construct a balanced generic integral perturbation with both required sign controls. -/
theorem exists_generic_integral_perturbation (b : Q → ℕ) (hb : IsPrimitiveDimension b)
    (ψ : Q → ℤ) (hψ : weight ψ b = 0) :
    ∃ χ : Q → ℤ, weight χ b = 0 ∧
      (∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0) ∧
      (∀ d : Q → ℕ, d ≤ b → weight ψ d < 0 → weight χ d < 0) ∧
      (∀ d : Q → ℕ, d ≤ b → weight χ d ≤ 0 → weight ψ d ≤ 0) := by
  obtain ⟨ν, hν, hgeneric⟩ := exists_balanced_generic_character b hb
  obtain ⟨N, hN, hbound⟩ := exists_uniform_weight_bound b ν
  let χ : Q → ℤ := (N : ℤ) • ψ + ν
  have hweight (d : Q → ℕ) : weight χ d = (N : ℤ) * weight ψ d + weight ν d := by
    simp only [χ, weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hneg (d : Q → ℕ) (hd : d ≤ b) (h : weight ψ d < 0) : weight χ d < 0 := by
    have hbnd := (abs_lt.mp (hbound d hd)).2
    have hψd : weight ψ d ≤ -1 := by lia
    rw [hweight]
    nlinarith
  have hpos (d : Q → ℕ) (hd : d ≤ b) (h : 0 < weight ψ d) : 0 < weight χ d := by
    have hbnd := (abs_lt.mp (hbound d hd)).1
    have hψd : 1 ≤ weight ψ d := by lia
    rw [hweight]
    nlinarith
  refine ⟨χ, ?_, ?_, hneg, ?_⟩
  · rw [hweight, hψ, hν, mul_zero, add_zero]
  · intro d hd hd0 hdb hz
    rcases lt_trichotomy (weight ψ d) 0 with hn | hzψ | hp
    · have h := hneg d hd hn
      lia
    · rw [hweight, hzψ, mul_zero, zero_add] at hz
      exact hgeneric d hd hd0 hdb hz
    · have h := hpos d hd hp
      lia
  · intro d hd hχ
    by_contra h
    have h' : 0 < weight ψ d := by lia
    have h'' := hpos d hd h'
    lia

variable {k : Type} [Field k] [Quiver.{0} Q]

/-- Genericity on all proper subdimensions makes the stable and semistable loci equal.
This is the numerical assertion; no quotient scheme is needed for it. -/
theorem stable_iff_semistable_of_generic_character {b : Q → ℕ} (hb : b ≠ 0)
    (χ : Q → ℤ) (hχ : weight χ b = 0)
    (hgeneric : ∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0)
    (B : CoordRep k Q b) : IsDimensionStable χ B ↔ IsSemistable χ B := by
  constructor
  · exact IsDimensionStable.isSemistable
  · intro hB
    refine ⟨hb, hχ, fun d hd0 hdb ⟨K, hK⟩ ↦ ?_⟩
    have hle : d ≤ b := by
      intro i
      rw [← hK i]
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        Submodule.finrank_le (K.carrier i)
    have hdim : (fun i ↦ Module.finrank k (K.carrier i)) = d := funext hK
    exact lt_of_le_of_ne (hdim ▸ hB K) (hgeneric d hle hd0 hdb)

/-- Actual stability and semistability of every representation satisfy the perturbation
sandwich. This does not assert that every perturbed-stable point is Euler-stable. -/
theorem exists_generic_character_stability_sandwich (b : Q → ℕ)
    (hb : IsPrimitiveDimension b) (ψ : Q → ℤ) (hψ : weight ψ b = 0) :
    ∃ χ : Q → ℤ, weight χ b = 0 ∧
      (∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0) ∧
      (∀ B : CoordRep k Q b, IsDimensionStable ψ B → IsDimensionStable χ B) ∧
      (∀ B : CoordRep k Q b, IsSemistable χ B → IsSemistable ψ B) := by
  obtain ⟨χ, hχ, hgeneric, hneg, hnonpos⟩ := exists_generic_integral_perturbation b hb ψ hψ
  have hdim (B : CoordRep k Q b) (K : Subrep B) (i : Q) :
      Module.finrank k (K.carrier i) ≤ b i := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le (K.carrier i)
  refine ⟨χ, hχ, hgeneric, ?_, ?_⟩
  · refine fun B hB ↦ ⟨hB.1, hχ, fun d hd0 hdb ⟨K, hK⟩ ↦ ?_⟩
    have hle : d ≤ b := by intro i; rw [← hK i]; exact hdim B K i
    exact hneg d hle (hB.2.2 d hd0 hdb ⟨K, hK⟩)
  · exact fun B hB K ↦ hnonpos _ (hdim B K) (hB K)

end Quiver.RepSpace.Reduction
