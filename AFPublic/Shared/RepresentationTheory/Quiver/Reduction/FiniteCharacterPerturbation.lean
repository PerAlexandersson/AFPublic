/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteWallPerturbation
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PrimitiveGenericCharacter
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalLattice

/-! # Generic integral perturbations preserving finitely many additional signs -/

public section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q]

/-- All required finite sign constraints can be added to the primitive wall perturbation. -/
theorem exists_generic_integral_perturbation_preserving (b : Q → ℕ)
    (hb : IsPrimitiveDimension b) (σ : Q → ℤ) (hσ : weight σ b = 0)
    (T : Finset ((Q → ℤ) →+ ℤ)) :
    ∃ χ : Q → ℤ, weight χ b = 0 ∧
      (∀ d : Q → ℕ, d ≤ b → d ≠ 0 → d ≠ b → weight χ d ≠ 0) ∧
      (∀ d : Q → ℕ, d ≤ b → weight σ d < 0 → weight χ d < 0) ∧
      (∀ d : Q → ℕ, d ≤ b → weight χ d ≤ 0 → weight σ d ≤ 0) ∧
      (∀ ell ∈ T, 0 < ell σ → 0 < ell χ) := by
  classical
  obtain ⟨ν, hν, hgeneric⟩ := exists_balanced_generic_character b hb
  obtain ⟨N₀, hN₀, hbound₀⟩ := exists_uniform_weight_bound b ν
  let C := T.sup (fun ell ↦ (ell ν).natAbs)
  let N := N₀ + C + 1
  have hN : (0 : ℤ) < N := by dsimp [N]; positivity
  have hbound (d : Q → ℕ) (hd : d ≤ b) : |weight ν d| < (N : ℤ) := by
    have h := hbound₀ d hd
    have hle : N₀ ≤ N := by dsimp [N]; lia
    exact h.trans_le (by exact_mod_cast hle)
  have hell (ell : (Q → ℤ) →+ ℤ) (he : ell ∈ T) : |ell ν| < (N : ℤ) := by
    have hle : (ell ν).natAbs ≤ C :=
      Finset.le_sup (f := fun ell ↦ (ell ν).natAbs) he
    rw [← Int.natCast_natAbs]
    have hnat : (ell ν).natAbs < N := by dsimp [N]; lia
    exact_mod_cast hnat
  let χ : Q → ℤ := (N : ℤ) • σ + ν
  have hweight (d : Q → ℕ) : weight χ d = (N : ℤ) * weight σ d + weight ν d := by
    simp only [χ, weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hneg (d : Q → ℕ) (hd : d ≤ b) (h : weight σ d < 0) : weight χ d < 0 := by
    have hbnd := (abs_lt.mp (hbound d hd)).2
    have hs : weight σ d ≤ -1 := by lia
    rw [hweight]
    nlinarith
  have hpos (d : Q → ℕ) (hd : d ≤ b) (h : 0 < weight σ d) : 0 < weight χ d := by
    have hbnd := (abs_lt.mp (hbound d hd)).1
    have hs : 1 ≤ weight σ d := by lia
    rw [hweight]
    nlinarith
  refine ⟨χ, ?_, ?_, hneg, ?_, ?_⟩
  · rw [hweight, hσ, hν, mul_zero, add_zero]
  · intro d hd hd0 hdb hz
    rcases lt_trichotomy (weight σ d) 0 with hn | hzσ | hp
    · have h := hneg d hd hn
      lia
    · rw [hweight, hzσ, mul_zero, zero_add] at hz
      exact hgeneric d hd hd0 hdb hz
    · have h := hpos d hd hp
      lia
  · intro d hd hc
    by_contra hn
    have h := hpos d hd (by lia)
    lia
  · intro ell he hs
    have hbnd := (abs_lt.mp (hell ell he)).1
    have hs' : 1 ≤ ell σ := by lia
    change 0 < ell ((N : ℤ) • σ + ν)
    rw [map_add, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id]
    nlinarith

end Quiver.RepSpace.Reduction
