/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module

/-! # Saturated submodules of finite modules over valuation rings -/

public section

namespace Submodule

/-- A saturated submodule of a finite module over a valuation ring is finitely generated.
Its quotient is finite and torsion-free, hence free, so the submodule splits off. -/
theorem fg_of_saturated_valuation {R M : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M)
    (hs : ∀ (a : R), a ≠ 0 → ∀ x : M, a • x ∈ N → x ∈ N) : N.FG := by
  classical
  have ht : Module.IsTorsionFree R (M ⧸ N) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr ?_
    intro a y hy
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    right
    have hz : N.mkQ (a • x) = 0 := (N.mkQ.map_smul a x).trans hy
    have hmem : a • x ∈ N := by
      rwa [← N.ker_mkQ, LinearMap.mem_ker]
    have hx := hs a ha x hmem
    rwa [← LinearMap.mem_ker, N.ker_mkQ]
  let : Module.Flat R (M ⧸ N) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp ht)
  let : Module.Free R (M ⧸ N) := Module.free_of_flat_of_isLocalRing
  obtain ⟨s, hsection⟩ := N.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  have hsplit (y : M ⧸ N) : N.mkQ (s y) = y := LinearMap.congr_fun hsection y
  let p : M →ₗ[R] M := LinearMap.id - s.comp N.mkQ
  have hp : LinearMap.range p = N := by
    rw [← N.ker_mkQ]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      change N.mkQ (y - s (N.mkQ y)) = 0
      rw [map_sub, hsplit, sub_self]
    · intro hx
      refine ⟨x, ?_⟩
      change x - s (N.mkQ x) = x
      rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  rw [← hp]
  exact Module.Finite.iff_fg.mp inferInstance

end Submodule
