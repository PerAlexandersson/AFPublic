/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel

/-! # A common integral denominator for conjugates -/

public section

namespace Subalgebra

/-- Every integral element admits a denominator whose conjugates and whose
product with the element's conjugates are all integral. -/
theorem exists_conjugate_denominator {k L M : Type} [Field k] [Infinite k] [Field L]
    [Field M] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M]
    [Algebra.IsAlgebraic L M] (V : Subalgebra k M) (hv : ∀ x : M, x ∈ V ∨ x⁻¹ ∈ V)
    (x : M) (hx : x ∈ V) :
    ∃ s : M, s ≠ 0 ∧ s⁻¹ ∈ V ∧
      ∀ τ : M ≃ₐ[L] M, τ s ∈ V ∧ τ (s * x) ∈ V := by
  classical
  let W := ValuationSubring.ofSubring V.toSubring hv
  have hbase (c : k) (hc : c ≠ 0) : algebraMap k M c ∉ W.nonunits := by
    intro h
    rcases W.mem_nonunits_iff_or.mp h with hz | hn
    · exact hc ((algebraMap k M).injective (hz.trans (map_zero _).symm))
    · apply hn
      rw [← map_inv₀]
      exact V.algebraMap_mem _
  let badAt (y : M) : Set k := {a | algebraMap k M a + y ∈ W.nonunits}
  have hbadAt (y : M) : (badAt y).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hab
    apply hbase (a - b) (sub_ne_zero.mpr hab)
    have he : algebraMap k M (a - b) =
        (algebraMap k M a + y) - (algebraMap k M b + y) := by
      rw [map_sub]
      abel
    rw [he]
    exact W.nonunits.sub_mem ha hb
  let p := (minpoly L x).map (algebraMap L M)
  let Z : Set M := {y | p.IsRoot y}
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap L M).injective).mpr
    (minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (R := L) x).isIntegral)
  have hroot (τ : M ≃ₐ[L] M) : τ x ∈ Z := by
    change p.eval (τ x) = 0
    unfold p
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let bad : Set k := ⋃ y ∈ Z, badAt y
  have hbad : bad.Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).biUnion fun y _ ↦ hbadAt y
  obtain ⟨a, ha⟩ := hbad.exists_notMem
  let b := algebraMap k M a
  have hgood (τ : M ≃ₐ[L] M) : b + τ x ∉ W.nonunits := fun h ↦
    ha (Set.mem_iUnion.mpr ⟨τ x, Set.mem_iUnion.mpr ⟨hroot τ, h⟩⟩)
  have hinv (u : M) (hu : u ∉ W.nonunits) : u⁻¹ ∈ V := by
    by_contra h
    exact hu (W.mem_nonunits_iff_or.mpr (Or.inr h))
  have hn : b + x ≠ 0 := by
    intro h
    apply hgood (AlgEquiv.refl : M ≃ₐ[L] M)
    change b + x ∈ W.nonunits
    rw [h]
    exact W.nonunits.zero_mem
  refine ⟨(b + x)⁻¹, inv_ne_zero hn, ?_, ?_⟩
  · rw [inv_inv]
    exact V.add_mem (V.algebraMap_mem a) hx
  · intro τ
    have hτ : τ b = b := by
      change τ (algebraMap k M a) = algebraMap k M a
      rw [IsScalarTower.algebraMap_apply k L M, τ.commutes]
    rw [map_mul, map_inv₀, map_add, hτ]
    let y := τ x
    change (b + y)⁻¹ ∈ V ∧ (b + y)⁻¹ * y ∈ V
    by_cases hy : y ∈ V
    · have h := hinv _ (hgood τ)
      exact ⟨h, V.mul_mem h hy⟩
    · have hy' := (hv y).resolve_left hy
      have hy₀ : y ≠ 0 := fun h ↦ hy (h.symm ▸ V.zero_mem)
      have hs : b * y⁻¹ ∈ W.nonunits := by
        apply W.mem_nonunits_iff_or.mpr
        by_cases ha₀ : a = 0
        · left
          simp [b, ha₀]
        · right
          intro h
          change (b * y⁻¹)⁻¹ ∈ V at h
          rw [mul_inv_rev, inv_inv] at h
          have hb₀ : b ≠ 0 := (map_ne_zero_iff _ (algebraMap k M).injective).mpr ha₀
          have hmem : (y * b⁻¹) * b ∈ V := V.mul_mem h (V.algebraMap_mem a)
          rw [mul_assoc, inv_mul_cancel₀ hb₀, mul_one] at hmem
          exact hy hmem
      have hsum : 1 + b * y⁻¹ ∉ W.nonunits := by
        intro h
        have hone : (1 : M) ∈ W.nonunits := by
          simpa only [add_sub_cancel_right] using W.nonunits.sub_mem h hs
        exact hbase 1 one_ne_zero (by rwa [map_one])
      have h := hinv _ hsum
      have hfactor : b + y = (1 + b * y⁻¹) * y := by
        rw [add_mul, one_mul, mul_assoc b, inv_mul_cancel₀ hy₀, mul_one, add_comm]
      rw [hfactor, mul_inv_rev]
      refine ⟨V.mul_mem hy' h, ?_⟩
      rw [mul_right_comm, inv_mul_cancel₀ hy₀, one_mul]
      exact h

end Subalgebra
