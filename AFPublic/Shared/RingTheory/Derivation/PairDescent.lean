/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.FixedScalars
public import Mathlib.LinearAlgebra.Span.Basic
import AFPublic.Shared.FieldTheory.OrbitRows
import AFPublic.Shared.FieldTheory.ScalarExpansion
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.ByContra

/-! # Descending a pair constrained by multiplication -/

public section

namespace Submodule

/-- A multiplier and its product that both lie in an extended span have a pair of
coefficients in the original subspace with the same multiplication relation. -/
theorem pair_descent {T K F : Type} [Field T] [CharZero T] [Field K] [IsAlgClosed K]
    [Field F] [Algebra T K] [Algebra T F] [Algebra K F] [IsScalarTower T K F]
    (V : Submodule T F) (J : Submodule K F) (x : F)
    (h : ∀ σ : K ≃ₐ[T] K, ∃ τ : F ≃+* F,
      (∀ a, τ (algebraMap K F a) = algebraMap K F (σ a)) ∧
        (∀ v ∈ V, τ v = v) ∧ τ x = x)
    (a : F) (ha : a ∈ Submodule.span K (V : Set F))
    (hb : a * x ∈ Submodule.span K (V : Set F)) (hj : a ∉ J) :
    ∃ d ∈ V, d ∉ J ∧ d * x ∈ V := by
  have hpair : (a, a * x) ∈ Submodule.span K (V.prod V : Set (F × F)) := by
    change (a, a * x) ∈ Submodule.span K ((V : Set F) ×ˢ (V : Set F))
    rw [Submodule.span_prod_eq K (s := (V : Set F)) (t := (V : Set F)) V.zero_mem V.zero_mem]
    exact ⟨ha, hb⟩
  obtain ⟨I, _, c, v, hc, hv, hsum⟩ := Submodule.scalar_expansion (V.prod V) hpair
  have hfst : ∑ i, c i • (v i).1 = a := by
    simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hsum
  have hsnd : ∑ i, c i • (v i).2 = a * x := by
    simpa only [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hsum
  let P := (LinearMap.mulRight K x).graph
  have horbit (σ : K ≃ₐ[T] K) : (∑ i, σ (c i) • v i) ∈ P := by
    obtain ⟨τ, hτ, hV, hfix⟩ := h σ
    have hsmul (b : K) (z : F) (hz : z ∈ V) : τ (b • z) = σ b • z := by
      simp only [Algebra.smul_def, map_mul, hτ, hV z hz]
    have hf : (∑ i, σ (c i) • (v i).1) = τ a := by
      rw [← hfst, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hsmul _ _ (hv i).1).symm
    have hg : (∑ i, σ (c i) • (v i).2) = τ (a * x) := by
      rw [← hsnd, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hsmul _ _ (hv i).2).symm
    change (∑ i, σ (c i) • v i).2 = (∑ i, σ (c i) • v i).1 * x
    rw [Prod.snd_sum, Prod.fst_sum]
    simp only [Prod.smul_snd, Prod.smul_fst, hf, hg, map_mul, hfix]
  have hnot : ∃ i, (v i).1 ∉ J := by
    by_contra! hj'
    apply hj
    rw [← hfst]
    exact J.sum_mem fun i _ ↦ J.smul_mem _ (hj' i)
  obtain ⟨i, hi⟩ := hnot
  have hvi : (v i).2 = (v i).1 * x :=
    hc.mem_of_orbit_rows (IsAlgClosed.fixed_scalars (k := T)) P v horbit i
  exact ⟨(v i).1, (hv i).1, hi, hvi ▸ (hv i).2⟩

end Submodule
