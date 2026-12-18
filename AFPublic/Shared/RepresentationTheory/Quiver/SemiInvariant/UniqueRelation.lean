/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import AFPublic.Shared.RingTheory.MvPolynomial.SeparatedDerivatives

/-!
# Divisibility among semi-invariants of one weight

A semi-invariant with a nonzero leading basis coefficient cannot divide a nonzero combination
of the tail basis elements, even after extending the coefficient field. The quotient has
weight zero, so the acyclic quiver forces it to be constant.
-/

public section

namespace Quiver.RepSpace

variable {Q : Type*} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a : Q → ℕ} {θ : Q → ℤ} {h : Q → ℕ}
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Infinite k] {n : ℕ}

/-- Divisibility by a section with a nonzero coefficient at index zero forces every
coefficient of a section in the span of the tail to vanish. -/
theorem eq_zero_of_dvd_semiInvariant_tail (hQ : IsAcyclicBy h)
    (B : Module.Basis (Fin (n + 1)) k (semiInvariants k a θ))
    (w : Fin (n + 1) → K) (hw : w 0 ≠ 0) (c : Fin n → K)
    (hd : (∑ i, w i • MvPolynomial.map (algebraMap k K) (B i).val) ∣
      (∑ i, c i • MvPolynomial.map (algebraMap k K) (B i.succ).val)) : ∀ i, c i = 0 := by
  let : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  let V := semiInvariants k a θ
  let b₀ (i : Fin (n + 1)) := (B i).val
  let b (i : Fin (n + 1)) := MvPolynomial.map (algebraMap k K) (b₀ i)
  have hbi₀ : LinearIndependent k b₀ :=
    B.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hbi : LinearIndependent K b := MvPolynomial.linearIndependent_map_algebraMap b₀ hbi₀
  have hb (i : Fin (n + 1)) : b i ∈ semiInvariants K a θ :=
    Spanning.map_mem_semiInvariants (B i).property
  let f := ∑ i, w i • b i
  let g := ∑ i, c i • b i.succ
  have hf : f ∈ semiInvariants K a θ := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (hb i)
  have hg : g ∈ semiInvariants K a θ := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (hb i.succ)
  have hf₀ : f ≠ 0 := fun hzero ↦ hw (Fintype.linearIndependent_iff.mp hbi w hzero 0)
  obtain ⟨p, hp⟩ := hd
  change g = f * p at hp
  have hfp : f * p ∈ semiInvariants K a (θ + 0) := by
    rwa [add_zero, ← hp]
  have hpm := semiInvariants_of_mul_mem hf hf₀ hfp
  change p ∈ (semiInvariants K a 0 : Set _) at hpm
  rw [semiInvariants_zero_eq_range_C hQ] at hpm
  obtain ⟨z, hz⟩ := hpm
  have hg' : g = z • f := by rw [hp, ← hz, mul_comm, MvPolynomial.C_mul']
  let c' : Fin (n + 1) → K := Fin.cons 0 c
  have hc : (∑ i, c' i • b i) = g := by
    rw [Fin.sum_univ_succ]
    simp only [c', Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add, g]
  have hrel : (∑ i, (c' i - z * w i) • b i) = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc]
    change g - z • f = 0
    rw [hg', sub_self]
  have hzero := Fintype.linearIndependent_iff.mp hbi _ hrel
  have hz₀ : z = 0 := by
    have hhead := hzero 0
    simp only [c', Fin.cons_zero, zero_sub, neg_eq_zero] at hhead
    exact (mul_eq_zero.mp hhead).resolve_right hw
  intro i
  simpa only [c', Fin.cons_succ, hz₀, zero_mul, sub_zero] using hzero i.succ

end Quiver.RepSpace
