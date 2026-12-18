/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Algebraically independent points in a nonempty polynomial open set -/

public section

namespace MvPolynomial

/-- Translates of an algebraically independent tuple over an infinite base field meet
every nonempty polynomial open set. -/
theorem Generically.exists_independent {L k σ : Type} [Field L] [Infinite L]
    [Field k] [Algebra L k] {P : (σ → k) → Prop} (hp : Generically k P)
    {x : σ → k} (hx : AlgebraicIndependent L x) : ∃ y, AlgebraicIndependent L y ∧ P y := by
  obtain ⟨f, hf, hP⟩ := hp
  have hex : ∃ z : σ → L, eval (fun i ↦ x i + algebraMap L k (z i)) f ≠ 0 := by
    by_contra! h
    apply hf
    apply MvPolynomial.funext_set (fun i ↦ Set.range fun c : L ↦ x i + algebraMap L k c)
    · intro i
      exact Set.infinite_range_of_injective fun c d hcd ↦
        (algebraMap L k).injective (add_left_cancel hcd)
    · intro y hy
      choose z hz using fun i ↦ hy i (Set.mem_univ _)
      have hzy : (fun i ↦ x i + algebraMap L k (z i)) = y := _root_.funext hz
      rw [← hzy, map_zero]
      exact h z
  obtain ⟨z, hz⟩ := hex
  refine ⟨fun i ↦ x i + algebraMap L k (z i), ?_, hP _ hz⟩
  let T : MvPolynomial σ L →ₐ[L] MvPolynomial σ L := aeval fun i ↦ X i + C (z i)
  let S : MvPolynomial σ L →ₐ[L] MvPolynomial σ L := aeval fun i ↦ X i - C (z i)
  have hST : S.comp T = AlgHom.id L _ := by
    ext i
    simp [S, T, algebraMap_eq]
  have hT : Function.Injective T :=
    (show Function.LeftInverse S T from fun p ↦ DFunLike.congr_fun hST p).injective
  have heval : (aeval x : MvPolynomial σ L →ₐ[L] k).comp T =
      aeval (fun i ↦ x i + algebraMap L k (z i)) := by
    ext i
    simp [T]
  rw [algebraicIndependent_iff_injective_aeval, ← heval]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp hT

end MvPolynomial
