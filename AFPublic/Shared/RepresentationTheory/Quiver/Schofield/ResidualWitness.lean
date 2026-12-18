/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidualSeparation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Rename
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartResidual

/-!
# Witnesses with a prescribed residual step

A common-image step allows a nonzero morphism while imposing independent generic
conditions on the two ambient representations. The quotient chart on the source
and the subrepresentation chart on the target share a general middle block.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {k : Type} [Field k]

/-- A generic condition on pairs is generic in the first variable over a generic choice of
the second variable. -/
theorem generically_sum_swap {σ τ : Type} {P : (σ ⊕ τ → k) → Prop}
    (hp : Generically k P) :
    Generically k fun y : τ → k ↦ Generically k fun x : σ → k ↦ P (Sum.elim x y) := by
  obtain ⟨f, hf, hP⟩ := hp
  have hs : Generically k (fun u : τ ⊕ σ → k ↦ P (u ∘ Sum.swap)) := by
    refine ⟨rename Sum.swap f, ?_, fun u hu ↦ hP _ ?_⟩
    · exact (rename_eq_zero_iff_of_injective f Sum.swap_leftInverse.injective).not.mpr hf
    · simpa only [eval_rename] using hu
  simpa only [Sum.elim_swap] using hs.sum_elim

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [CharZero k] [IsAlgClosed k] {a c u w : Q → ℕ}

/-- A residual step has a nonzero Hom witness satisfying generic conditions on each side. -/
theorem exists_residual_witness (h : ResidualChain k u w a c 1)
    {P : (RepVar a → k) → Prop} {R : (RepVar c → k) → Prop}
    (hp : Generically k P) (hr : Generically k R) :
    ∃ x y, P x ∧ R y ∧
      homSpace ((arrowCoords a a k).symm x) ((arrowCoords c c k).symm y) ≠ ⊥ := by
  cases h with
  | cons hb hab hbc _ _ _ =>
    obtain ⟨_, hm, hm'⟩ :=
      ((generically_chart_blocks hab hp).and (generically_chart_blocks_left hbc hr)).exists_point
    obtain ⟨_, x, _, hxB, hx⟩ := hm.exists_point
    obtain ⟨_, y, hyA, _, hy⟩ := hm'.exists_point
    exact ⟨chartMap x, chartMap y, hx, hy,
      hom_ne_bot_of_shared_chart hb x y (fun t ↦ (hxB t).trans (hyA t).symm)⟩

end Quiver.RepSpace
