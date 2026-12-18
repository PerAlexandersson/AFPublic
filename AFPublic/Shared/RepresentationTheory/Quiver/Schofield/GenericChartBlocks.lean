/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Rename
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation

/-!
# Generic diagonal blocks in the Schofield chart

Vanishing generic Ext makes the chart dominant. A generic condition on the
ambient representation can then be imposed with independently general
subrepresentation and quotient blocks.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {k : Type} [Field k]

/-- A generic condition on pairs holds over a generic first coordinate on a generic fiber. -/
theorem generically_sum_left {σ τ : Type} {P : (σ ⊕ τ → k) → Prop}
    (h : Generically k P) :
    Generically k fun x : σ → k ↦ Generically k fun y : τ → k ↦ P (Sum.elim x y) :=
  h.sum_elim

private theorem generically_chart_blocks_pair {Q : Type} [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Finite (i ⟶ j)] [CharZero k] [IsAlgClosed k] {a b : Q → ℕ}
    (he : genericExt a b k = 0) {P : (RepVar (a + b) → k) → Prop} (hp : Generically k P) :
    Generically k fun u : RepVar b ⊕ RepVar a → k ↦
      ∃ z : ChartVar a b → k, (∀ t, z (.inr (.inl t)) = u (.inr t)) ∧
        (∀ t, z (.inr (.inr (.inl t))) = u (.inl t)) ∧ P (chartMap z) := by
  obtain ⟨p, hp0, hp⟩ := hp
  have hind := algebraicIndependent_chartPoly_of_generalSubrep a b k
    (generalSubrep_of_genericExt_eq_zero a b k he)
  let q := aeval (chartPoly a b k) p
  have hq : q ≠ 0 := fun h ↦ hp0 (hind.eq_zero_of_aeval_eq_zero p h)
  have eval_q (z : ChartVar a b → k) : eval z q = eval (chartMap z) p := by
    simpa only [aeval_eq_eval, eval_chartPoly, q] using
      comp_aeval_apply (chartPoly a b k) (aeval z) p
  obtain ⟨z₀, hz₀⟩ := (show Generically k fun z ↦ eval z q ≠ 0 from
    ⟨q, hq, fun _ h ↦ h⟩).exists_point
  -- Fix the graph and extension coordinates at a point where the pullback is nonzero.
  let specialize : ChartVar a b → MvPolynomial (RepVar b ⊕ RepVar a) k
    | .inl t => C (z₀ (.inl t))
    | .inr (.inl t) => X (.inr t)
    | .inr (.inr (.inl t)) => X (.inl t)
    | .inr (.inr (.inr t)) => C (z₀ (.inr (.inr (.inr t))))
  let r := aeval specialize q
  let chartPoint (u : RepVar b ⊕ RepVar a → k) (t : ChartVar a b) := eval u (specialize t)
  have eval_r (u : RepVar b ⊕ RepVar a → k) : eval u r = eval (chartPoint u) q := by
    simpa only [aeval_eq_eval, r, chartPoint] using comp_aeval_apply specialize (aeval u) q
  let u₀ : RepVar b ⊕ RepVar a → k :=
    Sum.elim (fun t ↦ z₀ (.inr (.inr (.inl t)))) (fun t ↦ z₀ (.inr (.inl t)))
  have hpoint : chartPoint u₀ = z₀ := by
    funext t
    rcases t with t | (t | (t | t)) <;> simp [chartPoint, specialize, u₀]
  have hr : r ≠ 0 := by
    intro h
    apply hz₀
    rw [← hpoint, ← eval_r, h, map_zero]
  refine ⟨r, hr, fun u hu ↦ ⟨chartPoint u, ?_, ?_, hp _ (by rwa [← eval_q, ← eval_r])⟩⟩
  · intro t
    simp [chartPoint, specialize]
  · intro t
    simp [chartPoint, specialize]

/-- Over a general quotient block and a general subrepresentation block, the chart realizes
a generic condition on the total representation. -/
theorem generically_chart_blocks {Q : Type} [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Finite (i ⟶ j)] [CharZero k] [IsAlgClosed k] {a b : Q → ℕ}
    (he : genericExt a b k = 0) {P : (RepVar (a + b) → k) → Prop} (hp : Generically k P) :
    Generically k fun y : RepVar b → k ↦ Generically k fun x : RepVar a → k ↦
      ∃ z : ChartVar a b → k, (∀ t, z (.inr (.inl t)) = x t) ∧
        (∀ t, z (.inr (.inr (.inl t))) = y t) ∧ P (chartMap z) :=
  generically_sum_left (generically_chart_blocks_pair he hp)

/-- The chart can also realize a generic condition with the subrepresentation block chosen
first and the quotient block chosen second. -/
theorem generically_chart_blocks_left {Q : Type} [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Finite (i ⟶ j)] [CharZero k] [IsAlgClosed k] {a b : Q → ℕ}
    (he : genericExt a b k = 0) {P : (RepVar (a + b) → k) → Prop} (hp : Generically k P) :
    Generically k fun x : RepVar a → k ↦ Generically k fun y : RepVar b → k ↦
      ∃ z : ChartVar a b → k, (∀ t, z (.inr (.inl t)) = x t) ∧
        (∀ t, z (.inr (.inr (.inl t))) = y t) ∧ P (chartMap z) := by
  obtain ⟨r, hr, hP⟩ := generically_chart_blocks_pair he hp
  have hswap : Generically k fun u : RepVar a ⊕ RepVar b → k ↦
      ∃ z : ChartVar a b → k, (∀ t, z (.inr (.inl t)) = u (.inl t)) ∧
        (∀ t, z (.inr (.inr (.inl t))) = u (.inr t)) ∧ P (chartMap z) := by
    refine ⟨rename Sum.swap r, ?_, fun u hu ↦ hP (u ∘ Sum.swap) ?_⟩
    · exact (rename_eq_zero_iff_of_injective r Sum.swap_leftInverse.injective).not.mpr hr
    · simpa only [eval_rename] using hu
  exact generically_sum_left hswap

end Quiver.RepSpace
