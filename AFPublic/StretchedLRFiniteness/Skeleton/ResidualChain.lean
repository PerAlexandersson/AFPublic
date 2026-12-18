/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ResidualSeparation
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeIrreducible
import AFPublic.StretchedLRFiniteness.Skeleton.ResidualStep
import AFPublic.StretchedLRFiniteness.Skeleton.MixedExistence
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Common images down to circle one

Starting at a positive pair, we can remove the rank of any mixed component
of the joint determinant. Both the ambient and residual Euler pairings vanish.
A separating pairing bounds the number of such steps by the original circle
coefficient minus one, even when the intermediate pairs are no longer reduced.
-/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {s t b u w : Q.Vertex → ℕ} {n : ℕ}

/-- The two evaluation bases give a separating pairing of dimension the circle
coefficient, including for dimension vectors with zero entries. -/
theorem separation_of_positive (hp : IsPositivePair s t) :
    Nonempty (Separation ℂ s t (Fin (circ ℂ s t) → ℂ)) := by
  let τ := positivePairIndexing hp
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, _⟩ := factorFixedDimensionSpanningInput_of_globalSpanning hDW Q
  obtain ⟨B, D, he⟩ := exists_evaluation_bases (determinantPolynomial τ)
    ((sourceEvaluationSpan_determinantPolynomial τ).trans (hl s t τ).symm) rfl
  let V := Fin (circ ℂ s t) → ℂ
  let L (x : RepVar s → ℂ) : V := fun i ↦ eval x (B i).val
  let R (y : RepVar t → ℂ) : V →ₗ[ℂ] ℂ :=
    ∑ i, eval y (D i).val • LinearMap.proj i
  have heval (x : RepVar s → ℂ) (y : RepVar t → ℂ) :
      R y (L x) = eval (Sum.elim x y) (determinantPolynomial τ) := by
    rw [he, map_sum]
    simp only [R, L, LinearMap.sum_apply,
      map_mul, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨fun x ↦ {L x}, fun y ↦ {R y}, ?_, ?_⟩
  · have hg : Generically ℂ fun z ↦ eval z (determinantPolynomial τ) ≠ 0 :=
      ⟨_, determinantPolynomial_ne_zero_of_positive τ hp, fun _ h ↦ h⟩
    exact hg.sum_elim.mono fun x hx ↦ hx.mono fun y hy ↦
      ⟨_, rfl, _, rfl, by rwa [heval]⟩
  · intro x y l hl r hr h
    change l = L x at hl
    change r = R y at hr
    rw [hl, hr, heval] at h
    apply (schofieldDet_ne_zero_iff τ _ _).mp
    have hc : coords ((arrowCoords s s ℂ).symm x) ((arrowCoords t t ℂ).symm y) =
        Sum.elim x y := by
      change pairCoordsEquiv s t ℂ ((pairCoordsEquiv s t ℂ).symm (Sum.elim x y)) = _
      exact LinearEquiv.apply_symm_apply _ _
    rw [← hc, determinantPolynomial, eval_map] at h
    erw [schofieldDet_eq_aeval]
    exact h

/-- The bound applies to every sequence, regardless of component choices. -/
theorem residualChain_length_lt_circ (hp : IsPositivePair s t)
    (h : ResidualChain ℂ u w s t n) : n < circ ℂ s t := by
  obtain ⟨S⟩ := separation_of_positive hp
  simpa using h.length_lt S

private theorem residual_cons (hp : IsPositivePair s t)
    (hs : b ≤ s) (ht : b ≤ t) (hb : b ≠ 0)
    (h₁ : genericExt (s - b) b ℂ = 0) (h₂ : genericExt b (t - b) ℂ = 0)
    (hr : IsPositivePair (s - b) (t - b))
    (H : ResidualChain ℂ u w (s - b) (t - b) n) : ResidualChain ℂ u w s t (n + 1) := by
  have ha : s - b + b = s := funext fun i ↦ Nat.sub_add_cancel (hs i)
  have hc : b + (t - b) = t := funext fun i ↦ Nat.add_sub_of_le (ht i)
  have hs' : eulerForm Q.Vertex (fun i ↦ ((s - b + b) i : ℤ))
      (fun i ↦ ((b + (t - b)) i : ℤ)) = 0 := by rw [ha, hc]; exact hp.1
  simpa only [ha, hc] using ResidualChain.cons hb h₁ h₂ hs' hr.1 H

private theorem residual_circ_pos (hp : IsPositivePair s t) : 0 < circ ℂ s t :=
  residualChain_length_lt_circ hp .nil

/-- Coefficient one is exactly the stopping condition. If the coefficient is
larger, the joint determinant has a mixed prime, whose rank gives a step. -/
theorem circ_eq_one_iff_no_residual_step (hp : IsPositivePair s t) :
    circ ℂ s t = 1 ↔ ¬ ∃ u w, IsPositivePair u w ∧ ResidualChain ℂ u w s t 1 := by
  constructor
  · rintro he ⟨_, _, _, h⟩
    exact (lt_irrefl 1) (by simpa only [he] using residualChain_length_lt_circ hp h)
  · intro hn
    by_contra he
    have hk : 1 < circ ℂ s t := by have := residual_circ_pos hp; lia
    let τ := positivePairIndexing hp
    obtain ⟨_, hf, hm, hd⟩ := exists_mixed_of_one_lt_circ τ hp hk
    obtain ⟨b, hs, ht, hb, h₁, h₂, hc, _⟩ := mixed_component_rank τ hp hf hm hd
    have hr := residual_positive_of_rank_closure hp hs ht hb h₁ h₂ hf hc
    exact hn ⟨_, _, hr, residual_cons hp hs ht hb h₁ h₂ hr .nil⟩

private theorem terminal_of_length_bound (N : ℕ) (hp : IsPositivePair s t)
    (hN : ∀ {u w : Q.Vertex → ℕ} {n}, ResidualChain ℂ u w s t n → n < N) :
    ∃ u w n, ResidualChain ℂ u w s t n ∧ IsPositivePair u w ∧ circ ℂ u w = 1 := by
  induction N generalizing s t with
  | zero => exact (Nat.not_lt_zero 0 (hN .nil)).elim
  | succ N ih =>
    by_cases h : circ ℂ s t = 1
    · exact ⟨s, t, 0, .nil, hp, h⟩
    have hk : 1 < circ ℂ s t := by have := residual_circ_pos hp; lia
    let τ := positivePairIndexing hp
    obtain ⟨_, hf, hm, hd⟩ := exists_mixed_of_one_lt_circ τ hp hk
    obtain ⟨b, hs, ht, hb, h₁, h₂, hc, _⟩ := mixed_component_rank τ hp hf hm hd
    have hr := residual_positive_of_rank_closure hp hs ht hb h₁ h₂ hf hc
    obtain ⟨u, w, n, H, hu, he⟩ := ih hr fun H ↦
      Nat.lt_of_succ_lt_succ (hN (residual_cons hp hs ht hb h₁ h₂ hr H))
    exact ⟨u, w, n + 1, residual_cons hp hs ht hb h₁ h₂ hr H, hu, he⟩

/-- Every positive pair reaches a positive pair of coefficient one in fewer
steps than the initial coefficient. -/
theorem exists_residualChain_to_one (hp : IsPositivePair s t) :
    ∃ u w n, ResidualChain ℂ u w s t n ∧ IsPositivePair u w ∧ circ ℂ u w = 1 ∧
      n < circ ℂ s t := by
  obtain ⟨u, w, n, H, hu, he⟩ := terminal_of_length_bound (circ ℂ s t) hp
    (fun h ↦ residualChain_length_lt_circ hp h)
  exact ⟨u, w, n, H, hu, he, residualChain_length_lt_circ hp H⟩

end StretchedLRFiniteness.Skeleton
