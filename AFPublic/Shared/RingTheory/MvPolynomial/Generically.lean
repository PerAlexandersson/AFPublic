/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson, Claude Sonnet 5.5
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic

/-! # Generic properties on affine space -/

/-- `P` holds on the nonvanishing locus of a nonzero polynomial. -/
@[expose] public def MvPolynomial.Generically {σ : Type*} (K : Type*) [Field K]
    (P : (σ → K) → Prop) : Prop :=
  ∃ f : MvPolynomial σ K, f ≠ 0 ∧ ∀ x : σ → K, MvPolynomial.eval x f ≠ 0 → P x

namespace MvPolynomial

variable {σ τ : Type*} {K : Type*} [Field K] {P Q : (σ → K) → Prop}

namespace Generically

public theorem mono (h : Generically K P) (hPQ : ∀ x, P x → Q x) : Generically K Q := by
  obtain ⟨f, hf, hP⟩ := h
  exact ⟨f, hf, fun x hx => hPQ x (hP x hx)⟩

public theorem and (hP : Generically K P) (hQ : Generically K Q) :
    Generically K fun x => P x ∧ Q x := by
  obtain ⟨f, hf, hPf⟩ := hP
  obtain ⟨g, hg, hQg⟩ := hQ
  refine ⟨f * g, mul_ne_zero hf hg, fun x hx => ?_⟩
  rw [map_mul] at hx
  exact ⟨hPf x (left_ne_zero_of_mul hx), hQg x (right_ne_zero_of_mul hx)⟩

public theorem of_forall (h : ∀ x, P x) : Generically K P :=
  ⟨1, one_ne_zero, fun x _ => h x⟩

/-- Over an infinite field a generic property holds at some point. -/
public theorem exists_point [Infinite K] (h : Generically K P) : ∃ x, P x := by
  obtain ⟨f, hf, hP⟩ := h
  by_contra hne
  push Not at hne
  apply hf
  refine MvPolynomial.funext fun x => ?_
  by_contra hx
  exact hne x (hP x (by simpa using hx))

private theorem eval_map_sumAlgEquiv (x : σ → K) (y : τ → K)
    (F : MvPolynomial (τ ⊕ σ) K) :
    MvPolynomial.eval y (MvPolynomial.map (MvPolynomial.eval x)
      (MvPolynomial.sumAlgEquiv K τ σ F)) = MvPolynomial.eval (Sum.elim y x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.sumAlgEquiv_C_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rcases n with n | n <;>
      simp [hp, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]

/-- Fubini: a property generic on a product is, for generic `x`, generic in `y`. -/
public theorem sum_elim {P : (σ ⊕ τ → K) → Prop} (h : Generically K P) :
    Generically K fun x : σ → K => Generically K fun y : τ → K => P (Sum.elim x y) := by
  obtain ⟨f, hf, hP⟩ := h
  set F : MvPolynomial (τ ⊕ σ) K := MvPolynomial.rename Sum.swap f with hF
  set g := MvPolynomial.sumAlgEquiv K τ σ F with hg
  have hg0 : g ≠ 0 := by
    intro h0
    apply hf
    have hF0 : F = 0 := (MvPolynomial.sumAlgEquiv K τ σ).injective (by rw [← hg, h0, map_zero])
    exact MvPolynomial.rename_injective _ Sum.swap_leftInverse.injective
      (by rw [← hF, hF0, map_zero])
  obtain ⟨ν, hν⟩ := (MvPolynomial.ne_zero_iff.mp hg0)
  refine ⟨g.coeff ν, hν, fun x hx => ?_⟩
  refine ⟨MvPolynomial.map (MvPolynomial.eval x) g, ?_, fun y hy => ?_⟩
  · rw [MvPolynomial.ne_zero_iff]
    exact ⟨ν, by rwa [MvPolynomial.coeff_map]⟩
  · apply hP
    rwa [hg, eval_map_sumAlgEquiv, hF, MvPolynomial.eval_rename, Sum.elim_swap] at hy

end Generically

end MvPolynomial
