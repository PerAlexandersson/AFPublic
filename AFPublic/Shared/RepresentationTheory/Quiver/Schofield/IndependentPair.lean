/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedParameters
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import TauCeti.RingTheory.MvPolynomial.Dominant

/-! # Joint independence of the first ordered pair -/

public section

namespace Quiver.RepSpace

open MvPolynomial

private theorem independent_pair_poly {k α β σ τ : Type} [Field k] [IsAlgClosed k]
    [Finite α] [Finite β] [Finite σ] [Finite τ]
    (f : σ → MvPolynomial α k) (g : τ → MvPolynomial β k)
    (hf : AlgebraicIndependent k f) (hg : AlgebraicIndependent k g) :
    AlgebraicIndependent k (Sum.elim (rename Sum.inl ∘ f) (rename Sum.inr ∘ g)) := by
  rw [algebraicIndependent_iff]
  intro q hq
  by_contra hq0
  obtain ⟨l, hl, hleft⟩ := hf.exists_ne_zero_setOf_eval_ne_zero_subset_range
  obtain ⟨r, hr, hright⟩ := hg.exists_ne_zero_setOf_eval_ne_zero_subset_range
  have hl0 : (rename Sum.inl l : MvPolynomial (σ ⊕ τ) k) ≠ 0 :=
    (rename_eq_zero_iff_of_injective l Sum.inl_injective).not.mpr hl
  have hr0 : (rename Sum.inr r : MvPolynomial (σ ⊕ τ) k) ≠ 0 :=
    (rename_eq_zero_iff_of_injective r Sum.inr_injective).not.mpr hr
  let w := rename Sum.inl l * rename Sum.inr r * q
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero hl0 hr0) hq0
  obtain ⟨z, hz⟩ := (show Generically k (fun z ↦ eval z w ≠ 0) from
    ⟨w, hw, fun _ h ↦ h⟩).exists_point
  simp only [w, map_mul, eval_rename] at hz
  obtain ⟨x, hx⟩ := hleft (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  obtain ⟨y, hy⟩ := hright (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have he : (fun i ↦ aeval (R := k) (Sum.elim x y)
      (Sum.elim (rename Sum.inl ∘ f) (rename Sum.inr ∘ g) i)) = z := by
    funext i
    rcases i with i | i
    · simpa only [Sum.elim_inl, Function.comp_apply, aeval_rename, Sum.elim_comp_inl,
        aeval_eq_eval] using congrFun hx i
    · simpa only [Sum.elim_inr, Function.comp_apply, aeval_rename, Sum.elim_comp_inr,
        aeval_eq_eval] using congrFun hy i
  have hz0 := congrArg (aeval (R := k) (Sum.elim x y)) hq
  rw [comp_aeval_apply, he, map_zero] at hz0
  exact (right_ne_zero_of_mul hz) hz0

/-- Joint independence of two chart parameter families gives joint independence of their
outputs when both diagonal Ext dimensions vanish generically. -/
theorem independent_chartMap_pair {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Algebra k K] [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]
    {a b c : Q → ℕ} (x : ChartVar a b → K) (y : ChartVar b c → K)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    (h : AlgebraicIndependent k (Sum.elim x y)) :
    AlgebraicIndependent k (Sum.elim (chartMap x) (chartMap y)) := by
  let z := Sum.elim x y
  have hf := algebraicIndependent_chartPoly_of_generalSubrep a b k
    (generalSubrep_of_genericExt_eq_zero a b k hab)
  have hg := algebraicIndependent_chartPoly_of_generalSubrep b c k
    (generalSubrep_of_genericExt_eq_zero b c k hbc)
  have hp := independent_pair_poly (chartPoly a b k) (chartPoly b c k) hf hg
  have heval : (aeval (R := k) z) ∘ Sum.elim (rename Sum.inl ∘ chartPoly a b k)
      (rename Sum.inr ∘ chartPoly b c k) = Sum.elim (chartMap x) (chartMap y) := by
    funext i
    rcases i with i | i
    · change aeval z (rename Sum.inl (chartPoly a b k i)) = chartMap x i
      rw [aeval_rename, show z ∘ Sum.inl = x from rfl, aeval_chartPoly]
    · change aeval z (rename Sum.inr (chartPoly b c k i)) = chartMap y i
      rw [aeval_rename, show z ∘ Sum.inr = y from rfl, aeval_chartPoly]
  rw [← heval]
  exact AlgebraicIndependent.map' (f := aeval z) hp
    (algebraicIndependent_iff_injective_aeval.mp h)

/-- Both first chart outputs are jointly independent at an independent ordered point. -/
theorem OrderedPt.independent_first_pair {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Algebra k K] [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]
    {a b c : Q → ℕ} (p : OrderedPt a b c K) (hab : genericExt a b k = 0)
    (hbc : genericExt b c k = 0) (h : AlgebraicIndependent k (orderedPtEquiv.symm p)) :
    AlgebraicIndependent k
      (Sum.elim (chartMap (chartPtEquiv.symm p.src)) (chartMap (chartPtEquiv.symm p.tgt))) := by
  let e : ChartVar a b ⊕ ChartVar b c → OrderedVar a b c :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  have he : Function.Injective e := by
    rintro (i | i) (j | j) hij <;> simp_all [e]
  apply independent_chartMap_pair _ _ hab hbc
  have hcomp : orderedPtEquiv.symm p ∘ e =
      Sum.elim (chartPtEquiv.symm p.src) (chartPtEquiv.symm p.tgt) := by
    funext t
    cases t <;> rfl
  rw [← hcomp]
  exact h.comp e he

end Quiver.RepSpace
