/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtFormulaRight
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Numerical consequences for local quiver counts -/

public section

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b c e j : Q → ℕ}

/-- Companion `local-lemma-2`, first paragraph, target half: every general quotient
of the chosen quotient is again a quotient of the original target. -/
theorem genericExt_eq_zero_of_quotient_of_forall_quotient_nonneg [IsAlgClosed k]
    (W : CoordRep k Q b)
    (hW : ∀ L : Subrep W, 0 ≤ eulerForm Q (fun i ↦ (a i : ℤ))
      (fun i ↦ (Module.finrank k ((Fin (b i) → k) ⧸ L.carrier i) : ℤ)))
    (L₀ : Subrep W)
    (hc : ∀ i, Module.finrank k ((Fin (b i) → k) ⧸ L₀.carrier i) = c i) :
    genericExt a c k = 0 := by
  apply genericExt_eq_zero_of_generalSub_quotient_nonneg
  intro ε hε
  obtain ⟨L, hL⟩ := hε.hasSubrepOfDim_of_finrank L₀.quotient hc
  have hq (i) : Module.finrank k
      (((Fin (b i) → k) ⧸ L₀.carrier i) ⧸ L.carrier i) = (c - ε) i := by
    have hd := (L.carrier i).finrank_quotient_add_finrank
    rw [hL i, hc i] at hd
    change _ = c i - ε i
    lia
  have hpre (i) := L.finrank_quotient_comap_of_surjective L₀.projection
    (fun r ↦ (L₀.carrier r).mkQ_surjective) i
  simpa only [hpre, hq] using hW (L.comap L₀.projection)

/-- Companion `local-lemma-2`, first paragraph, source half: restriction to a general
subdimension gives `ext(e,c) = 0` and `E(e,c) = hom(e,c)`. -/
theorem eulerForm_eq_genericHom_of_generalSub_of_genericExt_eq_zero [Infinite k]
    (he : GeneralSub k e a) (hac : genericExt a c k = 0) :
    genericExt e c k = 0 ∧
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) = genericHom e c k := by
  have hzero : genericExt e c k = 0 :=
    Nat.eq_zero_of_le_zero ((genericExt_le_of_generalSub (β := c) he).trans_eq hac)
  refine ⟨hzero, ?_⟩
  have hEuler := genericHom_sub_genericExt e c k
  simpa only [hzero, Nat.cast_zero, sub_zero] using hEuler.symm

private theorem generically_finset_forall {D σ : Type*}
    (P : D → (σ → k) → Prop) (s : Finset D)
    (h : ∀ d ∈ s, MvPolynomial.Generically k (P d)) :
    MvPolynomial.Generically k fun y ↦ ∀ d ∈ s, P d y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MvPolynomial.Generically.of_forall (by simp)
  | @insert d s hd ih =>
    have h₁ := h d (Finset.mem_insert_self _ _)
    have h₂ := ih (fun r hr ↦ h r (Finset.mem_insert_of_mem hr))
    exact (h₁.and h₂).mono (fun _ hy ↦ by
      simpa only [Finset.mem_insert, forall_eq_or_imp] using hy)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Outside a proper closed locus, a nongeneral dimension cannot occur as a
subrepresentation dimension. -/
private theorem generically_hasSubrepOfDim_imp_generalSub [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k] (a e : Q → ℕ) :
    MvPolynomial.Generically k fun y : RepVar a → k ↦
      HasSubrepOfDim ((arrowCoords a a k).symm y) e → GeneralSub k e a := by
  by_cases he : GeneralSub k e a
  · exact MvPolynomial.Generically.of_forall (fun _ _ ↦ he)
  · have hnot : ∃ M : CoordRep k Q a, ¬HasSubrepOfDim M e := by
      by_contra h
      apply he
      apply generalSub_iff_forall_hasSubrepOfDim.mpr
      push Not at h
      exact h
    obtain ⟨M, hM⟩ := hnot
    apply MvPolynomial.generically_iff_exists_isOpen_nonempty.mpr
    refine ⟨{y : RepVar a → k | ¬HasSubrepOfDim ((arrowCoords a a k).symm y) e},
      (isClosed_setOf_hasSubrepOfDim (k := k) e a).isOpen_compl, ?_, ?_⟩
    · refine ⟨arrowCoords a a k M, ?_⟩
      change ¬HasSubrepOfDim ((arrowCoords a a k).symm (arrowCoords a a k M)) e
      exact fun hsub ↦ hM ((arrowCoords a a k).symm_apply_apply M ▸ hsub)
    · exact fun _ hy hsub ↦ (hy hsub).elim

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Subdimensions of a general representation are general subdimensions, simultaneously.
Only finitely many dimension vectors are bounded by the ambient vector. -/
theorem generically_forall_hasSubrepOfDim_imp_generalSub [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k] (a : Q → ℕ) :
    MvPolynomial.Generically k fun y : RepVar a → k ↦
      ∀ e, HasSubrepOfDim ((arrowCoords a a k).symm y) e → GeneralSub k e a := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let D := ∀ i, Fin (a i + 1)
  have hall := generically_finset_forall
    (fun (d : D) (y : RepVar a → k) ↦
      HasSubrepOfDim ((arrowCoords a a k).symm y) (fun i ↦ (d i : ℕ)) →
        GeneralSub k (fun i ↦ (d i : ℕ)) a)
    Finset.univ (fun d _ ↦ generically_hasSubrepOfDim_imp_generalSub a _)
  apply hall.mono
  intro y hy e he
  have hle (i) : e i ≤ a i := by
    obtain ⟨K, hK⟩ := he
    simpa only [hK i, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le (K.carrier i)
  let d : D := fun i ↦ ⟨e i, Nat.lt_succ_of_le (hle i)⟩
  exact hy d (Finset.mem_univ _) he

/-- The nonnegative Euler inequality for marks in independently general perpendicular
representations, used in the companion's ordered local count. -/
theorem eulerForm_nonneg_of_generalSub_of_generalSub [Infinite k]
    (hab : genericExt a b k = 0) (he : GeneralSub k e a) (hj : GeneralSub k j b) :
    0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ ((b - j) i : ℤ)) := by
  have hquot : genericExt a (b - j) k = 0 :=
    Nat.eq_zero_of_le_zero ((genericExt_quotient_le_of_generalSub (α := a) hj).trans_eq hab)
  have hEuler :=
    (eulerForm_eq_genericHom_of_generalSub_of_genericExt_eq_zero he hquot).2
  rw [hEuler]
  exact Int.natCast_nonneg _

end Quiver.RepSpace
