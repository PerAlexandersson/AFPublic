/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OrderedCount
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
import AFPublic.Shared.RingTheory.MvPolynomial.SingleEquation
import TauCeti.RingTheory.MvPolynomial.Dominant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The open flag charts at a general critical mark

For `factors-proposition-3` we use the single equation on the ordered
coordinates. A relation in just one flag would let us vary the other
one freely, contradicting dominance and generality of the first mark.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t a b c : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

private theorem move_chart {σ : Type} [Finite σ] (he : genericExt s t ℂ = 0)
    (u : σ → K) (hu : AlgebraicIndependent ℂ u)
    {D : MvPolynomial (σ ⊕ RepVar (s + t)) ℂ} (hd : D ≠ 0) :
    ∃ v : ChartVar s t → K, aeval (Sum.elim u (chartMap v)) D ≠ 0 := by
  have hi := algebraicIndependent_chartPoly_of_generalSubrep s t ℂ
    (generalSubrep_of_genericExt_eq_zero s t ℂ he)
  obtain ⟨r, hr, hdom⟩ := hi.exists_ne_zero_setOf_eval_ne_zero_subset_range
  have hr' : (rename Sum.inr r : MvPolynomial (σ ⊕ RepVar (s + t)) ℂ) ≠ 0 :=
    (rename_eq_zero_iff_of_injective r Sum.inr_injective).not.mpr hr
  obtain ⟨z, hz⟩ := (show Generically ℂ fun z ↦ eval z (D * rename Sum.inr r) ≠ 0 from
    ⟨_, mul_ne_zero hd hr', fun _ h ↦ h⟩).exists_point
  rw [map_mul, eval_rename] at hz
  obtain ⟨w, hw⟩ := hdom (right_ne_zero_of_mul hz)
  let v := algebraMap ℂ K ∘ w
  have hv : chartMap v = algebraMap ℂ K ∘ (z ∘ Sum.inr) := by
    funext j
    rw [← hw, ← aeval_chartPoly (k := ℂ)]
    change aeval v _ = algebraMap ℂ K (aeval w (chartPoly s t ℂ j))
    rw [aeval_eq_eval]
    have h : (aeval (R := ℂ) v).toRingHom = (algebraMap ℂ K).comp (eval w) := by
      apply ringHom_ext <;> simp [v]
    exact RingHom.congr_fun h _
  have hs : (aeval u).toRingHom.comp (specializeRight (z ∘ Sum.inr)) =
      (aeval (R := ℂ) (Sum.elim u (chartMap v))).toRingHom := by
    rw [hv]
    apply ringHom_ext
    · simp [specializeRight]
    · rintro (j | j) <;> simp [specializeRight]
  refine ⟨v, fun h ↦ ?_⟩
  have hu' := hu.eq_zero_of_aeval_eq_zero (specializeRight (z ∘ Sum.inr) D)
    ((RingHom.congr_fun hs D).trans h)
  apply left_ne_zero_of_mul hz
  have hz' : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by funext j; cases j <;> rfl
  have hd' := eval_specializeRight D (z ∘ Sum.inl) (z ∘ Sum.inr)
  rwa [hu', map_zero, hz', eq_comm] at hd'

abbrev OrderedExtra (a b c : Q.Vertex → ℕ) :=
  VIdx b b ⊕ AIdx b a ⊕ AIdx c b ⊕ AIdx c a

local notation "I" => OrderedVar a b c
local notation "X₁" => ChartVar a b
local notation "X₂" => ChartVar b c
local notation "J" => OrderedExtra a b c

variable (ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c))

/-- The first critical equation on the ordered chart. -/
@[expose] noncomputable def orderedFirstPoly : MvPolynomial I ℂ :=
  aeval (Sum.elim (rename Sum.inl ∘ chartPoly a b ℂ)
    (rename (Sum.inr ∘ Sum.inl) ∘ chartPoly b c ℂ)) (determinantPolynomial ι)

theorem aeval_orderedFirstPoly {R : Type} [CommRing R] [Algebra ℂ R] (z : I → R) :
    aeval z (orderedFirstPoly ι) =
      aeval (Sum.elim (chartMap (z ∘ Sum.inl)) (chartMap (z ∘ Sum.inr ∘ Sum.inl)))
        (determinantPolynomial ι) := by
  unfold orderedFirstPoly
  rw [comp_aeval_apply]
  congr 2
  funext t
  rcases t with t | t <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, aeval_rename, aeval_chartPoly]

theorem orderedFirstPoly_vanish {p : OrderedPt a b c K} (h : GenericCriticalMark ι p.firstMark) :
    aeval (orderedPtEquiv.symm p) (orderedFirstPoly ι) = 0 := by
  rw [aeval_orderedFirstPoly]
  have hh := (h.diagonal _).mpr dvd_rfl
  rw [markPair_firstMark] at hh
  exact hh

/-- Swap the two flags while keeping the free blocks in place. -/
@[expose] def swapFlags : X₂ ⊕ X₁ ⊕ J ≃ I where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr)
  left_inv := by rintro (v | (u | j)) <;> rfl
  right_inv := by rintro (u | (v | j)) <;> rfl

/-- At the generic critical first mark the two flags are separately
general, even with all remaining free blocks adjoined. -/
theorem ordered_flags_with_extras (p : OrderedPt a b c K)
    (hp : IsPositivePair (a + b) (b + c)) (hk : 1 < circ ℂ (a + b) (b + c))
    (h : GenericCriticalMark ι p.firstMark) :
    let z := orderedPtEquiv.symm p
    AlgebraicIndependent ℂ ((z ∘ swapFlags) ∘ Sum.inr) ∧
      AlgebraicIndependent ℂ (z ∘ Sum.inr) := by
  intro z
  obtain ⟨ha, hb, _, f, hf, he⟩ := ordered_count_of_generic_critical hp hk p h
  obtain ⟨hl, hr⟩ := h.marginals hp hk
  rw [markPair_firstMark, Sum.elim_comp_inl] at hl
  rw [markPair_firstMark, Sum.elim_comp_inr] at hr
  have hd := determinantPolynomial_ne_zero_of_positive ι hp
  have hz := orderedFirstPoly_vanish ι h
  constructor
  · by_contra hn
    obtain ⟨v, hv⟩ := move_chart hb _ hl hd
    let u : I → K := Sum.elim (z ∘ Sum.inl) (Sum.elim v (z ∘ Sum.inr ∘ Sum.inr))
    let j : X₁ ⊕ J → I := swapFlags ∘ Sum.inr
    have hj : Function.Injective j := swapFlags.injective.comp Sum.inr_injective
    have hu := aeval_zero_of_agree_dependent_subtuple hf he j hj hn u
      (by funext i; cases i <;> rfl) hz
    rw [aeval_orderedFirstPoly] at hu
    exact hv hu
  · by_contra hn
    have hd' := (rename_eq_zero_iff_of_injective _ (Equiv.sumComm _ _).injective).not.mpr hd
    obtain ⟨v, hv⟩ := move_chart ha _ hr hd'
    let u : I → K := Sum.elim v (z ∘ Sum.inr)
    have hu := aeval_zero_of_agree_dependent_subtuple hf he Sum.inr Sum.inr_injective hn u
      (Sum.elim_comp_inr _ _) hz
    rw [aeval_orderedFirstPoly] at hu
    apply hv
    rw [aeval_rename]
    have hs : Sum.elim (chartMap (chartPtEquiv.symm p.tgt)) (chartMap v) ∘ Equiv.sumComm _ _ =
        Sum.elim (chartMap v) (chartMap (chartPtEquiv.symm p.tgt)) := by
      funext i; cases i <;> rfl
    erw [hs]
    exact hu

theorem ordered_flags_independent (p : OrderedPt a b c K)
    (hp : IsPositivePair (a + b) (b + c)) (hk : 1 < circ ℂ (a + b) (b + c))
    (h : GenericCriticalMark ι p.firstMark) :
    let z := orderedPtEquiv.symm p
    AlgebraicIndependent ℂ (z ∘ Sum.inl) ∧ AlgebraicIndependent ℂ (z ∘ Sum.inr) := by
  obtain ⟨hl, hr⟩ := ordered_flags_with_extras ι p hp hk h
  exact ⟨hl.comp Sum.inl Sum.inl_injective, hr⟩

end StretchedLRFiniteness.Skeleton
