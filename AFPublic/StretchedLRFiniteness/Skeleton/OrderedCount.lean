/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import AFPublic.StretchedLRFiniteness.Skeleton.MixedExistence
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.IndependentPair
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedField
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import AFPublic.Shared.RingTheory.MvPolynomial.SingleEquation
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.OrderedChart
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.LocalCount
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Subrepresentation
import AFPublic.Shared.FieldTheory.OneRelation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Ordered rank at a divisorial first mark

For `ordered-proposition-1` and the local count in `sec:ordered`,
we work in the frame of the first solution. One algebraic relation on
the first mark leaves room for at most one relation on the parameters
of the ordered chart.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

variable {Q : FiniteAcyclicQuiver} {s t a b c : Q.Vertex → ℕ}
  {K : Type} [Field K] [Algebra ℂ K]

/-- Dominance of a fixed flag chart follows from a single independent output. -/
theorem genericExt_zero_of_independent_chart (x : ChartVar s t → K)
    (hx : AlgebraicIndependent ℂ (chartMap x)) : genericExt s t ℂ = 0 := by
  have hc : (aeval x : MvPolynomial (ChartVar s t) ℂ →ₐ[ℂ] K) ∘ chartPoly s t ℂ =
      chartMap x := funext (aeval_chartPoly x)
  rw [← hc] at hx
  obtain ⟨v, hv⟩ :=
    AlgebraicGeometry.exists_mulVec_surjective_jacobiMatrixAt_of_algebraicIndependent
      (AlgebraicIndependent.of_comp _ hx)
  have he := finrank_extSpace_eq_zero_of_jacobiMatrixAt_chartPoly_surjective v hv
  exact Nat.eq_zero_of_le_zero ((genericExt_le (repA v) (repB v)).trans_eq he)

private theorem ordered_card (hp : IsPositivePair (a + b) (b + c))
    (h₁ : genericExt a b ℂ = 0) (h₂ : genericExt b c ℂ = 0) :
    Fintype.card (OrderedVar a b c) ≤ Fintype.card (FramedVar (a + b) (b + c)) ∧
      (Fintype.card (OrderedVar a b c) = Fintype.card (FramedVar (a + b) (b + c)) →
        IsPositivePair a c) := by
  have hs : GeneralSub ℂ a (a + b) :=
    generalSub_add_iff.mpr ((generalSubrep_iff_genericExt_eq_zero a b ℂ).mpr h₁)
  have ht : GeneralSub ℂ b (b + c) :=
    generalSub_add_iff.mpr ((generalSubrep_iff_genericExt_eq_zero b c ℂ).mpr h₂)
  have he := genericHom_sub_genericExt (a + b) (b + c) ℂ
  rw [hp.2, hp.1] at he
  have hq := genericExt_quotient_le_of_generalSub (α := a + b) ht
  rw [show b + c - b = c from funext fun i ↦ Nat.add_sub_cancel_left _ _] at hq
  have heq := (eulerForm_eq_genericHom_of_generalSub_of_genericExt_eq_zero hs
    (show genericExt (a + b) c ℂ = 0 by lia)).2
  have hn := card_orderedVar (a := a) (b := b) (c := c)
  rw [hp.1, heq] at hn
  refine ⟨by lia, fun _ ↦ ⟨heq.trans ?_, ?_⟩⟩ <;> lia

/-- The diagonal pair of an ordered mark in entry coordinates. -/
@[expose] noncomputable def markPair (x : ChartPt s t K) : RepVar s ⊕ RepVar t → K :=
  Sum.elim (fun i ↦ framedCoords x (.inl i))
    (fun i ↦ framedCoords x (.inr (.inl i)))

omit [Algebra ℂ K] in
theorem markPair_firstMark (p : OrderedPt a b c K) :
    markPair p.firstMark =
      Sum.elim (chartMap (chartPtEquiv.symm p.src)) (chartMap (chartPtEquiv.symm p.tgt)) := by
  funext i
  cases i <;> rfl

variable {σ τ υ : Type}

private theorem independent_right {f : MvPolynomial (σ ⊕ τ) ℂ}
    (hm : ¬ IsUnit (genericRight f)) (u : σ ⊕ τ → K)
    (hu : ∀ g, aeval u g = 0 → f ∣ g) : AlgebraicIndependent ℂ (u ∘ Sum.inr) := by
  refine algebraicIndependent_iff.mpr fun g hg ↦ ?_
  by_contra hn
  have hd := map_dvd genericRight (hu (rename Sum.inr g) (by rwa [aeval_rename]))
  rw [genericRight_rename_inr] at hd
  apply hm
  exact isUnit_of_dvd_unit hd
    (IsUnit.map C (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective
      (MvPolynomial τ ℂ) (FractionRing (MvPolynomial τ ℂ)))).mpr hn)))

private theorem independent_marginals {f : MvPolynomial (σ ⊕ τ) ℂ}
    (hm : JointMixed f) (u : σ ⊕ τ → K)
    (hu : ∀ g, aeval u g = 0 → f ∣ g) :
    AlgebraicIndependent ℂ (u ∘ Sum.inl) ∧ AlgebraicIndependent ℂ (u ∘ Sum.inr) := by
  refine ⟨?_, independent_right hm.1 u hu⟩
  apply independent_right hm.2 (u ∘ Sum.swap)
  intro g hg
  have hd := map_dvd (rename Sum.swap) (hu (rename Sum.swap g) (by rwa [aeval_rename]))
  rwa [rename_rename, show (Sum.swap ∘ Sum.swap : τ ⊕ σ → τ ⊕ σ) = id by
    funext j; cases j <;> rfl, rename_id] at hd

/-- The diagonal variables in a single framed mark. -/
@[expose] def diagonalEntry : RepVar s ⊕ RepVar t ↪ FramedVar s t :=
  ⟨fun i ↦ Equiv.sumAssoc _ _ _ (.inl i),
    (Equiv.sumAssoc _ _ _).injective.comp Sum.inl_injective⟩

omit [Algebra ℂ K] [Field K] in
theorem markPair_eq (x : ChartPt s t K) :
    markPair x = framedCoords x ∘ diagonalEntry := by
  funext i
  cases i <;> rfl

/-- A general point of the critical divisor in the first mark, with
the upper arrow block free. -/
@[expose] def GenericCriticalMark (ι : AIdx s t ≃ VIdx s t) (x : ChartPt s t K) : Prop :=
  ∀ g, aeval (framedCoords x) g = 0 ↔ rename diagonalEntry (determinantPolynomial ι) ∣ g

theorem GenericCriticalMark.diagonal {ι : AIdx s t ≃ VIdx s t} {x : ChartPt s t K}
    (h : GenericCriticalMark ι x) :
    ∀ g, aeval (markPair x) g = 0 ↔ determinantPolynomial ι ∣ g := by
  let r : FramedVar s t → MvPolynomial (RepVar s ⊕ RepVar t) ℂ :=
    Sum.elim (fun i ↦ X (.inl i)) (Sum.elim (fun i ↦ X (.inr i)) (fun _ ↦ 0))
  have hr (q : MvPolynomial (RepVar s ⊕ RepVar t) ℂ) :
      aeval r (rename diagonalEntry q) = q := by
    have he : r ∘ diagonalEntry = X := by funext i; cases i <;> rfl
    rw [aeval_rename, he, aeval_X_left_apply]
  intro g
  rw [markPair_eq, ← aeval_rename, h]
  refine ⟨fun hd ↦ ?_, fun hd ↦ map_dvd (rename diagonalEntry) hd⟩
  have hu := map_dvd (aeval r) hd
  rwa [hr, hr] at hu

theorem GenericCriticalMark.marginals {ι : AIdx s t ≃ VIdx s t} {x : ChartPt s t K}
    (h : GenericCriticalMark ι x) (hp : IsPositivePair s t) (hk : 1 < circ ℂ s t) :
    AlgebraicIndependent ℂ (markPair x ∘ Sum.inl) ∧
      AlgebraicIndependent ℂ (markPair x ∘ Sum.inr) := by
  obtain ⟨f, _, hm, hd⟩ := exists_mixed_of_one_lt_circ ι hp hk
  exact independent_marginals hm _ (fun g hg ↦ hd.trans ((h.diagonal g).mp hg))

/-- The rank conditions and the equation of the ordered divisor, with no
irreducibility hypothesis on the original determinant. -/
theorem ordered_count_of_generic_critical
    (hp : IsPositivePair (a + b) (b + c)) (hk : 1 < circ ℂ (a + b) (b + c))
    {ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c)}
    (p : OrderedPt a b c K) (h : GenericCriticalMark ι p.firstMark) :
    genericExt a b ℂ = 0 ∧ genericExt b c ℂ = 0 ∧ IsPositivePair a c ∧
      ∃ f : MvPolynomial (OrderedVar a b c) ℂ, Irreducible f ∧
        ∀ g, aeval (orderedPtEquiv.symm p) g = 0 ↔ f ∣ g := by
  classical
  obtain ⟨hl, hr⟩ := h.marginals hp hk
  rw [markPair_firstMark, Sum.elim_comp_inl] at hl
  rw [markPair_firstMark, Sum.elim_comp_inr] at hr
  have ha := genericExt_zero_of_independent_chart _ hl
  have hb := genericExt_zero_of_independent_chart _ hr
  obtain ⟨hle, hbalance⟩ := ordered_card hp ha hb
  have hd := determinantPolynomial_ne_zero_of_positive ι hp
  have hne : rename diagonalEntry (determinantPolynomial ι) ≠ 0 :=
    (rename_eq_zero_iff_of_injective _ diagonalEntry.injective).not.mpr hd
  obtain ⟨_, j, hj⟩ := independent_complement_of_single_equation _ hne h
  have hn : ¬ AlgebraicIndependent ℂ (orderedPtEquiv.symm p) := by
    intro hi
    have hu := p.independent_first_pair ha hb hi
    rw [← markPair_firstMark] at hu
    exact hd (hu.eq_zero_of_aeval_eq_zero _ ((h.diagonal _).mpr dvd_rfl))
  have hs := Fintype.card_congr (Equiv.optionSubtypeNe j)
  rw [Fintype.card_option] at hs
  obtain ⟨hc, hi⟩ := IntermediateField.independent_complement_of_adjoin
    (orderedPtEquiv.symm p) _ hj (fun i ↦ p.firstMark_mem_adjoin i.val) (by lia) hn
  exact ⟨ha, hb, hbalance (hc.trans hs), exists_single_equation _ hn hi⟩

/-- Two actual solutions over a general critical first mark give a single
equation on the ordered parameters in every standard rank chart. -/
theorem ordered_count_of_graphs
    (hp : IsPositivePair (a + b) (b + c)) (hk : 1 < circ ℂ (a + b) (b + c))
    {ι : AIdx (a + b) (b + c) ≃ VIdx (a + b) (b + c)}
    (x z : ChartPt (a + b) (b + c) K) (hx : GenericCriticalMark ι x)
    (he : chartMap (chartPtEquiv.symm x) = chartMap (chartPtEquiv.symm z))
    (S : ∀ i, Matrix (Fin (b i)) (Fin (a i)) K)
    (T : ∀ i, Matrix (Fin (c i)) (Fin (b i)) K)
    (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) K)
    (hM : ∀ i, (M i).det ≠ 0)
    (hD : ∀ i, (z.C i - x.C i).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromRows 1 (T i) * M i * Matrix.fromCols (-S i) 1) :
    let p := OrderedPt.recover x z S T M
    genericExt a b ℂ = 0 ∧ genericExt b c ℂ = 0 ∧ IsPositivePair a c ∧
      ∃ f : MvPolynomial (OrderedVar a b c) ℂ, Irreducible f ∧
        ∀ g, aeval (orderedPtEquiv.symm p) g = 0 ↔ f ∣ g := by
  intro p
  apply ordered_count_of_generic_critical hp hk (ι := ι) p
  unfold GenericCriticalMark
  rw [show framedCoords p.firstMark = _ from
    (OrderedPt.recover_framed x z S T M hM hD he).1]
  exact hx

end StretchedLRFiniteness.Skeleton
