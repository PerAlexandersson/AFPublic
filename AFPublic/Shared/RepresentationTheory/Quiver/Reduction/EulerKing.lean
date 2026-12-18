/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.CharacterStabilityFrontier
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerHomVariation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EffectiveDecomposition
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# King nonvanishing for an Euler character

Source: DW Theorem 2.41, left Euler character over the complex numbers.
The dimension estimate for stable targets is monotone under passage
to subquotients. A product of two determinant polynomials lets us use
the same source for a weight-zero subrepresentation and its quotient.
-/

public section

namespace Quiver.RepSpace.Reduction

open Module MvPolynomial

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b c : Q → ℕ}

private theorem simultaneous (a : Q → ℕ) (B : CoordRep ℂ Q b) (C : CoordRep ℂ Q c)
    (hb : weight (leftEulerWeight a) b = 0) (hc : weight (leftEulerWeight a) c = 0)
    (m : ℕ) (hB : ∃ A : CoordRep ℂ Q (m • a), homSpace A B = ⊥)
    (hC : ∃ A : CoordRep ℂ Q (m • a), homSpace A C = ⊥) :
    ∃ A : CoordRep ℂ Q (m • a), homSpace A B = ⊥ ∧ homSpace A C = ⊥ := by
  classical
  rw [weight_leftEulerWeight] at hb hc
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul hb m
  obtain ⟨σ⟩ := exists_schofieldIndex_nsmul hc m
  obtain ⟨U, hu⟩ := hB
  obtain ⟨V, hv⟩ := hC
  have hf : schofieldPolyLeft τ B ≠ 0 := fun hz ↦
    (schofieldDet_ne_zero_iff τ U B).mpr hu (by rw [← eval_schofieldPolyLeft, hz, map_zero])
  have hg : schofieldPolyLeft σ C ≠ 0 := fun hz ↦
    (schofieldDet_ne_zero_iff σ V C).mpr hv (by rw [← eval_schofieldPolyLeft, hz, map_zero])
  by_contra! h
  refine mul_ne_zero hf hg (MvPolynomial.funext fun x ↦ ?_)
  let A : CoordRep ℂ Q (m • a) := (arrowCoords _ _ ℂ).symm x
  have hx : arrowCoords _ _ ℂ A = x := LinearEquiv.apply_symm_apply _ _
  rw [map_mul, map_zero, ← hx, eval_schofieldPolyLeft, eval_schofieldPolyLeft]
  by_cases hn : schofieldDet τ A B = 0
  · rw [hn, zero_mul]
  have hnot := h A ((schofieldDet_ne_zero_iff τ A B).mp hn)
  exact mul_eq_zero_of_right _ (by_contra fun he => hnot ((schofieldDet_ne_zero_iff σ A C).mp he))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem bot_of_model (A : CoordRep ℂ Q a)
    {V : Q → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (B : RepSpace ℂ Q V)
    (h : homSpace A (coordinateModel B) = ⊥) : homSpace A B = ⊥ := by
  let s : ∀ i, V i ≃ₗ[ℂ] (Fin (finrank ℂ (V i)) → ℂ) :=
    fun _ => LinearEquiv.ofFinrankEq _ _ (by simp)
  have he := homSpaceTransport (fun i => LinearEquiv.refl ℂ (Fin (a i) → ℂ)) s A B
  change homSpace A B ≃ₗ[ℂ] homSpace A (coordinateModel B) at he
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  have hz : he ⟨f, hf⟩ = 0 := Subtype.ext (h.le (he ⟨f, hf⟩).property)
  exact congrArg Subtype.val (he.injective (hz.trans (map_zero he).symm))

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem bot_of_factors (A : CoordRep ℂ Q a) {B : CoordRep ℂ Q b}
    (K : Subrep B) (h : homSpace A K.restrict = ⊥) (h' : homSpace A K.quotient = ⊥) :
    homSpace A B = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  let g : homSpace A B := ⟨f, hf⟩
  have he : homQuotient A K g = 0 := Subtype.ext (h'.le (homQuotient A K g).property)
  obtain ⟨u, hu⟩ := ((covariant_six_term_exact A K).2.1 g).mp he
  have hz : u = 0 := Subtype.ext (h.le u.property)
  rw [hz, map_zero] at hu
  exact congrArg Subtype.val hu.symm

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem budget_mono (h : c ≤ b) : ∑ i, c i ^ 2 / 4 ≤ ∑ i, b i ^ 2 / 4 :=
  Finset.sum_le_sum fun i _ => Nat.div_le_div_right (Nat.pow_le_pow_left (h i) _)

/-- A fixed semistable target admits a perpendicular source at every scale
larger than the sum of maximal vertex Grassmannian dimensions. -/
theorem exists_homSpace_bot_of_semistable_euler (a : Q → ℕ) (B : CoordRep ℂ Q b)
    (hB : IsSemistable (leftEulerWeight a) B) (hw : weight (leftEulerWeight a) b = 0)
    (m : ℕ) (hm : ∑ i, b i ^ 2 / 4 < m) :
    ∃ A : CoordRep ℂ Q (m • a), homSpace A B = ⊥ := by
  classical
  induction hn : ∑ i, b i using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    by_cases hz : b = 0
    · subst b
      refine ⟨0, eq_bot_iff.mpr fun f _ => ?_⟩
      change f = 0
      funext i
      exact LinearMap.ext fun x ↦ funext fun j ↦ Fin.elim0 j
    by_cases hs : IsDimensionStable (leftEulerWeight a) B
    · exact exists_homSpace_bot_of_stable_euler a B hs m hm
    obtain ⟨K, h0, hne, hK⟩ := exists_proper_weight_zero_subrep_of_not_stable B hz hB hw hs
    let d := fun i => finrank ℂ (K.carrier i)
    let e := fun i => finrank ℂ ((Fin (b i) → ℂ) ⧸ K.carrier i)
    have hdim (i) : e i + d i = b i := by
      simpa only [finrank_fintype_fun_eq_card, Fintype.card_fin] using
        (K.carrier i).finrank_quotient_add_finrank
    have hd : d ≤ b := fun i => by have := hdim i; lia
    have he : e ≤ b := fun i => by have := hdim i; lia
    have hlt : ∑ i, d i < n := by
      rw [← hn]
      apply Finset.sum_lt_sum (fun i _ => hd i)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hd i) hi⟩
    have hlt' : ∑ i, e i < n := by
      rw [← hn]
      apply Finset.sum_lt_sum (fun i _ => he i)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
      change d i ≠ 0 at hi
      exact ⟨i, Finset.mem_univ _, by have := hdim i; lia⟩
    have hew : weight (leftEulerWeight a) e = 0 := by
      have hsum : weight (leftEulerWeight a) e + weight (leftEulerWeight a) d =
          weight (leftEulerWeight a) b := by
        simp only [weight, ← Finset.sum_add_distrib, ← mul_add, ← Nat.cast_add, hdim]
      change weight (leftEulerWeight a) d = 0 at hK
      lia
    have h₁ := ih _ hlt (coordinateModel K.restrict)
      (isSemistable_coordinateModel (IsSemistable.restrict hB K)) hK
      ((budget_mono hd).trans_lt hm) rfl
    have h₂ := ih _ hlt' (coordinateModel K.quotient)
      (isSemistable_coordinateModel (Subrep.isSemistable_quotient_of_weight_zero hB K hK))
      hew ((budget_mono he).trans_lt hm) rfl
    obtain ⟨A, hA, hA'⟩ := simultaneous a _ _ hK hew m h₁ h₂
    exact ⟨A, bot_of_factors A K (bot_of_model A _ hA) (bot_of_model A _ hA')⟩

/-- King nonvanishing for the left Euler character over ℂ, with no
genericity or acyclicity assumptions. -/
theorem characterKingNonvanishing_leftEulerWeight (a b : Q → ℕ) :
    CharacterKingNonvanishingInput (k := ℂ) b (leftEulerWeight a) := by
  classical
  intro hw B hB
  let m := (∑ i, b i ^ 2 / 4) + 1
  obtain ⟨A, hA⟩ := exists_homSpace_bot_of_semistable_euler a B hB hw m (Nat.lt_succ_self _)
  rw [weight_leftEulerWeight] at hw
  obtain ⟨τ⟩ := exists_schofieldIndex_nsmul hw m
  refine ⟨m, Nat.succ_pos _, schofieldPolyRight τ A, ?_, ?_⟩
  · rw [← coordLeftEulerWeight_nsmul]
    exact schofieldPolyRight_mem_semiInvariants τ A
  · rw [eval_schofieldPolyRight]
    exact (schofieldDet_ne_zero_iff τ A B).mpr hA

end Quiver.RepSpace.Reduction
