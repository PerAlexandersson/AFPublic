/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.StretchedLRFiniteness.Skeleton.ThreeArm
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SourceRigidity
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayAlgebraicDegree
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.DescentAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GenericSplitGrowth
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalReduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalStability
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.OppositeStability
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.EqualDimensional
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.GenericSplit
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping

/-! # The additive-budget reciprocal recursion -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction LittlewoodRichardson Filter Module

/-- The initial ordinary-ray specialization of companion
`prelim-the-three-arm-calculation`. The original LR triple is retained. -/
def InitialThreeArmRay : Prop :=
  ∀ T : LRTriple, 0 < lrStretch T.lam T.mu T.nu 1 →
    ∃ p : ThreeArmPair, ∀ n : ℕ, 1 ≤ n →
      lrStretch T.lam T.mu T.nu n = circ ℂ p.source (n • p.target)

/-- The terminal ordinary-ray specialization of companion
`prelim-the-three-arm-calculation`. No monotonicity of the ranks is assumed;
only stable negative pairs arising at the leaves need to be realized. -/
def TerminalThreeArmRay : Prop :=
  ∀ p : ThreeArmPair, p.toPair.IsStableNegative →
    ∃ T : LRTriple, ∀ n : ℕ, 1 ≤ n →
      lrStretch T.lam T.mu T.nu n = circ ℂ p.source (n • p.target)

/-- Source stability and a horizontal LR realization identify its degree. The
opposite-quiver reciprocal realization needs no second ray of the original triple. -/
theorem source_lrDim_eq_eulerDegree_of_stable
    (hSpan : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0})
    {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {height : Q → ℕ} (hQ : IsAcyclicBy height) {a b : Q → ℕ}
    (hstable : ∃ A : CoordRep ℂ Q a, IsDimensionStable (eulerWeightRight b) A)
    {T : LRTriple}
    (hreal : ∀ n : ℕ, 1 ≤ n → lrStretch T.lam T.mu T.nu n = circ ℂ a (n • b)) :
    (lrDim T.lam T.mu T.nu : ℤ) =
      1 - eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (a i : ℤ)) := by
  classical
  have hD (d : Q → ℕ) : DeterminantalSpanning ℂ d :=
    Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hSpan d hQ
  have hDop (d : Qᵒᵖ → ℕ) : DeterminantalSpanning ℂ d :=
    Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hSpan d
      (isAcyclicBy_opposite hQ)
  have hR := circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop
  obtain ⟨A, hA⟩ := hstable
  have hAop : IsDimensionStable (leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop))
      (opCoordRep A) := by
    have hw : (fun i : Qᵒᵖ ↦ -eulerWeightRight b i.unop) =
        leftEulerWeight (fun i : Qᵒᵖ ↦ b i.unop) := by
      funext i
      exact (leftEulerWeight_op b i).symm
    exact hw ▸ isDimensionStable_opCoordRep hA
  have hrealop : ReciprocalLRRealization (fun i : Qᵒᵖ ↦ b i.unop)
      (fun i : Qᵒᵖ ↦ a i.unop) T.lam.transpose T.mu.transpose T.nu.transpose := by
    intro n hn
    simpa only [YoungDiagram.transpose_transpose, Pi.smul_def] using
      (hreal n hn).trans (circ_eq_circ_opposite hR a (n • b))
  have h := stable_reciprocal_lrDim_eq_eulerDegree_of_algebraicallyClosedSincere hSpan
    (isAcyclicBy_opposite hQ) ⟨opCoordRep A, hAop⟩ hrealop
  simpa only [YoungDiagram.transpose_transpose, eulerForm_opposite_nat] using h

/-- Dimension stability implies the paper's generic subrepresentation stability. -/
theorem genericallyStable_of_isDimensionStable
    {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Finite (i ⟶ j)]
    {a : Q → ℕ} {θ : Q → ℤ}
    (hstable : ∃ A : CoordRep ℂ Q a, IsDimensionStable θ A) :
    GenericallyStable a θ := by
  apply (generically_isDimensionStable_of_exists a θ hstable).mono
  intro x hx
  refine ⟨hx.2.1, ?_⟩
  intro K hK0 hKa
  apply hx.2.2 (fun v ↦ finrank ℂ (K.carrier v))
  · intro hz
    obtain ⟨v, hv⟩ := hK0
    exact hv (Submodule.finrank_eq_zero.mp (congrFun hz v))
  · intro ha
    obtain ⟨v, hv⟩ := hKa
    apply hv
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using congrFun ha v
  · exact ⟨K, fun _ ↦ rfl⟩

private theorem growth_mono {f g : ℕ → ℕ} {d e : ℕ}
    (h : RayGrowthUpperBound g d) (hde : d ≤ e)
    (hfg : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) : RayGrowthUpperBound f e := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  exact (hfg n h1).trans (hn.trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right h1 hde)))

private theorem growth_const_one {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n = 1) : RayGrowthUpperBound f 0 := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [hf n hn, pow_zero, mul_one, le_refl]

private theorem growth_split_budget {f f₁ f₂ : ℕ → ℕ} {j j₁ j₂ C : ℕ}
    (h₁ : 0 < j₁) (h₂ : 0 < j₂) (hbudget : j₁ + j₂ ≤ j + 1)
    (hg₁ : RayGrowthUpperBound f₁ ((j₁ - 1) * C))
    (hg₂ : RayGrowthUpperBound f₂ ((j₂ - 1) * C))
    (hf : ∀ n : ℕ, 1 ≤ n → f n ≤ f₁ n * f₂ n) :
    RayGrowthUpperBound f ((j - 1) * C) := by
  apply growth_mono (hg₁.mul hg₂) ?_ hf
  calc
    (j₁ - 1) * C + (j₂ - 1) * C = ((j₁ - 1) + (j₂ - 1)) * C := by ring
    _ ≤ (j - 1) * C := Nat.mul_le_mul_right C (by lia)

/-- The termination measure decreases at every proper source or target cut.
Switching between the two sides is never itself used as a decrease. -/
def reciprocalMeasure (p : ThreeArmPair) : ℕ := (∑ v, p.source v) + ∑ v, p.target v

/-- Both zero-dimension cases have coefficient one, by acyclic invariants and
reciprocity. No sincere-support premise is needed. -/
private theorem coeff_eq_one_of_zero_side (p : ThreeArmPair)
    (hR : CircleReciprocityInput ℂ (ThreeArm p.width))
    (hz : p.source = 0 ∨ p.target = 0) : p.toPair.coeff = 1 := by
  have hQ : IsAcyclicBy (threeArmHeight (W := p.width)) := (threeArmQuiver _).increasing
  rcases hz with ha | hb
  · change circ ℂ p.source p.target = 1
    rw [ha, hR]
    have hw : coordLeftEulerWeight (0 : ThreeArm p.width → ℕ) = 0 := by
      funext v
      simp [coordLeftEulerWeight]
    rw [hw]
    exact finrank_semiInvariants_zero hQ
  · change circ ℂ p.source p.target = 1
    rw [hb]
    have hw : eulerWeightRight (0 : ThreeArm p.width → ℕ) = 0 := by
      funext v
      simp [eulerWeightRight_apply]
    unfold circ
    rw [hw]
    exact finrank_semiInvariants_zero hQ

/-- The generic-split recursion bounds every positive three-arm ray by its
additive coefficient budget. The only representation-theoretic input beyond
common DW spanning is the horizontal three-arm dictionary at terminal leaves. -/
theorem threeArm_rayGrowthUpperBound_of_terminal_bounds
    (hSpan : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0})
    (hLR : TerminalThreeArmRay) {k D B : ℕ}
    (hSmall : SmallerLRBound k D) (hTerminal : TerminalSourceDegreeBound k B)
    (p : ThreeArmPair) (hp : 0 < p.toPair.coeff) (hpk : p.toPair.coeff ≤ k) :
    RayGrowthUpperBound (fun n ↦ circ ℂ p.source (n • p.target))
      ((p.toPair.coeff - 1) * max 1 (max D B)) := by
  classical
  let C := max 1 (max D B)
  have hC : 1 ≤ C := le_max_left _ _
  suffices hall : ∀ m : ℕ, ∀ p : ThreeArmPair, reciprocalMeasure p = m →
      0 < p.toPair.coeff → p.toPair.coeff ≤ k →
      RayGrowthUpperBound (fun n ↦ circ ℂ p.source (n • p.target))
        ((p.toPair.coeff - 1) * C) by
    exact hall _ p rfl hp hpk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hm hp hpk
    let a := p.source
    let b := p.target
    change 0 < circ ℂ a b at hp
    change circ ℂ a b ≤ k at hpk
    change RayGrowthUpperBound (fun n ↦ circ ℂ a (n • b))
      ((circ ℂ a b - 1) * C)
    have hQ : IsAcyclicBy (threeArmHeight (W := p.width)) := (threeArmQuiver _).increasing
    have hD (d : ThreeArm p.width → ℕ) : DeterminantalSpanning ℂ d :=
      Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hSpan d hQ
    have hDop (d : (ThreeArm p.width)ᵒᵖ → ℕ) : DeterminantalSpanning ℂ d :=
      Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input hSpan d
        (isAcyclicBy_opposite hQ)
    have hS := sourceDeterminantalSpanningInput_of_acyclic hQ hD
    have hSop := sourceDeterminantalSpanningInput_of_acyclic (isAcyclicBy_opposite hQ) hDop
    have hR := circleReciprocityInput_of_determinantalSpanning_acyclic hQ hD hDop
    by_cases hOne : circ ℂ a b = 1
    · have h := growth_const_one (fun n hn ↦ circ_nsmul_eq_one hQ (hD a) hOne hn)
      apply growth_mono h (Nat.zero_le _)
      intro n _
      exact le_refl _
    have hj : 2 ≤ circ ℂ a b := by lia
    have hab : IsPositivePair a b := isPositivePair_of_circ_pos hp
    have ha0 : a ≠ 0 := by
      intro hz
      exact hOne (coeff_eq_one_of_zero_side p hR (Or.inl hz))
    have hb0 : b ≠ 0 := by
      intro hz
      exact hOne (coeff_eq_one_of_zero_side p hR (Or.inr hz))
    by_cases hA : ∃ A : CoordRep ℂ (ThreeArm p.width) a,
        IsDimensionStable (eulerWeightRight b) A
    · by_cases hnonneg : 0 ≤ eulerForm (ThreeArm p.width)
          (fun v ↦ (a v : ℤ)) (fun v ↦ (a v : ℤ))
      · obtain ⟨A, hA⟩ := hA
        have hext := stable_eulerDegree_eq_finrank_ext hA
        have hd : finrank ℂ (extSpace A A) ≤ 1 := by lia
        apply growth_mono (source_rayGrowthUpperBound_of_spanning hQ hD hab.1 A)
          (hd.trans ?_) (fun _ _ ↦ le_refl _)
        have hmul : C ≤ (circ ℂ a b - 1) * C := by
          simpa only [one_mul] using
            Nat.mul_le_mul_right C (show 1 ≤ circ ℂ a b - 1 by lia)
        exact hC.trans hmul
      · by_cases hB : ∃ B : CoordRep ℂ (ThreeArm p.width) b,
            IsDimensionStable (leftEulerWeight a) B
        · by_cases htarget : 0 ≤ eulerForm (ThreeArm p.width)
              (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ))
          · have hw : coordLeftEulerWeight a = leftEulerWeight a := by
              simpa only [one_smul] using coordLeftEulerWeight_nsmul a 1
            have := (hD b).finiteDimensional (leftEulerWeight a)
            have hsections : 2 ≤ finrank ℂ (semiInvariants ℂ b (leftEulerWeight a)) := by
              rw [← hw, ← hR]
              exact hj
            have hExt := genericExt_self_zero_of_stable_nonnegative hB hsections htarget
            apply growth_mono (rayGrowthUpperBound_of_genericExt_self_zero
              (hD a) hS hab.1 hExt hp) ?_ (fun _ _ ↦ le_refl _)
            simpa only [mul_one] using Nat.mul_le_mul_left (circ ℂ a b - 1) hC
          · have hstable : p.toPair.IsStableNegative := by
              refine ⟨hab, genericallyStable_of_isDimensionStable hA,
                genericallyStable_of_isDimensionStable hB, ?_, ?_⟩
              · change 1 < 1 - eulerForm (ThreeArm p.width)
                  (fun v ↦ (a v : ℤ)) (fun v ↦ (a v : ℤ))
                lia
              · change 1 < 1 - eulerForm (ThreeArm p.width)
                  (fun v ↦ (b v : ℤ)) (fun v ↦ (b v : ℤ))
                lia
            obtain ⟨T, hT⟩ := hLR p hstable
            have hd := source_lrDim_eq_eulerDegree_of_stable hSpan hQ hA hT
            have hdim : lrDim T.lam T.mu T.nu = p.toPair.sourceDegree := by
              change lrDim T.lam T.mu T.nu =
                (1 - eulerForm (ThreeArm p.width) (fun v ↦ (a v : ℤ))
                  (fun v ↦ (a v : ℤ))).toNat
              have h := congrArg Int.toNat hd
              simpa only [Int.toNat_natCast] using h
            have hcoeff : lrStretch T.lam T.mu T.nu 1 = circ ℂ a b := by
              simpa only [one_smul] using hT 1 (by lia)
            have hdeg : lrDim T.lam T.mu T.nu ≤ C := by
              rcases lt_or_eq_of_le hpk with hlt | heq
              · exact (hSmall T (by lia) (by lia)).trans
                  ((le_max_left D B).trans (le_max_right 1 (max D B)))
              · rw [hdim]
                exact (hTerminal p hstable heq).trans
                  ((le_max_right D B).trans (le_max_right 1 (max D B)))
            apply growth_mono (lrStretch_rayGrowthUpperBound T.lam T.mu T.nu)
              (hdeg.trans ?_) (fun n hn ↦ (hT n hn).symm.le)
            have h := Nat.mul_le_mul_right C (show 1 ≤ circ ℂ a b - 1 by lia)
            simpa only [one_mul] using h
        · have hw : coordLeftEulerWeight a = leftEulerWeight a := by
            simpa only [one_smul] using coordLeftEulerWeight_nsmul a 1
          have hne : semiInvariants ℂ b (leftEulerWeight a) ≠ ⊥ := by
            intro hz
            have h := hR a b
            rw [hw, hz, finrank_bot] at h
            change 0 < circ ℂ a b at hp
            lia
          obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          obtain ⟨b₁, b₂, hsum, _, _, hw₁, hw₂, hExt, hlt₁, hlt₂⟩ :=
            exists_proper_genericExt_split_of_no_stable hb0 hs hs0 hB
          have he₁ : eulerForm (ThreeArm p.width)
              (fun v ↦ (a v : ℤ)) (fun v ↦ (b₁ v : ℤ)) = 0 := by
            rwa [weight_leftEulerWeight] at hw₁
          have he₂ : eulerForm (ThreeArm p.width)
              (fun v ↦ (a v : ℤ)) (fun v ↦ (b₂ v : ℤ)) = 0 := by
            rwa [weight_leftEulerWeight] at hw₂
          have hbounds := circ_add_split_bounds (hD a) hS he₁ he₂ hExt
            (by simpa only [hsum] using hp)
          let p₁ : ThreeArmPair := ⟨p.width, a, b₁⟩
          let p₂ : ThreeArmPair := ⟨p.width, a, b₂⟩
          have hle₁ : p₁.toPair.coeff ≤ k := by
            change circ ℂ a b₁ ≤ k
            rw [hsum] at hbounds
            lia
          have hle₂ : p₂.toPair.coeff ≤ k := by
            change circ ℂ a b₂ ≤ k
            rw [hsum] at hbounds
            lia
          have hsize₁ : reciprocalMeasure p₁ < m := by
            dsimp [reciprocalMeasure, p₁] at *
            lia
          have hsize₂ : reciprocalMeasure p₂ < m := by
            dsimp [reciprocalMeasure, p₂] at *
            lia
          refine growth_split_budget hbounds.1 hbounds.2.1 ?_
            (ih _ hsize₁ p₁ rfl hbounds.1 hle₁)
            (ih _ hsize₂ p₂ rfl hbounds.2.1 hle₂) ?_
          · simpa only [hsum] using hbounds.2.2.1
          · intro n _
            have hExtn := genericExt_nsmul_eq_zero hExt n n
            have hen₁ : eulerForm (ThreeArm p.width)
                (fun v ↦ (a v : ℤ)) (fun v ↦ ((n • b₁) v : ℤ)) = 0 := by
              simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, eulerForm_mul_right,
                he₁, mul_zero]
            have hen₂ : eulerForm (ThreeArm p.width)
                (fun v ↦ (a v : ℤ)) (fun v ↦ ((n • b₂) v : ℤ)) = 0 := by
              simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, eulerForm_mul_right,
                he₂, mul_zero]
            have h := circ_add_le_mul_of_genericExt_zero (hD a) hS hen₁ hen₂ hExtn
            simpa only [← smul_add, hsum] using h
    · have hne : semiInvariants ℂ a (eulerWeightRight b) ≠ ⊥ := by
        intro hz
        change 0 < finrank ℂ (semiInvariants ℂ a (eulerWeightRight b)) at hp
        rw [hz, finrank_bot] at hp
        lia
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨a₁, a₂, hsum, _, _, hw₁, hw₂, hExt, hlt₁, hlt₂⟩ :=
        exists_proper_genericExt_split_of_no_stable ha0 hs hs0 hA
      have he₁ : eulerForm (ThreeArm p.width)
          (fun v ↦ (a₁ v : ℤ)) (fun v ↦ (b v : ℤ)) = 0 := by
        rw [weight_eulerWeightRight] at hw₁
        lia
      have he₂ : eulerForm (ThreeArm p.width)
          (fun v ↦ (a₂ v : ℤ)) (fun v ↦ (b v : ℤ)) = 0 := by
        rw [weight_eulerWeightRight] at hw₂
        lia
      have hbounds := circ_source_add_split_bounds hR hDop hSop he₁ he₂ hExt
        (by simpa only [hsum] using hp)
      let p₁ : ThreeArmPair := ⟨p.width, a₁, b⟩
      let p₂ : ThreeArmPair := ⟨p.width, a₂, b⟩
      have hle₁ : p₁.toPair.coeff ≤ k := by
        change circ ℂ a₁ b ≤ k
        rw [hsum] at hbounds
        lia
      have hle₂ : p₂.toPair.coeff ≤ k := by
        change circ ℂ a₂ b ≤ k
        rw [hsum] at hbounds
        lia
      have hsize₁ : reciprocalMeasure p₁ < m := by
        dsimp [reciprocalMeasure, p₁] at *
        lia
      have hsize₂ : reciprocalMeasure p₂ < m := by
        dsimp [reciprocalMeasure, p₂] at *
        lia
      refine growth_split_budget hbounds.1 hbounds.2.1 ?_
        (ih _ hsize₁ p₁ rfl hbounds.1 hle₁)
        (ih _ hsize₂ p₂ rfl hbounds.2.1 hle₂) ?_
      · simpa only [hsum] using hbounds.2.2.1
      · intro n _
        simpa only [hsum] using circ_source_add_ray_le_mul hR hDop hSop he₁ he₂ hExt n

/-- Common DW spanning and the two genuine three-arm Cauchy calculations imply
P2. Generic splitting, termination, the coefficient budget, easy growth, and
terminal Euler degree identification are proved above. -/
theorem reciprocalReduction_of_horizontalDictionaries
    (hSpan : Spanning.AlgebraicallyClosedSincereSpanningInput.{0, 0, 0})
    (hInitial : InitialThreeArmRay) (hLR : TerminalThreeArmRay) :
    ReciprocalReduction := by
  intro k D B hk hSmall hTerminal
  refine ⟨(k - 1) * max 1 (max D B), ?_⟩
  intro T hTk
  have hT : 0 < lrStretch T.lam T.mu T.nu 1 := by lia
  obtain ⟨p, hreal⟩ := hInitial T hT
  have hcoeff : lrStretch T.lam T.mu T.nu 1 = p.toPair.coeff := by
    change lrStretch T.lam T.mu T.nu 1 = circ ℂ p.source p.target
    simpa only [one_smul] using hreal 1 (by lia)
  have hg := threeArm_rayGrowthUpperBound_of_terminal_bounds hSpan hLR hSmall hTerminal p
    (by lia) (by lia)
  apply lrDim_le_of_rayGrowthUpperBound hT
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn h1
  rw [hreal n h1]
  simpa only [← hcoeff, hTk] using hn

end StretchedLRFiniteness.Skeleton
