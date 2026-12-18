/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Inputs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Conditional three-arm dictionary -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

local instance {W : ℕ} (i j : ThreeArm W) : Decidable (threeArmRel i j) :=
  Classical.propDecidable _

/-- The companion's standard pair, including width zero. Arm indices are zero-based. -/
def LRTriple.standardPair (T : LRTriple) : ThreeArmPair where
  width := T.nu.rowLen 0
  source
    | .inl (a, j) =>
      if a = 0 then T.lam.colLen (T.nu.rowLen 0 - 1 - j.val)
      else if a = 1 then T.mu.colLen (T.nu.rowLen 0 - 1 - j.val)
      else T.nu.colLen 0 - T.nu.colLen j.val
    | .inr _ => T.nu.colLen 0
  target
    | .inl (_, j) => j.val
    | .inr _ => T.nu.rowLen 0

/-- The unique successor of an arm vertex. -/
def threeArmSuccessor {W : ℕ} (a : Fin 3) (j : Fin W) : ThreeArm W :=
  if h : j.val + 1 < W then .inl (a, ⟨j.val + 1, h⟩) else .inr ()

private theorem threeArmRel_iff {W : ℕ} (a : Fin 3) (j : Fin W) (v : ThreeArm W) :
    threeArmRel (.inl (a, j)) v ↔ v = threeArmSuccessor a j := by
  cases v with
  | inl v =>
    rcases v with ⟨b, k⟩
    simp only [threeArmRel, threeArmSuccessor]
    split_ifs with h
    · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      constructor <;> rintro ⟨ha, hk⟩ <;> constructor <;> lia
    · simp only [iff_false, not_and]
      intro _
      have := k.isLt
      lia
  | inr v =>
    cases v
    simp only [threeArmRel, threeArmSuccessor]
    split_ifs with h <;> have := j.isLt <;> lia

private theorem threeArm_arrow_card {W : ℕ} (i j : ThreeArm W) :
    Fintype.card (i ⟶ j) = if threeArmRel i j then 1 else 0 := by
  classical
  change Fintype.card (PLift (threeArmRel i j)) = _
  by_cases h : threeArmRel i j <;> simp [h]

/-- The standard target has character one on every arm vertex. -/
theorem standardPair_weight_arm (T : LRTriple) (a : Fin 3)
    (j : Fin T.standardPair.width) :
    eulerWeightRight T.standardPair.target (.inl (a, j)) = 1 := by
  classical
  rw [eulerWeightRight_apply]
  simp_rw [threeArm_arrow_card, threeArmRel_iff]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  change -(j.val : ℤ) + (T.standardPair.target (threeArmSuccessor a j) : ℤ) = 1
  unfold threeArmSuccessor
  split_ifs with h
  · change -(j.val : ℤ) + (j.val + 1 : ℕ) = 1
    push_cast
    ring
  · change -(j.val : ℤ) + (T.nu.rowLen 0 : ℤ) = 1
    have hj : j.val < T.nu.rowLen 0 := j.isLt
    have hh : ¬ j.val + 1 < T.nu.rowLen 0 := h
    lia

/-- The standard target has central character minus its width. -/
theorem standardPair_weight_center (T : LRTriple) :
    eulerWeightRight T.standardPair.target (.inr ()) = -(T.nu.rowLen 0 : ℤ) := by
  classical
  rw [eulerWeightRight_apply]
  have hc (j : ThreeArm T.standardPair.width) :
      Fintype.card ((Sum.inr () : ThreeArm T.standardPair.width) ⟶ j) = 0 := by
    rw [threeArm_arrow_card]
    simp [threeArmRel]
  simp_rw [hc]
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- The exact missing standard-pair calculation, only for positive triples and scales.
It includes no positivity, conjugation, spanning, or finite-dimensionality premise. -/
def StandardPairMultiplicity : Prop :=
  ∀ T : LRTriple, 0 < lrStretch T.lam T.mu T.nu 1 →
    ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → T.biStretch M N =
      circ ℂ (M • T.standardPair.source) (N • T.standardPair.target)

/-- Conjugating all three diagrams preserves the ordinary LR coefficient. -/
def LRConjugation : Prop :=
  ∀ lam mu nu : YoungDiagram,
    Nat.card (TauCeti.LRTableau lam nu mu) =
      Nat.card (TauCeti.LRTableau lam.transpose nu.transpose mu.transpose)

@[simp] theorem stretch_one (D : YoungDiagram) : D.stretch 1 = D := by
  apply YoungDiagram.rowLen_injective
  funext i
  simp

@[simp] theorem repeatRows_one (D : YoungDiagram) : repeatRows 1 D = D := by
  simp [repeatRows]

/-- Each letter occurs at most once in a column, so the content fits the outer width. -/
theorem lrTableau_content_width {lam mu nu : YoungDiagram}
    (S : TauCeti.LRTableau lam nu mu) : mu.rowLen 0 ≤ nu.rowLen 0 := by
  classical
  have hc : S.1.content 0 = mu.rowLen 0 := congrFun S.2.1 0
  rw [← hc, TauCeti.SkewSemistandardYoungTableau.content_apply]
  apply (Finset.card_le_card_of_injOn Prod.snd
    (t := Finset.range (nu.rowLen 0)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro c hc
    have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
    exact Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
      (nu.rowLen_anti 0 c.1 (Nat.zero_le _)))
  · intro c hc d hd he
    have hc' := Finset.mem_filter.mp hc
    have hd' := Finset.mem_filter.mp hd
    have hc0 := (Finset.mem_sdiff.mp hc'.1).2
    have hd0 := (Finset.mem_sdiff.mp hd'.1).2
    have hcnu := (Finset.mem_sdiff.mp hc'.1).1
    have hdnu := (Finset.mem_sdiff.mp hd'.1).1
    apply Prod.ext _ he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hlt := S.1.col_strict h (by simpa using hc0) (by simpa [he] using hdnu)
      have hdz : S.1 d.1 c.2 = 0 := by rw [he]; exact hd'.2
      rw [hdz] at hlt
      exact Nat.not_lt_zero _ hlt
    · have hlt := S.1.col_strict h (by simpa using hd0) (by rw [← he]; exact hcnu)
      have hcz : S.1 c.1 d.2 = 0 := by rw [← he]; exact hc'.2
      rw [hcz] at hlt
      exact Nat.not_lt_zero _ hlt

/-- The lattice-word condition bounds the number of content rows by the outer rank. -/
theorem lrTableau_content_rank {lam mu nu : YoungDiagram}
    (S : TauCeti.LRTableau lam nu mu) : mu.colLen 0 ≤ nu.colLen 0 := by
  classical
  by_contra! h
  have hp : 0 < mu.rowLen (nu.colLen 0) :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
  have hc := congrFun S.2.1 (nu.colLen 0)
  rw [TauCeti.SkewSemistandardYoungTableau.content_apply] at hc
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (hp.trans_eq hc.symm)
  have hs := Finset.mem_filter.mp hij
  have hi := YoungDiagram.lt_colLen_zero_of_mem (Finset.mem_sdiff.mp hs.1).1
  have he := S.entry_le i j
  simp only [hs.2] at he
  lia

/-- Positivity supplies the two rectangle bounds and the LR size equality. -/
theorem lrTriple_bounds (T : LRTriple) (hT : 0 < lrStretch T.lam T.mu T.nu 1) :
    T.lam ≤ T.nu ∧ T.mu.rowLen 0 ≤ T.nu.rowLen 0 ∧
      T.mu.colLen 0 ≤ T.nu.colLen 0 ∧ T.nu.card = T.lam.card + T.mu.card := by
  have hp : 0 < Nat.card (TauCeti.LRTableau T.lam T.nu T.mu) := by
    simpa [lrStretch] using hT
  obtain ⟨S⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨S.1.le, lrTableau_content_width S, lrTableau_content_rank S, S.card_eq⟩

/-- The two input shapes fit inside the rectangle determined by the output. -/
structure LRTriple.FitsRectangle (T : LRTriple) : Prop where
  lamWidth : T.lam.rowLen 0 ≤ T.nu.rowLen 0
  lamHeight : T.lam.colLen 0 ≤ T.nu.colLen 0
  muWidth : T.mu.rowLen 0 ≤ T.nu.rowLen 0
  muHeight : T.mu.colLen 0 ≤ T.nu.colLen 0

/-- A unit tableau supplies the rectangle bounds used in the three-arm calculation. -/
theorem LRTriple.fitsRectangle_of_pos (T : LRTriple) (hT : 0 < lrStretch T.lam T.mu T.nu 1) :
    T.FitsRectangle := by
  obtain ⟨hl, hw, hm, _⟩ := lrTriple_bounds T hT
  exact ⟨YoungDiagram.rowLen_le_of_le hl 0, YoungDiagram.colLen_le_of_le hl 0, hw, hm⟩

/-- The standard arms increase from the leaf to the center, including rank-zero vertices. -/
theorem LRTriple.FitsRectangle.source_monotone {T : LRTriple}
    (hT : T.FitsRectangle)
    (a : Fin 3) :
    Monotone (fun j : Fin T.standardPair.width ↦ T.standardPair.source (.inl (a, j))) ∧
      ∀ j, T.standardPair.source (.inl (a, j)) ≤ T.standardPair.source (.inr ()) := by
  constructor
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    simp only [LRTriple.standardPair]
    split_ifs
    · exact T.lam.colLen_anti _ _ (Nat.sub_le_sub_left hij' _)
    · exact T.mu.colLen_anti _ _ (Nat.sub_le_sub_left hij' _)
    · exact Nat.sub_le_sub_left (T.nu.colLen_anti _ _ hij) _
  · intro j
    simp only [LRTriple.standardPair]
    split_ifs
    · exact (T.lam.colLen_anti _ _ (Nat.zero_le _)).trans
        hT.lamHeight
    · exact (T.mu.colLen_anti _ _ (Nat.zero_le _)).trans hT.muHeight
    · exact Nat.sub_le _ _

@[simp] theorem transpose_repeatRows (M : ℕ) (D : YoungDiagram) :
    (repeatRows M D).transpose = D.transpose.stretch M := by
  simp [repeatRows]

@[simp] theorem biStretch_one_left (T : LRTriple) (N : ℕ) :
    T.biStretch 1 N = lrStretch T.lam T.mu T.nu N := by
  simp [LRTriple.biStretch]

/-- The reciprocal LR ray requires exactly the stated conjugation identity. -/
theorem biStretch_one_right (hconj : LRConjugation) (T : LRTriple) (M : ℕ) :
    T.biStretch M 1 = lrStretch T.lam.transpose T.mu.transpose T.nu.transpose M := by
  simpa [LRTriple.biStretch, lrStretch] using
    hconj (repeatRows M T.lam) (repeatRows M T.mu) (repeatRows M T.nu)

/-- A nonzero complete Euler character space gives perpendicularity by King and
Schofield's Ext criterion. No global determinantal spanning or sincerity is used. -/
theorem isPositivePair_of_semiInvariants_ne_bot
    {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {α β : Q → ℕ} (h : semiInvariants ℂ α (eulerWeightRight β) ≠ ⊥) :
    IsPositivePair α β := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hg : MvPolynomial.Generically ℂ fun x : RepVar α → ℂ ↦
      IsSemistable (eulerWeightRight β) ((arrowCoords α α ℂ).symm x) := by
    refine ⟨f, hf0, fun x hx ↦ ?_⟩
    apply isSemistable_of_eval_ne_zero hf
    simpa only [LinearEquiv.apply_symm_apply] using hx
  have hE : genericExt α β ℂ = 0 := by
    apply genericExt_eq_zero_of_generically_subrep_weight_nonpos
    apply hg.mono
    intro x hx U
    simpa only [weight_eulerWeightRight] using hx U
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically ℂ
    (fun x : RepVar α → ℂ ↦ MvPolynomial.eval x f ≠ 0) from
      ⟨f, hf0, fun _ hx ↦ hx⟩).exists_point
  have hw := weight_eq_zero_of_eval_ne_zero hf ((arrowCoords α α ℂ).symm x)
    (by simpa only [LinearEquiv.apply_symm_apply] using hx)
  rw [weight_eulerWeightRight] at hw
  have he := genericHom_sub_genericExt α β ℂ
  constructor <;> lia

/-- Positive circle finrank is enough for the King/Ext argument, even before a
separate finite-dimensionality theorem is available. -/
theorem isPositivePair_of_circ_pos
    {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {α β : Q → ℕ} (h : 0 < circ ℂ α β) : IsPositivePair α β := by
  apply isPositivePair_of_semiInvariants_ne_bot
  intro he
  simp only [circ] at h
  rw [he] at h
  simp at h

@[simp] theorem one_smul_dimension {Q : Type} (α : Q → ℕ) : (1 : ℕ) • α = α := by
  funext v
  change 1 * α v = α v
  exact one_mul _

/-- The two source-side specializations give both fields of `LRRealization`. -/
theorem lrRealization_of_biStretch
    (hconj : LRConjugation) (T : LRTriple) (p : ThreeArmPair)
    (h : ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      T.biStretch M N = circ ℂ (M • p.source) (N • p.target)) :
    LRRealization p.toPair T := by
  change (∀ N : ℕ, 1 ≤ N → lrStretch T.lam T.mu T.nu N =
    circ ℂ p.source (N • p.target)) ∧
    (∀ M : ℕ, 1 ≤ M → lrStretch T.lam.transpose T.mu.transpose T.nu.transpose M =
      circ ℂ (M • p.source) p.target)
  constructor
  · intro N hN
    have he := h 1 N le_rfl hN
    rw [one_smul_dimension] at he
    simpa only [biStretch_one_left] using he
  · intro M hM
    rw [← biStretch_one_right hconj T M]
    have he := h M 1 hM le_rfl
    rw [one_smul_dimension] at he
    exact he

/-- Conditional P1, with exactly the standard-pair multiplicity and LR conjugation inputs. -/
theorem threeArmDictionary_of_standardPairMultiplicity
    (hmult : StandardPairMultiplicity) (hconj : LRConjugation) : ThreeArmDictionary := by
  intro T hT
  have h := hmult T hT
  refine ⟨T.standardPair, ?_, lrRealization_of_biStretch hconj T T.standardPair h, h⟩
  apply isPositivePair_of_circ_pos
  have h11 := h 1 1 le_rfl le_rfl
  simp only [one_smul_dimension, biStretch_one_left] at h11
  rw [← h11]
  simpa using hT

section ScalarGauges

private theorem scale_monomial {σ : Type*} (w : σ → ℕ) (u : ℂ)
    (d : σ →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval (fun x ↦ MvPolynomial.C (u ^ w x) * MvPolynomial.X x)
      (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d (u ^ (d.sum fun x n ↦ w x * n) * c) := by
  classical
  rw [MvPolynomial.aeval_monomial]
  simp only [MvPolynomial.algebraMap_eq, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib]
  simp only [← map_pow, ← map_prod, ← pow_mul]
  rw [MvPolynomial.monomial_eq]
  simp only [MvPolynomial.C_mul, Finsupp.prod, Finsupp.sum]
  rw [Finset.prod_pow_eq_pow_sum]
  ring

private theorem coeff_scale {σ : Type*} (w : σ → ℕ) (u : ℂ)
    (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (MvPolynomial.aeval (fun x ↦ MvPolynomial.C (u ^ w x) * MvPolynomial.X x) p).coeff d =
      u ^ (d.sum fun x n ↦ w x * n) * p.coeff d := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, MvPolynomial.coeff_sum, scale_monomial, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ p.support
  · simp [eq_comm, hd]
  · simp [eq_comm, hd, MvPolynomial.notMem_support_iff.mp hd]

variable {Q : Type} [Fintype Q] [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α : Q → ℕ}

private def scalarGauge (h : Q → ℕ) (u : ℂˣ) :
    GaugeGroup ℂ Q (fun i ↦ Fin (α i) → ℂ) :=
  fun i ↦ LinearEquiv.smulOfUnit (u ^ h i)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem scalarGauge_coords (h : Q → ℕ) (w : RepVar α → ℕ)
    (hw : ∀ a : RepVar α, h a.1.1 = h a.1.2.1 + w a)
    (u : ℂˣ) (x : RepVar α → ℂ) (a : RepVar α) :
    inverseGaugeCoords α (scalarGauge h u) x a = (u : ℂ) ^ w a * x a := by
  let A : CoordRep ℂ Q α := (arrowCoords α α ℂ).symm x
  have hx : arrowCoords α α ℂ A = x := (arrowCoords α α ℂ).apply_symm_apply x
  rw [← hx, inverseGaugeCoords_apply]
  change LinearMap.toMatrix'
    (((scalarGauge (α := α) h u)⁻¹ • A) a.1.1 a.1.2.1 a.1.2.2) a.2.1 a.2.2 = _
  have he : (((scalarGauge (α := α) h u)⁻¹ • A) a.1.1 a.1.2.1 a.1.2.2) =
      ((u : ℂ) ^ w a) • A a.1.1 a.1.2.1 a.1.2.2 := by
    apply LinearMap.ext
    intro v
    change (((u ^ h a.1.2.1)⁻¹ : ℂˣ) : ℂ) •
      A a.1.1 a.1.2.1 a.1.2.2 (((u ^ h a.1.1 : ℂˣ) : ℂ) • v) = _
    rw [map_smul, smul_smul]
    have hp : (u ^ h a.1.2.1)⁻¹ * u ^ h a.1.1 = u ^ w a := by
      rw [hw a, pow_add]
      simp
    rw [← Units.val_mul, hp, Units.val_pow_eq_pow_val]
    rfl
  rw [he]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
  rfl

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem scalarGauge_char (h : Q → ℕ) (θ : Q → ℤ) (u : ℂˣ) :
    weightCharacter θ (scalarGauge (α := α) h u) =
      u ^ (∑ i, (h i : ℤ) * θ i * (α i : ℤ)) := by
  classical
  have hd (i : Q) : LinearEquiv.det (scalarGauge (α := α) h u i) =
      u ^ (h i * α i) := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    have he : (scalarGauge (α := α) h u i).toLinearMap =
        ((u ^ h i : ℂˣ) : ℂ) • LinearMap.id := by
      ext v
      rfl
    rw [he]
    simp [LinearMap.det_smul, pow_mul]
  simp only [weightCharacter, hd]
  simp_rw [← zpow_natCast, ← zpow_mul]
  have he (i : Q) : ((h i * α i : ℕ) : ℤ) * θ i =
      (h i : ℤ) * θ i * (α i : ℤ) := by push_cast; ring
  simp_rw [he]
  have hz' (s : Finset Q) :
      (∏ i ∈ s, u ^ ((h i : ℤ) * θ i * (α i : ℤ))) =
        u ^ (∑ i ∈ s, (h i : ℤ) * θ i * (α i : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, zpow_add]
  exact hz' _

private theorem scalarGauge_pullback (h : Q → ℕ) (w : RepVar α → ℕ)
    (hw : ∀ a : RepVar α, h a.1.1 = h a.1.2.1 + w a)
    (u : ℂˣ) (p : MvPolynomial (RepVar α) ℂ) :
    polynomialGaugePullback α (scalarGauge h u) p =
      MvPolynomial.aeval (fun a ↦ MvPolynomial.C ((u : ℂ) ^ w a) *
        MvPolynomial.X a) p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_polynomialGaugePullback]
  change MvPolynomial.aeval _ p = MvPolynomial.aeval x (MvPolynomial.aeval _ p)
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y : RepVar α → ℂ ↦ MvPolynomial.aeval y p)
  funext a
  simp [scalarGauge_coords h w hw]

/-- Scalar gauges fix the weighted degree of every monomial of a semi-invariant. -/
theorem monomial_weight_of_semiInvariant (h : Q → ℕ) (w : RepVar α → ℕ)
    (hw : ∀ a : RepVar α, h a.1.1 = h a.1.2.1 + w a)
    {θ : Q → ℤ} {p : MvPolynomial (RepVar α) ℂ}
    (hp : p ∈ semiInvariants ℂ α θ) {d : RepVar α →₀ ℕ} (hd : p.coeff d ≠ 0) :
    ((d.sum (fun a n ↦ w a * n) : ℕ) : ℤ) = ∑ i, (h i : ℤ) * θ i * (α i : ℤ) := by
  have he (u : ℂˣ) : (u : ℂ) ^ (d.sum fun a n ↦ w a * n) =
      ((u ^ (∑ i, (h i : ℤ) * θ i * (α i : ℤ)) : ℂˣ) : ℂ) := by
    have he := congrArg (fun p : MvPolynomial (RepVar α) ℂ ↦ p.coeff d)
      (hp (scalarGauge h u))
    rw [scalarGauge_pullback h w hw, coeff_scale w (u : ℂ) p d, MvPolynomial.coeff_smul,
      scalarGauge_char] at he
    exact mul_right_cancel₀ hd he
  have h2 := he (Units.mk0 (2 : ℂ) (by norm_num))
  have hc : (2 : ℂ) ^ ((d.sum (fun a n ↦ w a * n) : ℕ) : ℤ) =
      (2 : ℂ) ^ (∑ i, (h i : ℤ) * θ i * (α i : ℤ)) := by
    simpa only [Units.val_mk0, Units.val_zpow_eq_zpow_val, zpow_natCast] using h2
  have hr : (2 : ℝ) ^ ((d.sum (fun a n ↦ w a * n) : ℕ) : ℤ) =
      (2 : ℝ) ^ (∑ i, (h i : ℤ) * θ i * (α i : ℤ)) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using hc
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hr

end ScalarGauges

/-- The upstream subtree of the outgoing edge at `(a,j)`. -/
def threeArmPrefix {W : ℕ} (a : Fin 3) (j : Fin W) : ThreeArm W → ℕ
  | .inl (b, k) => if b = a ∧ k.val ≤ j.val then 1 else 0
  | .inr _ => 0

/-- The variable indicator of one arrow block; its head and tail sizes may differ. -/
def threeArmBlockWeight {W : ℕ} {α : ThreeArm W → ℕ}
    (a : Fin 3) (j : Fin W) (x : RepVar α) : ℕ :=
  if x.1.1 = .inl (a, j) then 1 else 0

private theorem threeArmPrefix_relation {W : ℕ} (a : Fin 3) (j : Fin W)
    {u v : ThreeArm W} (h : threeArmRel u v) :
    threeArmPrefix a j u = threeArmPrefix a j v + if u = .inl (a, j) then 1 else 0 := by
  rcases u with ⟨b, k⟩ | u <;> rcases v with ⟨c, l⟩ | v
  · rcases h with ⟨rfl, hk⟩
    simp only [threeArmPrefix, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> simp_all only <;> lia
  · have hk : k.val + 1 = W := h
    simp only [threeArmPrefix, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
    have hj := j.isLt
    split_ifs <;> simp_all only <;> lia
  · exact h.elim
  · exact h.elim

/-- The signed edge degree is defined before any conversion to natural numbers. -/
def threeArmEdgeDegree {W : ℕ} (α : ThreeArm W → ℕ) (θ : ThreeArm W → ℤ)
    (a : Fin 3) (j : Fin W) : ℤ :=
  ∑ v, (threeArmPrefix a j v : ℤ) * θ v * (α v : ℤ)

/-- Scalar gauges on upstream subtrees fix every arrow-block degree. This works
with empty arrow-entry blocks and zero-dimensional vertices. -/
theorem threeArm_monomial_blockDegree {W : ℕ} {α : ThreeArm W → ℕ}
    {θ : ThreeArm W → ℤ} {p : MvPolynomial (RepVar α) ℂ}
    (hp : p ∈ semiInvariants ℂ α θ) {d : RepVar α →₀ ℕ} (hd : p.coeff d ≠ 0)
    (a : Fin 3) (j : Fin W) :
    ((d.sum (fun x n ↦ threeArmBlockWeight a j x * n) : ℕ) : ℤ) =
      threeArmEdgeDegree α θ a j := by
  apply monomial_weight_of_semiInvariant (threeArmPrefix a j) (threeArmBlockWeight a j)
    (fun x ↦ ?_) hp hd
  exact threeArmPrefix_relation a j x.1.2.2.down

/-- A nonzero semi-invariant lies in a single multihomogeneous piece for the
actual dependent arrow-entry blocks. -/
theorem threeArm_isWeightedHomogeneous {W : ℕ} {α : ThreeArm W → ℕ}
    {θ : ThreeArm W → ℤ} {p : MvPolynomial (RepVar α) ℂ}
    (hp : p ∈ semiInvariants ℂ α θ) (a : Fin 3) (j : Fin W) :
    MvPolynomial.IsWeightedHomogeneous (threeArmBlockWeight a j) p
      (threeArmEdgeDegree α θ a j).toNat := by
  intro d hd
  have he := threeArm_monomial_blockDegree hp hd a j
  have ht := congrArg Int.toNat he
  simpa only [Int.toNat_natCast, Finsupp.weight,
    LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply,
    smul_eq_mul, mul_comm] using ht

/-- The cut-gauge formula is the cumulative signed arm weight. -/
theorem threeArmEdgeDegree_eq_sum {W : ℕ} (α : ThreeArm W → ℕ)
    (θ : ThreeArm W → ℤ) (a : Fin 3) (j : Fin W) :
    threeArmEdgeDegree α θ a j =
      ∑ k : Fin W, if k.val ≤ j.val then θ (.inl (a, k)) * (α (.inl (a, k)) : ℤ)
        else 0 := by
  classical
  simp [threeArmEdgeDegree, threeArmPrefix, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, ite_and]

/-- Scaling target dimensions scales the Euler character pointwise. -/
theorem eulerWeightRight_smul {Q : Type} [Fintype Q] [Quiver Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (β : Q → ℕ) (N : ℕ) (v : Q) :
    eulerWeightRight (N • β) v = (N : ℤ) * eulerWeightRight β v := by
  simp only [eulerWeightRight_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
    mul_add, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem colLen_repeatRows (M : ℕ) (D : YoungDiagram) (j : ℕ) :
    (repeatRows M D).colLen j = M * D.colLen j := by
  simp [repeatRows]

@[simp] theorem transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ :=
  YoungDiagram.transposeOrderIso.map_bot

@[simp] theorem stretch_bot (N : ℕ) : (⊥ : YoungDiagram).stretch N = ⊥ := by
  apply YoungDiagram.rowLen_injective
  funext i
  simp

private theorem eq_bot_of_width_zero {D : YoungDiagram} (h : D.rowLen 0 = 0) : D = ⊥ := by
  apply YoungDiagram.rowLen_injective
  funext i
  have hi := D.rowLen_anti 0 i (Nat.zero_le _)
  simpa only [YoungDiagram.rowLen_bot] using Nat.eq_zero_of_le_zero (hi.trans_eq h)

/-- A positive triple of width zero is exactly the empty triple. -/
theorem lrTriple_empty_of_width_zero (T : LRTriple)
    (hT : 0 < lrStretch T.lam T.mu T.nu 1) (hW : T.nu.rowLen 0 = 0) :
    T.lam = ⊥ ∧ T.mu = ⊥ ∧ T.nu = ⊥ := by
  obtain ⟨hl, hm, _, _⟩ := lrTriple_bounds T hT
  have hn := eq_bot_of_width_zero hW
  have hl' : T.lam = ⊥ := le_bot_iff.mp (hn ▸ hl)
  exact ⟨hl', eq_bot_of_width_zero (Nat.eq_zero_of_le_zero (hm.trans_eq hW)), hn⟩

/-- The empty-triple simultaneous formula is unconditional, including zero scales. -/
theorem standardPair_empty_multiplicity (M N : ℕ) :
    (LRTriple.mk ⊥ ⊥ ⊥).biStretch M N =
      circ ℂ (M • (LRTriple.mk ⊥ ⊥ ⊥).standardPair.source)
        (N • (LRTriple.mk ⊥ ⊥ ⊥).standardPair.target) := by
  have hb : (N • (LRTriple.mk ⊥ ⊥ ⊥).standardPair.target) = 0 := by
    funext v
    rcases v with ⟨a, j⟩ | v
    · have hj : j.val < 0 := by
        simpa only [LRTriple.standardPair, YoungDiagram.rowLen_bot] using j.isLt
      lia
    · change N * (⊥ : YoungDiagram).rowLen 0 = 0
      simp
  have hw : eulerWeightRight
      (0 : ThreeArm (LRTriple.mk ⊥ ⊥ ⊥).standardPair.width → ℕ) = 0 := by
    funext v
    simp [eulerWeightRight_apply]
  rw [circ, hb, hw]
  have hf := finrank_semiInvariants_zero (k := ℂ)
    (Q := ThreeArm (LRTriple.mk ⊥ ⊥ ⊥).standardPair.width)
    (α := M • (LRTriple.mk ⊥ ⊥ ⊥).standardPair.source)
    (h := threeArmHeight) (threeArmQuiver _).increasing
  rw [hf]
  simp [LRTriple.biStretch, repeatRows, lrStretch]

end StretchedLRFiniteness.Skeleton
