/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# Comparison of fixed-dimension Schofield spans

## Main declarations

* `schofieldPolyLeft_span_eq`: the source span is independent of the index identification.
* `source_span_of_supported_weight_rigid`: existential spanning with a unique target dimension.
* `source_span_of_sincere_acyclic`: a concrete numerical case of that criterion.
* `schofieldPolyLeft_opCoordRep`: opposite source and original target polynomials agree up to sign.
* `targetDeterminantalSpanningInput_of_source_opposite`: target spanning from opposite source spans.
* `SupportedDeterminantSpanComparison`: the isolated remaining dimension comparison.
* `exists_circ_deleteVertex_of_zero_target_of_comparison`: the resulting conditional deletion.

Source: companion `sec:prelim` and `models-proposition-1`; DW Theorem 2.3 and
Remark 2.4. Supported equality identifies complete weight spaces, but does not in
itself identify determinant spans. Any extra dimension comparison used below is
an explicit hypothesis.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ}

/-- Changing the identification of rows and columns only multiplies by a fixed sign. -/
theorem schofieldPolyLeft_changeIndex [Infinite k]
    (τ σ : AIdx a b ≃ VIdx a b) :
    ∃ c : k, c ≠ 0 ∧ ∀ B : CoordRep k Q b,
      schofieldPolyLeft σ B = c • schofieldPolyLeft τ B := by
  classical
  let p : Equiv.Perm (AIdx a b) := σ.trans τ.symm
  refine ⟨(Equiv.Perm.sign p : ℤ), ?_, fun B ↦ ?_⟩
  · exact ((Equiv.Perm.sign p).isUnit.map (Int.castRingHom k)).ne_zero
  · apply MvPolynomial.funext
    intro x
    let A : CoordRep k Q a := (arrowCoords a a k).symm x
    have hx : arrowCoords a a k A = x := LinearEquiv.apply_symm_apply _ x
    rw [← hx, MvPolynomial.smul_eval, eval_schofieldPolyLeft, eval_schofieldPolyLeft]
    have he : (diffMatrix A B).submatrix id σ =
        ((diffMatrix A B).submatrix id τ).submatrix id p := by
      ext i j
      simp [p]
    simp only [schofieldDet, he, Matrix.det_permute']

/-- The subspace spanned by source determinants does not depend on the square-index choice. -/
theorem schofieldPolyLeft_span_eq [Infinite k]
    (τ σ : AIdx a b ≃ VIdx a b) :
    Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft σ B) := by
  have hle (τ σ : AIdx a b ≃ VIdx a b) :
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft σ B) ≤
        Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) := by
    obtain ⟨c, _, hc⟩ := schofieldPolyLeft_changeIndex (k := k) τ σ
    apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    change schofieldPolyLeft σ B ∈ _
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self B))
  exact le_antisymm (hle σ τ) (hle τ σ)

/-- A sufficient numerical condition for prescribing the target dimension.
It is stronger than equality of the two supported weights: that equality must
uniquely determine `b` among all nonnegative dimension vectors. -/
def SupportedWeightRigid (a b : Q → ℕ) : Prop :=
  ∀ γ : Q → ℕ, (∀ i, a i ≠ 0 → eulerWeightRight b i = eulerWeightRight γ i) → γ = b

/-- Under supported weight rigidity, existential spanning gives the prescribed source span. -/
theorem source_span_of_supported_weight_rigid [Infinite k]
    (hD : DeterminantalSpanning k a) (hr : SupportedWeightRigid a b)
    (τ : AIdx a b ≃ VIdx a b) :
    semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) := by
  by_cases hz : semiInvariants k a (eulerWeightRight b) = ⊥
  · refine le_antisymm (hz.le.trans bot_le) (Submodule.span_le.mpr ?_)
    rintro _ ⟨B, rfl⟩
    exact schofieldPolyLeft_mem_semiInvariants τ B
  · obtain ⟨γ, σ, hw, hs⟩ := hD _ hz
    have hγ := hr γ hw
    subst γ
    exact hs.trans (schofieldPolyLeft_span_eq σ τ)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Reverse arrows and transpose matrix entries in the arrow term of the Hom complex. -/
def oppositeArrowIndexEquiv (a b : Q → ℕ) :
    AIdx a b ≃ AIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) where
  toFun x := ⟨⟨Opposite.op x.1.2.1, Opposite.op x.1.1, x.1.2.2.op⟩, x.2.2, x.2.1⟩
  invFun x := ⟨⟨x.1.2.1.unop, x.1.1.unop, x.1.2.2.unop⟩, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Transpose matrix entries in the vertex term of the Hom complex. -/
def oppositeVertexIndexEquiv (a b : Q → ℕ) :
    VIdx a b ≃ VIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) where
  toFun x := ⟨Opposite.op x.1, x.2.2, x.2.1⟩
  invFun x := ⟨x.1.unop, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Transpose all arrow maps to obtain a representation of the opposite quiver. -/
def opCoordRep (A : CoordRep k Q a) : CoordRep k Qᵒᵖ (fun i ↦ a i.unop) :=
  fun i j f ↦ transposeCoordMap (A j.unop i.unop f.unop)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem unopCoordRep_opCoordRep (A : CoordRep k Q a) :
    unopCoordRep (opCoordRep A) = A := by
  ext i j f
  simp [unopCoordRep, opCoordRep, transposeCoordMap]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
@[simp] theorem opCoordRep_unopCoordRep
    (A : CoordRep k Qᵒᵖ (fun i ↦ a i.unop)) : opCoordRep (unopCoordRep A) = A := by
  ext i j f
  simp [unopCoordRep, opCoordRep, transposeCoordMap]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Reversal and transposition negate the differential; the row/column roles are retained. -/
theorem diffMatrix_opCoordRep (A : CoordRep k Q a) (B : CoordRep k Q b) :
    (diffMatrix (opCoordRep B) (opCoordRep A)).submatrix
      (oppositeArrowIndexEquiv a b) (oppositeVertexIndexEquiv a b) = -diffMatrix A B := by
  classical
  ext r c
  let δ : VIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) → k :=
    Pi.single (oppositeVertexIndexEquiv a b c) 1
  have hs (z : VIdx a b) :
      δ (oppositeVertexIndexEquiv a b z) = (Pi.single c (1 : k) : VIdx a b → k) z := by
    simp only [δ, Pi.single_apply, (oppositeVertexIndexEquiv a b).injective.eq_iff]
  simp only [diffMatrix, coordinateDifferential_eq, opCoordRep, transposeCoordMap,
    LinearMap.toMatrix'_toLin']
  change (∑ t, LinearMap.toMatrix' (A r.1.1 r.1.2.1 r.1.2.2) t r.2.2 *
      δ (oppositeVertexIndexEquiv a b ⟨r.1.2.1, r.2.1, t⟩)) -
    (∑ t, δ (oppositeVertexIndexEquiv a b ⟨r.1.1, t, r.2.2⟩) *
        LinearMap.toMatrix' (B r.1.1 r.1.2.1 r.1.2.2) r.2.1 t) = _
  simp only [hs, Matrix.neg_apply, LinearMap.toMatrix'_apply, matrixDifferential,
    LinearMap.coe_mk, AddHom.coe_mk, neg_sub]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro t _ <;> exact mul_comm _ _

/-- The square-index identification induced by reversal of the Hom complex. -/
def oppositeSchofieldIndex (τ : AIdx a b ≃ VIdx a b) :
    AIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) ≃
      VIdx (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ a i.unop) :=
  ((oppositeArrowIndexEquiv a b).symm.trans τ).trans (oppositeVertexIndexEquiv a b)

/-- Opposite-quiver determinants agree up to the fixed sign of the negated differential. -/
theorem schofieldDet_opCoordRep (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    schofieldDet (oppositeSchofieldIndex τ) (opCoordRep B) (opCoordRep A) =
      (-1 : k) ^ Fintype.card (AIdx a b) * schofieldDet τ A B := by
  classical
  have he : ((diffMatrix (opCoordRep B) (opCoordRep A)).submatrix id
      (oppositeSchofieldIndex τ)).submatrix
        (oppositeArrowIndexEquiv a b) (oppositeArrowIndexEquiv a b) =
      -(diffMatrix A B).submatrix id τ := by
    ext i j
    have hh := congrFun (congrFun (diffMatrix_opCoordRep A B) i) (τ j)
    simpa [oppositeSchofieldIndex] using hh
  rw [schofieldDet, ← Matrix.det_submatrix_equiv_self (oppositeArrowIndexEquiv a b), he,
    Matrix.det_neg]
  rfl

/-- The source determinant on the opposite quiver is the transposed target determinant,
with the uniform sign coming from negating the Hom differential. -/
theorem schofieldPolyLeft_opCoordRep [Infinite k] (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) :
    schofieldPolyLeft (oppositeSchofieldIndex τ) (opCoordRep A) =
      ((-1 : k) ^ Fintype.card (AIdx a b)) •
        MvPolynomial.rename (oppositeRepVarEquiv b) (schofieldPolyRight τ A) := by
  refine MvPolynomial.funext fun x ↦ ?_
  let B : CoordRep k Qᵒᵖ (fun i ↦ b i.unop) := (arrowCoords _ _ k).symm x
  have hx : arrowCoords _ _ k B = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, eval_schofieldPolyLeft, MvPolynomial.smul_eval, eval_rename_opposite,
    eval_schofieldPolyRight]
  rw [← opCoordRep_unopCoordRep B, schofieldDet_opCoordRep]
  simp only [unopCoordRep_opCoordRep]

/-- A fixed source span on the opposite quiver gives the prescribed target span.
There is no additional target-side invariant-theory hypothesis. -/
theorem target_span_of_source_span_opposite [Infinite k]
    (τ : AIdx a b ≃ VIdx a b)
    (hs : semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop)
        (eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop)) =
      Submodule.span k (Set.range fun A : CoordRep k Qᵒᵖ (fun i ↦ a i.unop) ↦
        schofieldPolyLeft (oppositeSchofieldIndex τ) A)) :
    semiInvariants k b (coordLeftEulerWeight a) =
      Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A) := by
  classical
  apply le_antisymm
  · intro p hp
    have hq := rename_mem_semiInvariants_opposite hp
    have hw : (fun i : Qᵒᵖ ↦ -coordLeftEulerWeight a i.unop) =
        eulerWeightRight (fun i : Qᵒᵖ ↦ a i.unop) :=
      funext fun i ↦ (eulerWeightRight_op a i.unop).symm
    rw [hw, hs] at hq
    let e := (MvPolynomial.renameEquiv k (oppositeRepVarEquiv b)).symm.toLinearEquiv
    have hmap := Submodule.mem_map_of_mem (f := e.toLinearMap) hq
    have heq (r : MvPolynomial (RepVar b) k) :
        e (MvPolynomial.rename (oppositeRepVarEquiv b) r) = r :=
      (MvPolynomial.renameEquiv k (oppositeRepVarEquiv b)).symm_apply_apply r
    change e (MvPolynomial.rename (oppositeRepVarEquiv b) p) ∈ _ at hmap
    rw [heq p] at hmap
    apply (show (Submodule.span k (Set.range fun A :
        CoordRep k Qᵒᵖ (fun i ↦ a i.unop) ↦
          schofieldPolyLeft (oppositeSchofieldIndex τ) A)).map e.toLinearMap ≤
        Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A)
        from ?_) hmap
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨A, rfl⟩, rfl⟩
    change e (schofieldPolyLeft (oppositeSchofieldIndex τ) A) ∈ _
    rw [← opCoordRep_unopCoordRep A, schofieldPolyLeft_opCoordRep, map_smul, heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_le.mpr
    rintro _ ⟨A, rfl⟩
    exact schofieldPolyRight_mem_semiInvariants τ A

/-- Opposite source spanning discharges the target spanning proposition. -/
theorem targetDeterminantalSpanningInput_of_source_opposite [Infinite k]
    (hS : SourceDeterminantalSpanningInput k Qᵒᵖ) : TargetDeterminantalSpanningInput k Q :=
  fun _ _ τ ↦ target_span_of_source_span_opposite τ (hS _ _ _)

/-- On an acyclic quiver, the full right Euler weight uniquely determines a dimension vector. -/
theorem eulerWeightRight_injective_of_acyclic {height : Q → ℕ} (hQ : IsAcyclicBy height) :
    Function.Injective (eulerWeightRight (Q := Q)) := by
  classical
  intro b γ he
  by_contra hbγ
  let S := Finset.univ.filter fun i ↦ b i ≠ γ i
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbγ
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image height hS
  have hsum : (∑ j, (Fintype.card (i ⟶ j) : ℤ) * b j) =
      ∑ j, (Fintype.card (i ⟶ j) : ℤ) * γ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : b j = γ j
    · rw [hj]
    · have hji := hmax j (by simp [S, hj])
      have : IsEmpty (i ⟶ j) := ⟨fun f ↦ by have := hQ i j ⟨f⟩; lia⟩
      simp
  have hiw := congrFun he i
  simp only [eulerWeightRight_apply] at hiw
  rw [hsum] at hiw
  exact (Finset.mem_filter.mp hi).2 (by exact_mod_cast (show (b i : ℤ) = γ i by lia))

/-- Sincerity and acyclicity provide a concrete sufficient condition for prescribed dimensions. -/
theorem supportedWeightRigid_of_sincere_acyclic {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, a i ≠ 0) : SupportedWeightRigid a b :=
  fun _ hw ↦ (eulerWeightRight_injective_of_acyclic hQ (funext fun i ↦ hw i (ha i))).symm

/-- In particular, existential spanning prescribes every target for a sincere acyclic source. -/
theorem source_span_of_sincere_acyclic [Infinite k] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, a i ≠ 0)
    (hD : DeterminantalSpanning k a) (τ : AIdx a b ≃ VIdx a b) :
    semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B) := by
  exact source_span_of_supported_weight_rigid hD
    (supportedWeightRigid_of_sincere_acyclic hQ ha) τ

/-- The extra comparison needed to replace an existential target by a prescribed one.
This only mentions determinant spans, not complete semi-invariant spaces, reciprocity,
or target determinants. The one-loop quiver prevents a comparison based on
supported weight equality alone; this condition is not asserted unconditionally. -/
def SupportedDeterminantSpanComparison (k : Type u) [Field k]
    (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (a b γ : Q → ℕ) (τ : AIdx a b ≃ VIdx a b) (σ : AIdx a γ ≃ VIdx a γ),
    (∀ i, a i ≠ 0 → eulerWeightRight b i = eulerWeightRight γ i) →
      Submodule.span k (Set.range fun C : CoordRep k Q γ ↦ schofieldPolyLeft σ C) ≤
        Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B)

/-- With the dimension comparison isolated, determinantal spanning gives all fixed source spans. -/
theorem sourceDeterminantalSpanningInput_of_comparison [Infinite k]
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hC : SupportedDeterminantSpanComparison k Q) : SourceDeterminantalSpanningInput k Q := by
  intro a b τ
  apply le_antisymm
  · by_cases hz : semiInvariants k a (eulerWeightRight b) = ⊥
    · exact hz.le.trans bot_le
    · obtain ⟨γ, σ, hw, hs⟩ := hD a _ hz
      exact hs.le.trans (hC a b γ τ σ hw)
  · apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact schofieldPolyLeft_mem_semiInvariants τ B

/-- Fixed-dimension source spanning implies the supported span comparison.
Together with `sourceDeterminantalSpanningInput_of_comparison`, this records precisely
what remains to be supplied when starting from existential spanning. -/
theorem supportedDeterminantSpanComparison_of_source
    (hS : SourceDeterminantalSpanningInput k Q) : SupportedDeterminantSpanComparison k Q := by
  intro a b γ τ σ hw
  rw [← hS a γ σ, ← hS a b τ]
  exact (Quiver.RepSpace.semiInvariants_eq_of_weight_eq_on_support a _ _ hw).ge

/-- In the presence of existential spanning, the remaining comparison is equivalent
to fixed-dimension source spanning; it has not been discharged by renaming it. -/
theorem sourceDeterminantalSpanningInput_iff_comparison [Infinite k]
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a) :
    SourceDeterminantalSpanningInput k Q ↔ SupportedDeterminantSpanComparison k Q := by
  exact ⟨supportedDeterminantSpanComparison_of_source,
    sourceDeterminantalSpanningInput_of_comparison hD⟩

/-- The same source comparison on the opposite quiver discharges target spanning. -/
theorem targetDeterminantalSpanningInput_of_comparison_opposite [Infinite k]
    (hD : ∀ b : Qᵒᵖ → ℕ, DeterminantalSpanning k b)
    (hC : SupportedDeterminantSpanComparison k Qᵒᵖ) : TargetDeterminantalSpanningInput k Q := by
  exact targetDeterminantalSpanningInput_of_source_opposite
    (sourceDeterminantalSpanningInput_of_comparison hD hC)

/-- Reciprocity from determinantal spanning on both orientations, with exactly the
remaining fixed-dimension comparison isolated on those orientations. -/
theorem circleReciprocityInput_of_determinantalSpanning_comparison [Infinite k]
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ b : Qᵒᵖ → ℕ, DeterminantalSpanning k b)
    (hC : SupportedDeterminantSpanComparison k Q)
    (hCop : SupportedDeterminantSpanComparison k Qᵒᵖ) : CircleReciprocityInput k Q := by
  exact circleReciprocityInput_of_spanning
    (sourceDeterminantalSpanningInput_of_comparison hD hC)
    (targetDeterminantalSpanningInput_of_comparison_opposite hDop hCop)

/-- Zero-target deletion using spanning on both orientations and the explicit supported
span comparisons. A deletion theorem from existential spanning alone is not asserted. -/
theorem exists_circ_deleteVertex_of_zero_target_of_comparison [Infinite k] [DecidableEq Q]
    (v : Q) (hb : b v = 0)
    (hD : ∀ a : Q → ℕ, DeterminantalSpanning k a)
    (hDop : ∀ b : Qᵒᵖ → ℕ, DeterminantalSpanning k b)
    (hD' : ∀ a : DeletedVertex v → ℕ, DeterminantalSpanning k a)
    (hDop' : ∀ b : (DeletedVertex v)ᵒᵖ → ℕ, DeterminantalSpanning k b)
    (hC : SupportedDeterminantSpanComparison k Q)
    (hCop : SupportedDeterminantSpanComparison k Qᵒᵖ)
    (hC' : SupportedDeterminantSpanComparison k (DeletedVertex v))
    (hCop' : SupportedDeterminantSpanComparison k (DeletedVertex v)ᵒᵖ)
    (hpos : 0 < circ k a b) :
    ∃ a' : DeletedVertex v → ℕ,
      (∀ i : DeletedVertex v, b i.val ≠ 0 →
        coordLeftEulerWeight a' i = coordLeftEulerWeight a i.val) ∧
      circ k a' (fun i : DeletedVertex v ↦ b i.val) = circ k a b := by
  exact exists_circ_deleteVertex_of_zero_target v hb
    (circleReciprocityInput_of_determinantalSpanning_comparison hD hDop hC hCop)
    (circleReciprocityInput_of_determinantalSpanning_comparison hD' hDop' hC' hCop')
    (leftWeightEffectivityInput_of_determinantalSpanning_opposite (hDop' _)) hpos

end Quiver.RepSpace.Reduction
