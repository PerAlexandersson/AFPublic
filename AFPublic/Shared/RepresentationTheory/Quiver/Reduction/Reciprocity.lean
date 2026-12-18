/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FintypeOpposite

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-!
# Target determinants and the precise spanning requirement for reciprocity

## Main declarations

* `schofieldPolyRight_mem_semiInvariants`: target determinants have left Euler weight.
* `circ_eq_finrank_target_of_spans`: fixed-dimension spanning on both sides implies reciprocity.
* `eval_rename_opposite`, `rename_mem_semiInvariants_opposite`: polynomial transpose transport.
* `semiInvariants_opposite_ne_bot`: its consequence for nonzero weight spaces.
* `leftWeightEffectivityInput_of_determinantalSpanning_opposite`: supported left effectivity.
* `SourceDeterminantalSpanningInput`, `TargetDeterminantalSpanningInput`: the precise spans.
* `circleReciprocityInput_of_spanning`: reciprocity from those fixed-dimension spans.
* `exists_circ_deleteVertex_of_zero_target_of_spanning`: coefficient-preserving deletion.

The supported spanning hypothesis is consistent at dimension zero; see
`Quiver.RepSpace.determinantalSpanning_zero`.

Source: companion `sec:prelim` and `models-proposition-1`; DW Definition 2.5.
The existing `DeterminantalSpanning k b` supplies right Euler weights and polynomials
`schofieldPolyLeft` on `Rep(b)`. It does not supply the target spanning equality below
for `schofieldPolyRight`, whose weights are left Euler weights. In particular, applying
it at `b` is not the second side of the row/column rank argument. We record that precise
requirement explicitly. Existential source spanning can also choose a different target
dimension with the same supported weight; `SourceDeterminantalSpanningInput` records
the additional fixed-target equality used by the kernel argument. Opposite-quiver
transport and supported left-weight effectivity are proved here.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {a b : Q → ℕ}

/-- Specializing the source variables leaves the determinant polynomial on the target. -/
def schofieldPolyRight (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) :
    MvPolynomial (RepVar b) k :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Sum.elim (fun i ↦ MvPolynomial.C (arrowCoords a a k A i)) MvPolynomial.X)
    (schofieldDetPoly a b τ)

/-- The target specialization evaluates to the same scalar kernel as the source one. -/
theorem eval_schofieldPolyRight (τ : AIdx a b ≃ VIdx a b)
    (A : CoordRep k Q a) (B : CoordRep k Q b) :
    MvPolynomial.eval (arrowCoords b b k B) (schofieldPolyRight τ A) =
      schofieldDet τ A B := by
  rw [schofieldPolyRight, MvPolynomial.map_eval₂Hom, schofieldDet_eq_aeval]
  congr 1
  ext i
  · simp
  · cases i <;> simp [coords]

/-- Inverse pullback negates the target evaluation character. -/
theorem weightCharacter_coordLeftEulerWeight
    (g : GaugeGroup k Q (fun i ↦ Fin (b i) → k)) :
    (weightCharacter (coordLeftEulerWeight a) g : k) = χ_right a g⁻¹ := by
  rw [χ_right_eq_prod_zpow]
  unfold weightCharacter
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.inv_apply, map_inv]
  rw [inv_zpow']
  congr 1
  simp [coordLeftEulerWeight]

/-- The target polynomials belong to the requested complete left-weight space. -/
theorem schofieldPolyRight_mem_semiInvariants [Infinite k]
    (τ : AIdx a b ≃ VIdx a b) (A : CoordRep k Q a) :
    schofieldPolyRight τ A ∈ semiInvariants k b (coordLeftEulerWeight a) := by
  intro g
  refine MvPolynomial.funext fun x ↦ ?_
  let B : CoordRep k Q b := (arrowCoords b b k).symm x
  have hx : arrowCoords b b k B = x := (arrowCoords b b k).apply_symm_apply x
  rw [eval_polynomialGaugePullback, ← hx, inverseGaugeCoords_apply]
  calc
    MvPolynomial.eval (arrowCoords b b k (g⁻¹ • B)) (schofieldPolyRight τ A) =
        schofieldDet τ A (g⁻¹ • B) := eval_schofieldPolyRight τ A _
    _ = χ_right a g⁻¹ * schofieldDet τ A B := schofieldDet_smul_right τ g⁻¹ A B
    _ = MvPolynomial.eval (arrowCoords b b k B)
        ((weightCharacter (coordLeftEulerWeight a) g : k) • schofieldPolyRight τ A) := by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        eval_schofieldPolyRight, weightCharacter_coordLeftEulerWeight]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Polynomial evaluation on the coordinate representation space. -/
def polynomialEvaluation (a : Q → ℕ) :
    MvPolynomial (RepVar a) k →ₗ[k] (CoordRep k Q a → k) where
  toFun p A := MvPolynomial.eval (arrowCoords a a k A) p
  map_add' p q := by ext A; simp
  map_smul' c p := by ext A; simp

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Over an infinite field, passing from polynomials to functions loses no information. -/
theorem polynomialEvaluation_injective [Infinite k] (a : Q → ℕ) :
    Function.Injective (polynomialEvaluation (k := k) a) := by
  intro p q hpq
  refine MvPolynomial.funext fun x ↦ ?_
  have hx := congrFun hpq ((arrowCoords a a k).symm x)
  simpa [polynomialEvaluation] using hx

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Evaluation identifies polynomial spans with the corresponding function spans. -/
def polynomialSpanEvaluationEquiv [Infinite k] {X : Type*}
    (f : X → MvPolynomial (RepVar a) k) :
    Submodule.span k (Set.range f) ≃ₗ[k]
      Submodule.span k (Set.range fun x ↦ polynomialEvaluation a (f x)) :=
  (Submodule.equivMapOfInjective (polynomialEvaluation a)
    (polynomialEvaluation_injective a) _).trans
      (LinearEquiv.ofEq _ _ (by rw [Submodule.map_span, ← Set.range_comp']))

/-- The row/column theorem gives target reciprocity once both fixed-dimension
polynomial spans have been identified with the complete spaces.
Neither equality is replaced by a spanning assertion at a different weight or quiver. -/
theorem circ_eq_finrank_target_of_spans [Infinite k]
    (τ : AIdx a b ≃ VIdx a b)
    (hs : semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B))
    (ht : semiInvariants k b (coordLeftEulerWeight a) =
      Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A)) :
    circ k a b = Module.finrank k (semiInvariants k b (coordLeftEulerWeight a)) := by
  let c : CoordRep k Q b → CoordRep k Q a → k := fun B A ↦ schofieldDet τ A B
  have es : Submodule.span k (Set.range fun B : CoordRep k Q b ↦
      polynomialEvaluation a (schofieldPolyLeft τ B)) = rowSpan c := by
    congr 2
    funext B A
    exact eval_schofieldPolyLeft τ A B
  have et : Submodule.span k (Set.range fun A : CoordRep k Q a ↦
      polynomialEvaluation b (schofieldPolyRight τ A)) = columnSpan c := by
    congr 2
    funext A B
    exact eval_schofieldPolyRight τ A B
  let eS := (LinearEquiv.ofEq _ _ hs).trans
    ((polynomialSpanEvaluationEquiv (fun B ↦ schofieldPolyLeft τ B)).trans
      (LinearEquiv.ofEq _ _ es))
  let eT := (LinearEquiv.ofEq _ _ ht).trans
    ((polynomialSpanEvaluationEquiv (fun A ↦ schofieldPolyRight τ A)).trans
      (LinearEquiv.ofEq _ _ et))
  have : FiniteDimensional k (semiInvariants k a (eulerWeightRight b)) :=
    Module.Finite.of_injective
      (Submodule.inclusion (semiInvariants_le_restrictTotalDegree_of_span τ hs))
      (Submodule.inclusion_injective _)
  have : FiniteDimensional k (rowSpan c) := Module.Finite.equiv eS
  have : FiniteDimensional k (columnSpan c) :=
    Module.Finite.of_injective (spanPairing (fun A B ↦ c B A))
      (spanPairing_injective (fun A B ↦ c B A))
  exact eS.finrank_eq.trans
    ((finrank_span_range_eq_finrank_span_range_flip c).trans eT.finrank_eq.symm)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Arrow reversal transposes the matrix-entry coordinates. -/
def oppositeRepVarEquiv (b : Q → ℕ) :
    RepVar b ≃ RepVar (fun i : Qᵒᵖ ↦ b i.unop) where
  toFun x := ⟨⟨Opposite.op x.1.2.1, Opposite.op x.1.1, x.1.2.2.op⟩, x.2.2, x.2.1⟩
  invFun x := ⟨⟨x.1.2.1.unop, x.1.1.unop, x.1.2.2.unop⟩, x.2.2, x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transpose a linear map in the standard coordinate bases. -/
def transposeCoordMap {m n : ℕ} (f : (Fin m → k) →ₗ[k] (Fin n → k)) :
    (Fin n → k) →ₗ[k] (Fin m → k) :=
  Matrix.toLin' (LinearMap.toMatrix' f).transpose

private theorem transposeCoordMap_comp {l m n : ℕ}
    (f : (Fin m → k) →ₗ[k] (Fin n → k))
    (g : (Fin l → k) →ₗ[k] (Fin m → k)) :
    transposeCoordMap (f.comp g) = (transposeCoordMap g).comp (transposeCoordMap f) := by
  simp [transposeCoordMap, LinearMap.toMatrix'_comp, Matrix.transpose_mul, Matrix.toLin'_mul]

private def transposeCoordEquiv {n : ℕ} (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    (Fin n → k) ≃ₗ[k] (Fin n → k) :=
  { transposeCoordMap g.toLinearMap with
    invFun := transposeCoordMap g.symm.toLinearMap
    left_inv := fun x ↦ by
      change ((transposeCoordMap g.symm.toLinearMap).comp
        (transposeCoordMap g.toLinearMap)) x = x
      rw [← transposeCoordMap_comp]
      simp [transposeCoordMap]
    right_inv := fun x ↦ by
      change ((transposeCoordMap g.toLinearMap).comp
        (transposeCoordMap g.symm.toLinearMap)) x = x
      rw [← transposeCoordMap_comp]
      simp [transposeCoordMap] }

private theorem det_transposeCoordEquiv {n : ℕ}
    (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) :
    LinearEquiv.det (transposeCoordEquiv g) = LinearEquiv.det g := by
  apply Units.ext
  simp only [LinearEquiv.coe_det]
  change LinearMap.det (transposeCoordMap g.toLinearMap) = LinearMap.det g.toLinearMap
  rw [transposeCoordMap, LinearMap.det_toLin', Matrix.det_transpose, LinearMap.det_toMatrix']

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Transpose the opposite representation back to the original quiver. -/
def unopCoordRep (B : CoordRep k Qᵒᵖ (fun i ↦ b i.unop)) : CoordRep k Q b :=
  fun i j f ↦ transposeCoordMap (B (Opposite.op j) (Opposite.op i) f.op)

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Inverse transpose changes the sign of the weight character. -/
private theorem weightCharacter_opposite (θ : Q → ℤ)
    (g : GaugeGroup k Qᵒᵖ (fun i ↦ Fin (b i.unop) → k)) :
    weightCharacter θ (fun i ↦ transposeCoordEquiv (k := k) (n := b i) ((g (Opposite.op i)).symm)) =
      weightCharacter (fun i : Qᵒᵖ ↦ -θ i.unop) g := by
  classical
  unfold weightCharacter
  rw [← Equiv.prod_comp (Opposite.equivToOpposite (α := Q))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [det_transposeCoordEquiv]
  simp [zpow_neg, inv_zpow']
  rfl

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Renaming transposed entries specializes to the transposed representation. -/
theorem eval_rename_opposite (p : MvPolynomial (RepVar b) k)
    (B : CoordRep k Qᵒᵖ (fun i ↦ b i.unop)) :
    MvPolynomial.eval (arrowCoords _ _ k B) (MvPolynomial.rename (oppositeRepVarEquiv b) p) =
      MvPolynomial.eval (arrowCoords _ _ k (unopCoordRep B)) p := by
  rw [MvPolynomial.eval_rename]
  apply congrArg (fun x ↦ MvPolynomial.eval x p)
  funext x
  simp [oppositeRepVarEquiv, unopCoordRep, transposeCoordMap, arrowCoords]

/-- Polynomial-level transport of semi-invariants, rather than only nonzero spaces. -/
theorem rename_mem_semiInvariants_opposite [Infinite k] {θ : Q → ℤ}
    {p : MvPolynomial (RepVar b) k} (hp : p ∈ semiInvariants k b θ) :
    MvPolynomial.rename (oppositeRepVarEquiv b) p ∈
      semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop) := by
  classical
  intro g
  refine MvPolynomial.funext fun x ↦ ?_
  let B : CoordRep k Qᵒᵖ (fun i ↦ b i.unop) := (arrowCoords _ _ k).symm x
  let g' : GaugeGroup k Q (fun i ↦ Fin (b i) → k) :=
    fun i ↦ transposeCoordEquiv (k := k) (n := b i) ((g (Opposite.op i)).symm)
  have hs : unopCoordRep (g⁻¹ • B) = g'⁻¹ • unopCoordRep B := by
    ext i j f y
    simp only [unopCoordRep, gaugeSmul_apply, Pi.inv_apply, transposeCoordMap_comp]
    rfl
  have hx : arrowCoords _ _ k B = x := LinearEquiv.apply_symm_apply _ x
  rw [← hx, eval_polynomialGaugePullback, inverseGaugeCoords_apply,
    eval_rename_opposite, hs]
  have he := congrArg (MvPolynomial.eval (arrowCoords _ _ k (unopCoordRep B))) (hp g')
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply, MvPolynomial.smul_eval] at he
  rw [he, MvPolynomial.smul_eval, eval_rename_opposite, weightCharacter_opposite]

/-- Renaming transposed arrow entries sends nonzero semi-invariants to the opposite quiver. -/
theorem semiInvariants_opposite_ne_bot [Infinite k] (θ : Q → ℤ)
    (hθ : semiInvariants k b θ ≠ ⊥) :
    semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop) ≠ ⊥ := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hθ
  exact (Submodule.ne_bot_iff _).mpr ⟨_, rename_mem_semiInvariants_opposite hp,
    (MvPolynomial.rename_eq_zero_iff_of_injective p (oppositeRepVarEquiv b).injective).not.mpr hp0⟩

/-- Reversal of arrows converts right Euler weight to negative left Euler weight. -/
theorem eulerWeightRight_op (a : Q → ℕ) (i : Q) :
    eulerWeightRight (fun j : Qᵒᵖ ↦ a j.unop) (Opposite.op i) =
      -coordLeftEulerWeight a i := by
  classical
  have hc (j : Q) : Fintype.card (Opposite.op i ⟶ Opposite.op j) =
      Fintype.card (j ⟶ i) := (Fintype.card_congr Quiver.Hom.opEquiv).symm
  have hs : (∑ j : Qᵒᵖ, (Fintype.card (Opposite.op i ⟶ j) : ℤ) * a j.unop) =
      ∑ j : Q, (Fintype.card (j ⟶ i) : ℤ) * a j := by
    refine (Equiv.sum_comp (Opposite.equivToOpposite (α := Q)) _).symm.trans ?_
    simp_rw [hc]
    rfl
  rw [eulerWeightRight_apply, hs]
  simp only [coordLeftEulerWeight]
  ring

/-- Opposite-quiver spanning gives supported left-weight effectivity if nonzero
weight spaces have been transported with the required sign. That transport is explicit:
it is not supplied by `DeterminantalSpanning` on the original quiver. -/
theorem leftWeightEffectivityInput_of_opposite
    (hD : DeterminantalSpanning k (fun i : Qᵒᵖ ↦ b i.unop))
    (htransport : ∀ θ : Q → ℤ, semiInvariants k b θ ≠ ⊥ →
      semiInvariants k (fun i : Qᵒᵖ ↦ b i.unop) (fun i ↦ -θ i.unop) ≠ ⊥) :
    LeftWeightEffectivityInput k b := by
  intro θ hθ
  obtain ⟨a, _, hw, _⟩ := hD _ (htransport θ hθ)
  refine ⟨fun i ↦ a (Opposite.op i), fun i hi ↦ ?_⟩
  have he := hw (Opposite.op i) hi
  have hw' := eulerWeightRight_op (fun i ↦ a (Opposite.op i)) i
  rw [hw'] at he
  exact neg_injective he.symm

/-- Supported spanning on the opposite quiver gives left-weight effectivity.
Arrow-coordinate transposition supplies the required nonzero-space transport. -/
theorem leftWeightEffectivityInput_of_determinantalSpanning_opposite [Infinite k]
    (hD : DeterminantalSpanning k (fun i : Qᵒᵖ ↦ b i.unop)) :
    LeftWeightEffectivityInput k b :=
  leftWeightEffectivityInput_of_opposite hD (semiInvariants_opposite_ne_bot (b := b))

/-- The fixed-target source span used by the Schofield kernel.
The prescribed dimension `b` is retained for each Euler weight. -/
def SourceDeterminantalSpanningInput (k : Type u) [Field k] (Q : Type v) [Quiver.{w} Q]
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (a b : Q → ℕ) (τ : AIdx a b ≃ VIdx a b),
    semiInvariants k a (eulerWeightRight b) =
      Submodule.span k (Set.range fun B : CoordRep k Q b ↦ schofieldPolyLeft τ B)

/-- The precise target-side spanning proposition for the same Schofield kernel.
It concerns the complete left-weight space at the prescribed source dimension. -/
def TargetDeterminantalSpanningInput (k : Type u) [Field k] (Q : Type v) [Quiver.{w} Q]
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] : Prop :=
  ∀ (a b : Q → ℕ) (τ : AIdx a b ≃ VIdx a b),
    semiInvariants k b (coordLeftEulerWeight a) =
      Submodule.span k (Set.range fun A : CoordRep k Q a ↦ schofieldPolyRight τ A)

/-- Evaluating the left Euler weight recovers the Euler form. -/
theorem weight_coordLeftEulerWeight (a b : Q → ℕ) :
    weight (coordLeftEulerWeight a) b =
      eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) := by
  simp only [weight, coordLeftEulerWeight, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, eulerForm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Simultaneous scalar changes of bases force a nonzero weight space to have
zero total weight. This also handles pairs with no square Schofield matrix. -/
theorem semiInvariants_eq_bot_of_weight_ne_zero [Infinite k] (θ : Q → ℤ)
    (hw : weight θ a ≠ 0) : semiInvariants k a θ = ⊥ := by
  by_contra hne
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨x, hx⟩ := (show MvPolynomial.Generically k
    (fun x ↦ MvPolynomial.eval x p ≠ 0) from ⟨p, hp0, fun _ hx ↦ hx⟩).exists_point
  apply hw
  apply weight_eq_zero_of_eval_ne_zero hp ((arrowCoords a a k).symm x)
  simpa only [LinearEquiv.apply_symm_apply] using hx

/-- The two fixed-dimension spanning propositions imply the full circle
reciprocity input, including zero weight spaces at nonzero Euler pairing. -/
theorem circleReciprocityInput_of_spanning [Infinite k]
    (hS : SourceDeterminantalSpanningInput k Q)
    (hT : TargetDeterminantalSpanningInput k Q) : CircleReciprocityInput k Q := by
  classical
  intro a b
  by_cases hab : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0
  · have hc := card_VIdx_sub_card_AIdx a b
    have hcard : Fintype.card (AIdx a b) = Fintype.card (VIdx a b) := by lia
    let τ := Fintype.equivOfCardEq hcard
    exact circ_eq_finrank_target_of_spans τ (hS a b τ) (hT a b τ)
  · have hs : semiInvariants k a (eulerWeightRight b) = ⊥ :=
      semiInvariants_eq_bot_of_weight_ne_zero _ (by rwa [weight_eulerWeightRight, neg_ne_zero])
    have ht : semiInvariants k b (coordLeftEulerWeight a) = ⊥ :=
      semiInvariants_eq_bot_of_weight_ne_zero _ (by rwa [weight_coordLeftEulerWeight])
    rw [circ, hs, ht, finrank_bot, finrank_bot]

/-- Zero-target vertex deletion from the precise fixed-dimension span inputs
and supported determinantal spanning on the opposite of the remaining quiver.
No reciprocity or weight-transport proposition remains as a hidden input. -/
theorem exists_circ_deleteVertex_of_zero_target_of_spanning [Infinite k] [DecidableEq Q]
    (v : Q) (hb : b v = 0)
    (hS : SourceDeterminantalSpanningInput k Q)
    (hT : TargetDeterminantalSpanningInput k Q)
    (hS' : SourceDeterminantalSpanningInput k (DeletedVertex v))
    (hT' : TargetDeterminantalSpanningInput k (DeletedVertex v))
    (hD : DeterminantalSpanning k (fun i : (DeletedVertex v)ᵒᵖ ↦ b i.unop.val))
    (hpos : 0 < circ k a b) :
    ∃ a' : DeletedVertex v → ℕ,
      (∀ i : DeletedVertex v, b i.val ≠ 0 →
        coordLeftEulerWeight a' i = coordLeftEulerWeight a i.val) ∧
      circ k a' (fun i : DeletedVertex v ↦ b i.val) = circ k a b := by
  exact exists_circ_deleteVertex_of_zero_target v hb
    (circleReciprocityInput_of_spanning hS hT) (circleReciprocityInput_of_spanning hS' hT')
    (leftWeightEffectivityInput_of_determinantalSpanning_opposite hD) hpos

end Quiver.RepSpace.Reduction
