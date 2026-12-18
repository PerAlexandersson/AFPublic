/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Stability
public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant.Characters
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! # Semi-invariants and the determinantal spanning hypothesis -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α β : Q → ℕ}

/-- The determinant character attached to an integral vertex weight. -/
def weightCharacter (θ : Q → ℤ)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) : kˣ :=
  ∏ i, LinearEquiv.det (g i) ^ θ i

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Coordinate form of inverse change of bases. -/
def inverseGaugeCoords (α : Q → ℕ)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    (RepVar α → k) ≃ₗ[k] (RepVar α → k) :=
  ((arrowCoords α α k).symm.trans (arrowChange g g⁻¹)).trans (arrowCoords α α k)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The linear coordinate action is inverse change of bases. -/
theorem inverseGaugeCoords_apply
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) (A : CoordRep k Q α) :
    inverseGaugeCoords α g (arrowCoords α α k A) = arrowCoords α α k (g⁻¹ • A) := by
  simp only [inverseGaugeCoords, LinearEquiv.trans_apply]
  rw [show (arrowCoords α α k).symm (arrowCoords α α k A) = A from
    (arrowCoords α α k).symm_apply_apply A]
  apply congrArg (arrowCoords α α k)
  ext i j a x
  rfl

/-- Polynomial inverse pullback, using the matrix of the linear coordinate action. -/
def polynomialGaugePullback (α : Q → ℕ)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    MvPolynomial (RepVar α) k →ₐ[k] MvPolynomial (RepVar α) k := by
  classical
  exact MvPolynomial.aeval fun i ↦ ∑ j,
    MvPolynomial.C (inverseGaugeCoords α g (Pi.single j 1) i) * MvPolynomial.X j

/-- Evaluating polynomial pullback is evaluating at the inverse-translated point. -/
theorem eval_polynomialGaugePullback
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k))
    (x : RepVar α → k) (p : MvPolynomial (RepVar α) k) :
    MvPolynomial.eval x (polynomialGaugePullback α g p) =
      MvPolynomial.eval (inverseGaugeCoords α g x) p := by
  classical
  change MvPolynomial.aeval x (MvPolynomial.aeval _ p) =
    MvPolynomial.aeval (inverseGaugeCoords α g x) p
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y ↦ MvPolynomial.aeval y p)
  funext i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hx : ∑ j, x j • (Pi.single j 1 : RepVar α → k) = x := by
    ext j
    simp [Pi.single_apply]
  have he := congrFun (congrArg (inverseGaugeCoords α g) hx) i
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using he

variable (k α)

/-- The polynomial eigenspace for the determinant character, with inverse pullback. -/
def semiInvariants (θ : Q → ℤ) : Submodule k (MvPolynomial (RepVar α) k) where
  carrier := {p | ∀ g : GaugeGroup k Q (fun i ↦ Fin (α i) → k),
    polynomialGaugePullback α g p = (weightCharacter θ g : k) • p}
  zero_mem' := by simp
  add_mem' hp hq g := by simp only [map_add, hp g, hq g, smul_add]
  smul_mem' c p hp g := by
    simp only [map_smul, hp g, smul_smul]
    rw [mul_comm]

variable {k α}

/-- Membership as a polynomial identity, without assumptions on the cardinality of `k`. -/
@[simp] theorem mem_semiInvariants (θ : Q → ℤ) (p : MvPolynomial (RepVar α) k) :
    p ∈ semiInvariants k α θ ↔ ∀ g, polynomialGaugePullback α g p =
      (weightCharacter θ g : k) • p := Iff.rfl

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Changing a weight at zero-dimensional vertices leaves its character unchanged. -/
theorem weightCharacter_eq_of_weight_eq_on_support (θ η : Q → ℤ)
    (hw : ∀ i, α i ≠ 0 → θ i = η i)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    weightCharacter θ g = weightCharacter η g := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : α i = 0
  · have : Subsingleton (Fin (α i) → k) := by rw [hi]; infer_instance
    have hg : g i = LinearEquiv.refl k _ := Subsingleton.elim _ _
    simp [hg]
  · rw [hw i hi]

/-- Changing a weight at zero-dimensional vertices leaves its complete eigenspace unchanged. -/
theorem semiInvariants_eq_of_weight_eq_on_support (α : Q → ℕ) (θ η : Q → ℤ)
    (hw : ∀ i, α i ≠ 0 → θ i = η i) : semiInvariants k α θ = semiInvariants k α η := by
  ext p
  simp only [mem_semiInvariants, weightCharacter_eq_of_weight_eq_on_support θ η hw]

omit [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Supported equality suffices to evaluate weights on any smaller dimension vector. -/
theorem weight_eq_of_weight_eq_on_support (α d : Q → ℕ) (θ η : Q → ℤ)
    (hw : ∀ i, α i ≠ 0 → θ i = η i) (hd : d ≤ α) : weight θ d = weight η d := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : α i = 0
  · have hdi : d i = 0 := Nat.eq_zero_of_le_zero (hi ▸ hd i)
    simp [hdi]
  · rw [hw i hi]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Supported equality also preserves all numerical semistability inequalities. -/
theorem isSemistable_iff_of_weight_eq_on_support (θ η : Q → ℤ)
    (hw : ∀ i, α i ≠ 0 → θ i = η i) (A : CoordRep k Q α) :
    IsSemistable θ A ↔ IsSemistable η A := by
  have he (J : Subrep A) :
      weight θ (fun i ↦ Module.finrank k (J.carrier i)) =
        weight η (fun i ↦ Module.finrank k (J.carrier i)) := by
    apply weight_eq_of_weight_eq_on_support α _ θ η hw
    intro i
    simpa using Submodule.finrank_le (J.carrier i)
  simp only [IsSemistable, he]

/-- Multiplication adds weights. -/
theorem mul_mem_semiInvariants {θ η : Q → ℤ}
    {p q : MvPolynomial (RepVar α) k}
    (hp : p ∈ semiInvariants k α θ) (hq : q ∈ semiInvariants k α η) :
    p * q ∈ semiInvariants k α (θ + η) := by
  intro g
  rw [map_mul, hp g, hq g]
  have hc : weightCharacter (θ + η) g = weightCharacter θ g * weightCharacter η g := by
    simp [weightCharacter, zpow_add, Finset.prod_mul_distrib]
  rw [hc, Units.val_mul]
  simp [smul_smul, mul_comm]

/-- Specializing the target variables of the integral universal determinant. -/
def schofieldPolyLeft (τ : AIdx α β ≃ VIdx α β) (B : CoordRep k Q β) :
    MvPolynomial (RepVar α) k :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (Sum.elim MvPolynomial.X
    (fun j ↦ MvPolynomial.C (arrowCoords β β k B j))) (schofieldDetPoly α β τ)

/-- Evaluation of the specialized polynomial is the coordinate Schofield determinant. -/
theorem eval_schofieldPolyLeft (τ : AIdx α β ≃ VIdx α β)
    (A : CoordRep k Q α) (B : CoordRep k Q β) :
    MvPolynomial.eval (arrowCoords α α k A) (schofieldPolyLeft τ B) =
      schofieldDet τ A B := by
  rw [schofieldPolyLeft, MvPolynomial.map_eval₂Hom, schofieldDet_eq_aeval]
  congr 1
  ext i
  · simp
  · cases i <;> simp [coords]

/-- The Euler weight character agrees with the inverse of the evaluation character. -/
theorem weightCharacter_eulerWeightRight
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    (weightCharacter (eulerWeightRight β) g : k) = χ_left β g⁻¹ := by
  rw [χ_left_eq_prod_zpow]
  unfold weightCharacter
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [eulerWeightRight_apply, Pi.inv_apply, map_inv]
  rw [inv_zpow']
  congr 1
  ring

/-- Determinants belong to the expected weight space over an infinite field.
Infinitude is used only to turn equality of evaluations into equality of polynomials. -/
theorem schofieldPolyLeft_mem_semiInvariants [Infinite k]
    (τ : AIdx α β ≃ VIdx α β) (B : CoordRep k Q β) :
    schofieldPolyLeft τ B ∈ semiInvariants k α (eulerWeightRight β) := by
  intro g
  apply MvPolynomial.funext
  intro x
  let A : CoordRep k Q α := (arrowCoords α α k).symm x
  have hx : arrowCoords α α k A = x := (arrowCoords α α k).apply_symm_apply x
  rw [eval_polynomialGaugePullback]
  rw [← hx]
  rw [inverseGaugeCoords_apply (α := α) g A]
  calc
    MvPolynomial.eval (arrowCoords α α k (g⁻¹ • A)) (schofieldPolyLeft τ B) =
        schofieldDet τ (g⁻¹ • A) B := eval_schofieldPolyLeft τ (g⁻¹ • A) B
    _ = χ_left β g⁻¹ * schofieldDet τ A B := schofieldDet_smul_left τ g⁻¹ A B
    _ = MvPolynomial.eval (arrowCoords α α k A)
        ((weightCharacter (eulerWeightRight β) g : k) • schofieldPolyLeft τ B) := by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        eval_schofieldPolyLeft, weightCharacter_eulerWeightRight]

variable (k α)

/-- Hypothesis form of DW Theorem 2.3 (Derksen--Weyman 2000, Theorem 1).
This proposition is not asserted or installed as an instance. Weights are identified
on the support, as characters of the actual base-change group. -/
def DeterminantalSpanning : Prop :=
  ∀ θ : Q → ℤ, semiInvariants k α θ ≠ ⊥ →
    ∃ (β : Q → ℕ) (τ : AIdx α β ≃ VIdx α β),
      (∀ i, α i ≠ 0 → θ i = eulerWeightRight β i) ∧ semiInvariants k α θ =
        Submodule.span k (Set.range fun B : CoordRep k Q β ↦ schofieldPolyLeft τ B)

variable {k α}

/-- The supported spanning hypothesis is consistent even at dimension zero.
Every weight has the same constant polynomial space, spanned by the empty determinant. -/
theorem determinantalSpanning_zero : DeterminantalSpanning k (0 : Q → ℕ) := by
  classical
  let : IsEmpty (AIdx (0 : Q → ℕ) 0) := ⟨fun x ↦ Fin.elim0 x.2.1⟩
  let : IsEmpty (VIdx (0 : Q → ℕ) 0) := ⟨fun x ↦ Fin.elim0 x.2.1⟩
  let τ : AIdx (0 : Q → ℕ) 0 ≃ VIdx (0 : Q → ℕ) 0 := Equiv.equivOfIsEmpty _ _
  have hd (B : CoordRep k Q (0 : Q → ℕ)) : schofieldPolyLeft τ B = 1 := by
    simp [schofieldPolyLeft, schofieldDetPoly]
  intro θ _
  refine ⟨0, τ, fun i hi ↦ (hi rfl).elim, ?_⟩
  apply le_antisymm
  · intro p _
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (RepVar (0 : Q → ℕ)) p
    have h1 : (1 : MvPolynomial (RepVar (0 : Q → ℕ)) k) ∈
        Submodule.span k (Set.range fun B : CoordRep k Q (0 : Q → ℕ) ↦
          schofieldPolyLeft τ B) := by
      rw [← hd 0]
      exact Submodule.subset_span (Set.mem_range_self 0)
    simpa [MvPolynomial.smul_eq_C_mul] using Submodule.smul_mem _ c h1
  · apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩ g
    change polynomialGaugePullback 0 g (schofieldPolyLeft τ B) =
      (weightCharacter θ g : k) • schofieldPolyLeft τ B
    rw [hd]
    have hc : weightCharacter (α := (0 : Q → ℕ)) θ g = 1 := by
      calc
        _ = weightCharacter (0 : Q → ℤ) g :=
          weightCharacter_eq_of_weight_eq_on_support θ 0 (fun i hi ↦ (hi rfl).elim) g
        _ = 1 := by simp [weightCharacter]
    simp [hc]

section Reciprocity

variable {X Y : Type*}

/-- The span of the rows of an arbitrary scalar-valued kernel. -/
abbrev rowSpan (c : X → Y → k) : Submodule k (Y → k) :=
  Submodule.span k (Set.range c)

/-- The span of its columns. -/
abbrev columnSpan (c : X → Y → k) : Submodule k (X → k) :=
  Submodule.span k (Set.range fun y x ↦ c x y)

/-- Finite linear combinations of rows, with codomain restricted to their span. -/
def rowCombination (c : X → Y → k) : (X →₀ k) →ₗ[k] rowSpan c :=
  (Finsupp.linearCombination k c).codRestrict _ fun x ↦ by
    change Finsupp.linearCombination k c x ∈ Submodule.span k (Set.range c)
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ x

/-- Every member of the row span is a finite linear combination of rows. -/
theorem rowCombination_surjective (c : X → Y → k) :
    Function.Surjective (rowCombination c) := by
  intro x
  obtain ⟨l, hl⟩ := (show x.val ∈ LinearMap.range (Finsupp.linearCombination k c) by
    simpa only [Finsupp.range_linearCombination] using x.property)
  exact ⟨l, Subtype.ext hl⟩

/-- The same coefficients acting as coordinate evaluation on the column span. -/
def evaluationCombination (c : X → Y → k) :
    (X →₀ k) →ₗ[k] Module.Dual k (columnSpan c) :=
  Finsupp.linearCombination k fun x ↦ (LinearMap.proj x).comp (columnSpan c).subtype

/-- A relation on the rows also annihilates every linear combination of columns. -/
theorem evaluationCombination_ker_le (c : X → Y → k) :
    LinearMap.ker (rowCombination c) ≤ LinearMap.ker (evaluationCombination c) := by
  intro l hl
  have hl' : Finsupp.linearCombination k c l = 0 := congrArg Subtype.val hl
  let E : (X → k) →ₗ[k] k :=
    Finsupp.linearCombination k (fun x ↦ LinearMap.proj x) l
  have he : columnSpan c ≤ LinearMap.ker E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    have hy := congrFun hl' y
    simpa [E, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using hy
  apply LinearMap.ext
  intro y
  have hy := he y.property
  change E y.val = 0 at hy
  simpa [E, evaluationCombination, Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.sum_apply] using hy

/-- The pairing induced by `c`, from the row span to the dual of the column span. -/
def spanPairing (c : X → Y → k) : rowSpan c →ₗ[k] Module.Dual k (columnSpan c) :=
  (rowCombination c).liftOfSurjective (rowCombination_surjective c)
    ⟨evaluationCombination c, evaluationCombination_ker_le c⟩

/-- Pairing with a generating column evaluates the row at that column index. -/
theorem spanPairing_column (c : X → Y → k) (r : rowSpan c) (y : Y) :
    spanPairing c r ⟨fun x ↦ c x y, Submodule.subset_span (Set.mem_range_self y)⟩ =
      r.val y := by
  obtain ⟨l, rfl⟩ := rowCombination_surjective c r
  rw [spanPairing, LinearMap.equivOfSurjective_apply]
  change evaluationCombination c l _ = (Finsupp.linearCombination k c l) y
  simp [evaluationCombination, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply]

/-- Pairing with all columns detects every row. -/
theorem spanPairing_injective (c : X → Y → k) : Function.Injective (spanPairing c) := by
  intro r s h
  apply Subtype.ext
  funext y
  have he := LinearMap.congr_fun h
    ⟨fun x ↦ c x y, Submodule.subset_span (Set.mem_range_self y)⟩
  simpa only [spanPairing_column] using he

/-- Reciprocity is the equality of the dimensions of the row and column spans.
Both spans may have infinite index sets; only their dimensions must be finite. -/
theorem finrank_span_range_eq_finrank_span_range_flip (c : X → Y → k)
    [FiniteDimensional k (rowSpan c)] [FiniteDimensional k (columnSpan c)] :
    Module.finrank k (Submodule.span k (Set.range c)) =
      Module.finrank k (Submodule.span k (Set.range fun y x ↦ c x y)) := by
  have h₁ := LinearMap.finrank_le_finrank_of_injective
    (f := spanPairing c) (spanPairing_injective c)
  have h₂ := LinearMap.finrank_le_finrank_of_injective
    (f := spanPairing (fun y x ↦ c x y)) (spanPairing_injective (fun y x ↦ c x y))
  rw [Subspace.dual_finrank_eq] at h₁ h₂
  exact Nat.le_antisymm h₁ h₂

/-- The scalar kernel induces a perfect pairing on its finite-dimensional spans. -/
def spanPairingEquiv (c : X → Y → k)
    [FiniteDimensional k (rowSpan c)] [FiniteDimensional k (columnSpan c)] :
    rowSpan c ≃ₗ[k] Module.Dual k (columnSpan c) :=
  (spanPairing c).linearEquivOfInjective (spanPairing_injective c) <| by
    rw [Subspace.dual_finrank_eq]
    exact finrank_span_range_eq_finrank_span_range_flip c

end Reciprocity

end Quiver.RepSpace
