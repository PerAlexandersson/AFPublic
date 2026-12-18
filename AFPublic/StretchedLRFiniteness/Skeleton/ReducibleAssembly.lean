/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces

public import AFPublic.StretchedLRFiniteness.Skeleton.Bridges
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalReduction
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.FactorCharacterAssembly
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.FinitenessMain
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The factor-character contradiction and conditional finiteness

## Main declarations

* `TestRelation.SplitSpecialization`: the precise split-target data absent from P7.
* `TestRelation.not_of_splitSpecialization`: P6 and `core-lemma-2` exclude these data.
* `reducibleBranchAt_of_core_inputs`: completion at a coefficient with smaller degrees bounded.
* `finite_lrStretch_of_core_inputs`: the main conditional finiteness theorem using P6 and P7.

Source: companion `core-completion-of-the-argument`, `core-lemma-1`, `core-lemma-2`,
and `core-lemma-3`. The split specialization is an explicit hypothesis, not a proved
geometric construction. P7 depends on a smaller-coefficient bound, so the first branch
conclusion retains this bound; the main theorem supplies it by strong induction.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace LittlewoodRichardson

section Scalars

variable {k K σ Γ : Type*} [CommRing k] [Field K]

/-- Association over a field is multiplication by a nonzero constant polynomial. -/
theorem exists_scalar_mul_of_associated {P Q : MvPolynomial σ K} (h : Associated P Q) :
    ∃ c : Kˣ, P = MvPolynomial.C (c : K) * Q := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨c, rfl⟩ := hc
  exact ⟨c, by rw [← hu, huc, mul_comm]⟩

/-- Polynomial characters are unchanged by association over the coefficient field. -/
theorem hasPolynomialCharacter_of_associated
    {base : k →+* K} {a : Γ → σ → MvPolynomial σ k} {χ : Γ → k}
    {P Q : MvPolynomial σ K} (h : Associated P Q)
    (hP : MvPolynomial.HasPolynomialCharacter base a χ P) :
    MvPolynomial.HasPolynomialCharacter base a χ Q := by
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated h.symm
  rw [hc]
  exact hP.C_mul _

end Scalars

/-- Every nonzero integral weight has a positive primitive generator on its support.
We maximize the positive common divisor, bounded by one nonzero coordinate. -/
theorem exists_primitiveWeight_multiple {Q : Type} {α : Q → ℕ} {θ : Q → ℤ}
    (hθ : ∃ i, α i ≠ 0 ∧ θ i ≠ 0) :
    ∃ (q : ℕ) (χ : Q → ℤ), 0 < q ∧ PrimitiveWeight α χ ∧
      ∀ i, α i ≠ 0 → θ i = (q : ℤ) * χ i := by
  classical
  obtain ⟨v, hαv, hθv⟩ := hθ
  let D : ℕ → Prop := fun n ↦ 0 < n ∧
    ∃ η : Q → ℤ, ∀ i, α i ≠ 0 → θ i = (n : ℤ) * η i
  have hbound {n : ℕ} (hn : D n) : n ≤ (θ v).natAbs := by
    obtain ⟨_, η, hη⟩ := hn
    have hd : (n : ℤ) ∣ θ v := ⟨η v, hη v hαv⟩
    simpa using Int.natAbs_le_of_dvd_ne_zero hd hθv
  have h1 : D 1 := ⟨by lia, θ, by simp⟩
  let q := Nat.findGreatest D (θ v).natAbs
  obtain ⟨hq, χ, hχ⟩ := Nat.findGreatest_spec (hbound h1) h1
  have hχv : χ v ≠ 0 := by
    intro hz
    exact hθv (by rw [hχ v hαv, hz, mul_zero])
  refine ⟨q, χ, hq, ⟨⟨v, hαv, hχv⟩, ?_⟩, hχ⟩
  rintro n ⟨η, hη⟩
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by lia
    exact hχv (by rw [hη v hαv, hn0]; simp)
  have hqn : D (q * n) := by
    refine ⟨Nat.mul_pos hq hn, η, ?_⟩
    intro i hi
    rw [hχ i hi, hη i hi, Nat.cast_mul, mul_assoc]
  have hle : q * n ≤ q := Nat.le_findGreatest (hbound hqn) hqn
  nlinarith

section Characters

variable {k K Q : Type*} [Field k] [Infinite k] [Field K] [Infinite K]
  [Fintype Q] {α : Q → ℕ}

private theorem eq_zero_of_units_zpow (e : ℤ) (he : ∀ u : kˣ, u ^ e = 1) : e = 0 := by
  have hp : (Polynomial.X : Polynomial k) ^ e.natAbs = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono
    intro t ht
    have ht0 : t ≠ 0 := by simpa using ht
    have hv := congrArg (fun u : kˣ ↦ (u : k))
      ((pow_natAbs_eq_one).mpr (he (Units.mk0 t ht0)))
    simpa using hv
  have hd := congrArg Polynomial.natDegree hp
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hd
  exact Int.natAbs_eq_zero.mp hd

/-- Determinant characters determine vertex weights on the actual source support. -/
theorem support_eq_of_weightCharacter_eq {θ η : Q → ℤ}
    (h : ∀ g : GaugeGroup k Q (fun i ↦ Fin (α i) → k),
      weightCharacter θ g = weightCharacter η g) :
    ∀ i, α i ≠ 0 → θ i = η i := by
  classical
  intro i hi
  suffices θ i - η i = 0 by lia
  apply eq_zero_of_units_zpow (k := k)
  intro u
  let j : Fin (α i) := ⟨0, Nat.pos_of_ne_zero hi⟩
  let g : GaugeGroup k Q (fun r ↦ Fin (α r) → k) :=
    Function.update 1 i (coordinateScale j u)
  have hd (r : Q) : LinearEquiv.det (g r) = if r = i then u else 1 := by
    by_cases hr : r = i
    · subst r
      simp [g, det_coordinateScale]
    · simp [g, hr]
  have he := h g
  simp only [weightCharacter] at he
  simp_rw [hd] at he
  have hu : u ^ θ i = u ^ η i := by simpa using he
  simp [zpow_sub, hu]

omit [Infinite k] in
/-- Off the support, the gauge space is zero-dimensional and its determinant is one. -/
theorem weightCharacter_eq_of_support_eq {θ η : Q → ℤ}
    (h : ∀ i, α i ≠ 0 → θ i = η i)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    weightCharacter θ g = weightCharacter η g := by
  classical
  unfold weightCharacter
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : α i = 0
  · have hd : LinearEquiv.det (g i) = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
      let : IsEmpty (Fin (α i)) := ⟨fun x ↦ by have := x.isLt; lia⟩
      exact Matrix.det_isEmpty
    simp [hd]
  · rw [h i hi]

omit [Infinite k] in
/-- Multiplying an integral weight raises its determinant character to a power. -/
theorem weightCharacter_nsmul (θ : Q → ℤ) (l : ℕ)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) :
    weightCharacter (l • θ) g = weightCharacter θ g ^ l := by
  simp [weightCharacter, zpow_mul, mul_comm, Finset.prod_pow]

variable [Quiver Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- A divisor already has some integral weight. Its identity under base-field gauges
identifies that weight on the support, and hence under all extension-field gauges.
This avoids assuming a character-descent bridge in the geometric input. -/
theorem mem_semiInvariants_of_dvd_hasPolynomialCharacter
    (base : k →+* K) {s f : MvPolynomial (RepVar α) K} {ε θ : Q → ℤ}
    (hs : s ∈ semiInvariants K α ε) (hs0 : s ≠ 0) (hfs : f ∣ s)
    (hf : MvPolynomial.HasPolynomialCharacter base (gaugeSubstitution α)
      (fun g ↦ (weightCharacter θ g : k)) f) :
    f ∈ semiInvariants K α θ := by
  obtain ⟨η, hη⟩ := exists_weight_of_dvd_semiInvariant hs hs0 hfs
  have hf0 : f ≠ 0 := ne_zero_of_dvd_ne_zero hs0 hfs
  have hchar := hasPolynomialCharacter_of_mem_semiInvariants base hη
  have he : ∀ g : GaugeGroup k Q (fun i ↦ Fin (α i) → k),
      weightCharacter η g = weightCharacter θ g := by
    intro g
    apply Units.ext
    apply base.injective
    apply MvPolynomial.C_injective
    exact mul_right_cancel₀ hf0 ((hchar g).symm.trans (hf g))
  have hsupp := support_eq_of_weightCharacter_eq he
  intro g
  rw [hη g, weightCharacter_eq_of_support_eq hsupp]

end Characters

section Parameters

variable {σ τ : Type}

/-- Reinterpret the target variables as coefficients, as required by `core-lemma-2`. -/
def parameterPolynomial (P : MvPolynomial (σ ⊕ τ) ℂ) :
    MvPolynomial σ (MvPolynomial τ ℂ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (MvPolynomial.X j))) P

/-- The parameter-field presentation agrees with the skeleton's generic fibre. -/
theorem map_parameterPolynomial (P : MvPolynomial (σ ⊕ τ) ℂ) :
    MvPolynomial.map (algebraMap (MvPolynomial τ ℂ) (FractionRing (MvPolynomial τ ℂ)))
      (parameterPolynomial P) = atGenericTarget P := by
  unfold parameterPolynomial atGenericTarget
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext c : 1
    simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.algebraMap_apply]
    exact congrArg MvPolynomial.C
      (IsScalarTower.algebraMap_apply ℂ (MvPolynomial τ ℂ)
        (FractionRing (MvPolynomial τ ℂ)) c).symm
  · funext i
    cases i <;> simp
  · rfl

end Parameters

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- Generic target coordinates give a genuine coordinate representation. -/
def genericTarget : CoordRep (TargetFunctionField β) Q β :=
  (arrowCoords β β (TargetFunctionField β)).symm
    (fun i ↦ algebraMap (MvPolynomial (RepVar β) ℂ) _ (MvPolynomial.X i))

/-- Specializing the universal determinant is the usual Schofield polynomial. -/
theorem atGenericTarget_determinant :
    atGenericTarget (determinantPolynomial P.indexing) =
      schofieldPolyLeft P.indexing (genericTarget (β := β)) := by
  unfold atGenericTarget determinantPolynomial schofieldPolyLeft
  rw [MvPolynomial.eval₂Hom_map_hom]
  have hc : (algebraMap ℂ (MvPolynomial (RepVar α) (TargetFunctionField β))).comp
      (Int.castRingHom ℂ) = Int.castRingHom _ := by ext; simp
  rw [hc]
  simp [genericTarget]

/-- The generic determinant retains the gcd factorization. -/
theorem generic_factorization :
    schofieldPolyLeft P.indexing (genericTarget (β := β)) =
      MvPolynomial.map (algebraMap ℂ (TargetFunctionField β)) P.gcd *
        atGenericTarget P.polynomial := by
  have he : atGenericTarget (MvPolynomial.rename Sum.inl P.gcd) =
      MvPolynomial.map (algebraMap ℂ (TargetFunctionField β)) P.gcd := by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename Sum.inl P.gcd) = _
    rw [MvPolynomial.eval₂Hom_rename, MvPolynomial.map_eq_eval₂Hom_C_comp]
    rfl
  rw [← P.atGenericTarget_determinant, P.factorization, ← he]
  exact map_mul (MvPolynomial.eval₂Hom _ _) _ _

/-- Every generic reduced determinant divides a nonzero semi-invariant, once its
own nonvanishing is known. This is enough to identify characters of its factors. -/
theorem exists_generic_weight_space (hP : atGenericTarget P.polynomial ≠ 0) :
    ∃ s : MvPolynomial (RepVar α) (TargetFunctionField β),
      s ∈ semiInvariants (TargetFunctionField β) α (eulerWeightRight β) ∧
      s ≠ 0 ∧ atGenericTarget P.polynomial ∣ s := by
  refine ⟨_, schofieldPolyLeft_mem_semiInvariants P.indexing (genericTarget (β := β)),
    ?_, ?_⟩
  · rw [P.generic_factorization]
    exact mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.map_injective _
      (algebraMap ℂ (TargetFunctionField β)).injective)).mpr P.isGcd.1) hP
  · rw [P.generic_factorization]
    exact dvd_mul_left _ _

/-- Nonvanishing of the generic reduced polynomial already implies positivity of
its dimension pair; it need not be included in the geometric specialization data. -/
theorem positive_of_generic_ne_zero (hP : atGenericTarget P.polynomial ≠ 0) :
    IsPositivePair α β := by
  have hs0 : schofieldPolyLeft P.indexing (genericTarget (β := β)) ≠ 0 := by
    rw [P.generic_factorization]
    exact mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.map_injective _
      (algebraMap ℂ (TargetFunctionField β)).injective)).mpr P.isGcd.1) hP
  have hdet0 : determinantPolynomial P.indexing ≠ 0 := by
    intro hz
    rw [← P.atGenericTarget_determinant, hz] at hs0
    exact hs0 (map_zero (MvPolynomial.eval₂Hom _ _))
  refine ⟨?_, (genericHom_eq_zero_iff_schofieldDetPoly_ne_zero P.indexing).mpr hdet0⟩
  rw [← card_VIdx_sub_card_AIdx α β]
  have he := Fintype.card_congr P.indexing
  rw [he, sub_self]

end ReducedDeterminant

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- Fix a gcd weight using the proved gcd-character bridge. -/
def gcdWeight : Q → ℤ := Classical.choose P.exists_gcd_weight

/-- The selected weight really is the gcd's weight. -/
theorem gcd_mem_gcdWeight : P.gcd ∈ semiInvariants ℂ α P.gcdWeight :=
  Classical.choose_spec P.exists_gcd_weight

end ReducedDeterminant

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- The equal row-label characters descend to the original parameter polynomial. -/
theorem row_parameter_character :
    MvPolynomial.HasPolynomialCharacter MvPolynomial.C
      (gaugeSubstitution (T.decomposition.dimension T.row))
      (fun g ↦ (weightCharacter (T.rowLabels.count • T.rowCharacter) g : ℂ))
      (parameterPolynomial (T.decomposition.test T.row).polynomial) := by
  classical
  have hprod := MvPolynomial.HasPolynomialCharacter.prod Finset.univ
    (fun i : T.rowLabels.Label ↦ T.rowLabels.factor i.index)
    (fun i _ ↦ T.row_hasPolynomialCharacter i)
  have hprod' : MvPolynomial.HasPolynomialCharacter
      ((algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)).comp
        ((algebraMap (MvPolynomial (RepVar p.target) ℂ) (TargetFunctionField p.target)).comp
          MvPolynomial.C))
      (gaugeSubstitution (T.decomposition.dimension T.row))
      (fun g ↦ (weightCharacter (T.rowLabels.count • T.rowCharacter) g : ℂ))
      (∏ i : T.rowLabels.Label, T.rowLabels.factor i.index) := by
    simpa only [Finset.card_univ, GeometricFactorLabels.card_label, weightCharacter_nsmul,
      Units.val_pow_eq_pow_val] using hprod
  obtain ⟨c, hc⟩ := exists_scalar_mul_of_associated T.rowLabels.complete_label
  have hgeneric := MvPolynomial.HasPolynomialCharacter.of_map_eq_smul
    (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
    (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)).injective
    hprod' c (by simpa only [Units.smul_def, MvPolynomial.smul_eq_C_mul,
      atGeometricGenericTarget] using hc)
  apply MvPolynomial.HasPolynomialCharacter.of_map
    (algebraMap (MvPolynomial (RepVar p.target) ℂ) (TargetFunctionField p.target))
    (IsFractionRing.injective _ _)
  rw [map_parameterPolynomial]
  exact hgeneric

/-- The total row character survives every target specialization. -/
theorem row_specialization_character {K : Type} [Field K]
    (base : ℂ →+* K) (point : RepVar p.target → K) :
    MvPolynomial.HasPolynomialCharacter base
      (gaugeSubstitution (T.decomposition.dimension T.row))
      (fun g ↦ (weightCharacter (T.rowLabels.count • T.rowCharacter) g : ℂ))
      (MvPolynomial.map (MvPolynomial.eval₂Hom base point)
        (parameterPolynomial (T.decomposition.test T.row).polynomial)) := by
  have hb : (MvPolynomial.eval₂Hom base point).comp MvPolynomial.C = base := by
    ext c
    simp
  simpa only [hb] using T.row_parameter_character.map (MvPolynomial.eval₂Hom base point)

/-- The split-target conclusion used in the companion's completion argument.

The diagonal target is the row group's target summand. In its rational-function
field, the row specialization is associated to that diagonal reduced determinant;
the column specialization has a simple root on the prescribed curve. These facts
are not fields of `TestDecomposition` or `TestRelation`. Primitive-ray normalization
and the diagonal residual character are proved below, not assumed.

Polynomial curves are allowed by the proved `core-lemma-2`; an affine transverse
line is a special case. No factor-existence or factor-exclusion conclusion is assumed.
-/
structure SplitSpecialization where
  diagonal : ReducedDeterminant (T.decomposition.dimension T.row)
    (T.decomposition.groupTarget (T.decomposition.group T.row))
  point : RepVar p.target →
    TargetFunctionField (T.decomposition.groupTarget (T.decomposition.group T.row))
  row_nonzero : MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) point)
    (parameterPolynomial (T.decomposition.test T.row).polynomial) ≠ 0
  row_diagonal : Associated
    (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) point)
      (parameterPolynomial (T.decomposition.test T.row).polynomial))
    (atGenericTarget diagonal.polynomial)
  line : RepVar (T.decomposition.dimension T.column) →
    Polynomial (TargetFunctionField
      (T.decomposition.groupTarget (T.decomposition.group T.row)))
  root : TargetFunctionField (T.decomposition.groupTarget (T.decomposition.group T.row))
  root_zero : (MvPolynomial.eval₂Hom Polynomial.C line
    (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) point)
      (parameterPolynomial (T.decomposition.test T.column).polynomial))).eval root = 0
  root_simple : (MvPolynomial.eval₂Hom Polynomial.C line
    (MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) point)
      (parameterPolynomial (T.decomposition.test T.column).polynomial))).derivative.eval root ≠ 0

/-- The diagonal residual character follows from the associated row specialization,
its descended total character, and the proved gcd-character bridge. -/
theorem SplitSpecialization.diagonal_character (S : T.SplitSpecialization) :
    ∀ i, T.decomposition.dimension T.row i ≠ 0 →
      eulerWeightRight (T.decomposition.groupTarget (T.decomposition.group T.row)) i -
        S.diagonal.gcdWeight i = (T.rowLabels.count : ℤ) * T.rowCharacter i := by
  let β := T.decomposition.groupTarget (T.decomposition.group T.row)
  let α := T.decomposition.dimension T.row
  let base : ℂ →+* TargetFunctionField β := algebraMap ℂ _
  have hd := hasPolynomialCharacter_of_associated S.row_diagonal
    (T.row_specialization_character base S.point)
  have hg := (hasPolynomialCharacter_of_mem_semiInvariants (RingHom.id ℂ)
    S.diagonal.gcd_mem_gcdWeight).map base
  have hg' : MvPolynomial.HasPolynomialCharacter base (gaugeSubstitution α)
      (fun g ↦ (weightCharacter S.diagonal.gcdWeight g : ℂ))
      (MvPolynomial.map base S.diagonal.gcd) := by
    simpa only [RingHom.comp_id] using hg
  let s := schofieldPolyLeft S.diagonal.indexing (ReducedDeterminant.genericTarget (β := β))
  have hs : s ∈ semiInvariants (TargetFunctionField β) α (eulerWeightRight β) :=
    schofieldPolyLeft_mem_semiInvariants _ _
  have hs0 : s ≠ 0 := by
    dsimp [s]
    rw [S.diagonal.generic_factorization]
    exact mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.map_injective _
      base.injective)).mpr S.diagonal.isGcd.1)
      (S.row_diagonal.ne_zero_iff.mp S.row_nonzero)
  have hfull : MvPolynomial.HasPolynomialCharacter base (gaugeSubstitution α)
      (fun g ↦ (weightCharacter (S.diagonal.gcdWeight +
        T.rowLabels.count • T.rowCharacter) g : ℂ)) s := by
    intro g
    dsimp [s]
    rw [S.diagonal.generic_factorization]
    change MvPolynomial.eval₂ MvPolynomial.C _ (_ * _) = _
    rw [MvPolynomial.eval₂_mul, hg' g, hd g]
    have he : weightCharacter (S.diagonal.gcdWeight +
        T.rowLabels.count • T.rowCharacter) g =
        weightCharacter S.diagonal.gcdWeight g *
          weightCharacter (T.rowLabels.count • T.rowCharacter) g := by
      simp [weightCharacter, zpow_add, Finset.prod_mul_distrib]
    rw [he, Units.val_mul, map_mul, MvPolynomial.C_mul]
    ring
  have hc := hasPolynomialCharacter_of_mem_semiInvariants base hs
  have he : ∀ g : GaugeGroup ℂ p.quiver.Vertex (fun i ↦ Fin (α i) → ℂ),
      weightCharacter (S.diagonal.gcdWeight + T.rowLabels.count • T.rowCharacter) g =
        weightCharacter (eulerWeightRight β) g := by
    intro g
    apply Units.ext
    apply base.injective
    apply MvPolynomial.C_injective
    exact mul_right_cancel₀ hs0 ((hfull g).symm.trans (hc g))
  intro i hi
  have hi' := support_eq_of_weightCharacter_eq he i hi
  change S.diagonal.gcdWeight i + (T.rowLabels.count : ℤ) * T.rowCharacter i =
    eulerWeightRight β i at hi'
  lia

/-- Apply the merged original-parameter specialization theorem to the actual labels.
All Galois actions, equivariance, finite column counts and polynomial characters are
supplied by `Bridges.lean`. -/
theorem exists_character_factor_of_splitSpecialization (S : T.SplitSpecialization) :
    ∃ G J : MvPolynomial (RepVar (T.decomposition.dimension T.row))
        (TargetFunctionField (T.decomposition.groupTarget (T.decomposition.group T.row))),
      MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℂ _) S.point)
        (parameterPolynomial (T.decomposition.test T.row).polynomial) = G * J ∧
      G ≠ 0 ∧ J ≠ 0 ∧
      MvPolynomial.HasPolynomialCharacter (algebraMap ℂ _)
        (gaugeSubstitution (T.decomposition.dimension T.row))
        (fun g ↦ (weightCharacter T.rowCharacter g : ℂ) ^ T.columnSize) G := by
  classical
  obtain ⟨u, hu⟩ := T.columnLabels.complete_label.symm
  obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  obtain ⟨c, rfl⟩ := hc
  have hQ : atGeometricGenericTarget (T.decomposition.test T.column).polynomial =
      MvPolynomial.C (c : TargetAlgebraicClosure p.target) *
        ∏ j : T.columnLabels.Label, T.columnLabels.factor j.index := by
    rw [← hu, huc, mul_comm]
  have hpP : (∏ i : T.rowLabels.Label, T.rowLabels.factor i.index) ∣
      MvPolynomial.map (algebraMap (TargetFunctionField p.target)
        (TargetAlgebraicClosure p.target))
        (MvPolynomial.map (algebraMap (MvPolynomial (RepVar p.target) ℂ)
          (TargetFunctionField p.target))
          (parameterPolynomial (T.decomposition.test T.row).polynomial)) := by
    rw [map_parameterPolynomial]
    exact T.rowLabels.complete_label.symm.dvd
  have hqQ : MvPolynomial.map (algebraMap (TargetFunctionField p.target)
      (TargetAlgebraicClosure p.target))
      (MvPolynomial.map (algebraMap (MvPolynomial (RepVar p.target) ℂ)
        (TargetFunctionField p.target))
        (parameterPolynomial (T.decomposition.test T.column).polynomial)) =
      MvPolynomial.C (c : TargetAlgebraicClosure p.target) *
        ∏ j : T.columnLabels.Label, T.columnLabels.factor j.index := by
    rw [map_parameterPolynomial]
    exact hQ
  exact MvPolynomial.exists_character_factor_of_generic_relation
    (E := TargetFunctionField p.target) (M := TargetAlgebraicClosure p.target)
    (algebraMap ℂ _) (gaugeSubstitution (T.decomposition.dimension T.row))
    (fun g ↦ (weightCharacter T.rowCharacter g : ℂ))
    (parameterPolynomial (T.decomposition.test T.row).polynomial)
    (parameterPolynomial (T.decomposition.test T.column).polynomial)
    (fun i : T.rowLabels.Label ↦ T.rowLabels.factor i.index)
    (fun j : T.columnLabels.Label ↦ T.columnLabels.factor j.index)
    (fun i ↦ (T.rowLabels.irreducible i.index).ne_zero)
    (fun i j hij ↦ T.rowLabels.labelEquiv.injective (T.rowLabels.distinct _ _ hij))
    T.rowLabels.smul_factor T.columnLabels.smul_factor hpP c hqQ
    T.row_hasPolynomialCharacter T.labelRelation T.galois_invariant
    T.columnSize (fun j ↦ T.column_card j) S.point S.row_nonzero
    S.line S.root S.root_zero S.root_simple

/-- P6 excludes the factor constructed by `core-lemma-2` after diagonal specialization. -/
theorem not_of_splitSpecialization (h₁ : CoreLemma1) (S : T.SplitSpecialization) : False := by
  obtain ⟨q, χ, hq, hχ, hrow⟩ := exists_primitiveWeight_multiple T.character_nonzero
  obtain ⟨G, J, hfactor, _, _, hchar⟩ := T.exists_character_factor_of_splitSpecialization S
  have hdiag0 := S.row_diagonal.ne_zero_iff.mp S.row_nonzero
  have hGdiag : G ∣ atGenericTarget S.diagonal.polynomial :=
    (show G ∣ _ from ⟨J, hfactor⟩).trans S.row_diagonal.dvd
  obtain ⟨s, hs, hs0, hds⟩ := S.diagonal.exists_generic_weight_space hdiag0
  have hchar' : MvPolynomial.HasPolynomialCharacter (algebraMap ℂ _)
      (gaugeSubstitution (T.decomposition.dimension T.row))
      (fun g ↦ (weightCharacter (T.columnSize • T.rowCharacter) g : ℂ)) G := by
    simpa only [weightCharacter_nsmul, Units.val_pow_eq_pow_val] using hchar
  have hmem := mem_semiInvariants_of_dvd_hasPolynomialCharacter (algebraMap ℂ _)
    hs hs0 (hGdiag.trans hds) hchar'
  have hsupp : ∀ i, T.decomposition.dimension T.row i ≠ 0 →
      (T.columnSize • T.rowCharacter) i =
        ((T.columnSize * q) • χ) i := by
    intro i hi
    change (T.columnSize : ℤ) * T.rowCharacter i =
      ((T.columnSize * q : ℕ) : ℤ) * χ i
    rw [hrow i hi, Nat.cast_mul, mul_assoc]
  have hmem' : G ∈ semiInvariants
      (TargetFunctionField (T.decomposition.groupTarget (T.decomposition.group T.row)))
      (T.decomposition.dimension T.row) ((T.columnSize * q) • χ) := by
    intro g
    rw [hmem g, weightCharacter_eq_of_support_eq hsupp]
  have hm : 0 < T.rowLabels.count * q :=
    Nat.mul_pos (lt_trans T.positive T.proper) hq
  have hl : 0 < T.columnSize * q := Nat.mul_pos T.positive hq
  have hlm : T.columnSize * q < T.rowLabels.count * q :=
    Nat.mul_lt_mul_of_pos_right T.proper hq
  exact (h₁ p.quiver _ _ (S.diagonal.positive_of_generic_ne_zero hdiag0) S.diagonal).2 _ _ _
    S.diagonal.gcd_mem_gcdWeight hm hχ (by
      intro i hi
      rw [SplitSpecialization.diagonal_character T S i hi, hrow i hi, Nat.cast_mul, mul_assoc])
    _ hl hlm ⟨G, hGdiag, hmem'⟩

end TestRelation

/-- The outstanding split-target construction, restricted to reduced admissible pairs.
It contains precisely the specialization and diagonal data above, rather
than an intermediate-factor obstruction or a branch conclusion. -/
def SplitSpecializationInput : Prop :=
  ∀ p : Pair, p.IsReduced → HasLRSubpairRealizations p →
    ∀ T : TestRelation p, Nonempty T.SplitSpecialization

/-- The completion conclusion at a coefficient where smaller LR degrees are bounded.
The smaller bound is needed by P7; it cannot be dropped from the direct assembly. -/
def ReducibleBranchAt (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ p : Pair,
    p.coeff = k → p.IsReduced → HasLRSubpairRealizations p →
      B < p.sourceDegree → B < p.targetDegree → p.DetIrreducible

/-- Completion of the reducible branch, retaining exactly P7's smaller-bound premise. -/
theorem reducibleBranchAt_of_core_inputs
    (h₁ : CoreLemma1) (h₃ : CoreLemma3) (hSplit : SplitSpecializationInput)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) : ReducibleBranchAt k := by
  obtain ⟨B, hB⟩ := h₃ k D hk hD
  refine ⟨B, ?_⟩
  intro p hpk hp hLR hsrc htgt
  by_contra hirr
  obtain ⟨T⟩ := hB p hpk hp hLR hirr hsrc htgt
  obtain ⟨S⟩ := hSplit p hp hLR T
  exact T.not_of_splitSpecialization h₁ S

/-- P3--P7 bound terminal degrees once smaller coefficients are bounded.
This is the completion step needed inside the least-failure induction. -/
theorem terminalSourceDegreeBound_of_core_inputs
    (hTr : DegreeTransfer) (hRed : ReducedPairExists) (hIrr : IrreducibleBranch)
    (h₁ : CoreLemma1) (h₃ : CoreLemma3) (hSplit : SplitSpecializationInput)
    {k D : ℕ} (hk : 1 ≤ k) (hD : SmallerLRBound k D) :
    ∃ E, TerminalSourceDegreeBound k E := by
  obtain ⟨R, hR⟩ := hRed k D hk hD
  obtain ⟨A, hA⟩ := hIrr k hk
  obtain ⟨B, hB⟩ := reducibleBranchAt_of_core_inputs h₁ h₃ hSplit hk hD
  obtain ⟨E, hE⟩ := hTr.exists_terminal_source_bound k (max R (max A B))
  refine ⟨E, fun p hp hpk ↦ hE p hp hpk ?_⟩
  by_contra hmin
  obtain ⟨q, hqk, hq, hLR, hsq, htq⟩ := hR p hp hpk (by lia) (by lia)
  have hirq := hB q hqk hq hLR (by lia) (by lia)
  have hm := hA q hqk hq hLR hirq
  lia

/-- The concrete least-failure induction, with P6 and P7 replacing the old
`ReducibleBranch` hypothesis. The additional geometric input is explicitly named. -/
theorem exists_lrDim_bound_of_core_inputs
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1) (h₃ : CoreLemma3)
    (hSplit : SplitSpecializationInput) :
    ∀ k, 1 ≤ k → ∃ D, ∀ T : LRTriple,
      lrStretch T.lam T.mu T.nu 1 = k → lrDim T.lam T.mu T.nu ≤ D := by
  exact exists_lrDim_bound_of_terminal_bounds hRec
    (fun _ _ hk hD ↦ terminalSourceDegreeBound_of_core_inputs hTr hRed hIrr h₁ h₃ hSplit hk hD)

/-- Conditional LR finiteness with numerical reciprocal reduction and P3--P7,
together with the explicit outstanding split-target construction. -/
theorem finite_lrStretch_of_core_inputs
    (hRec : ReciprocalReduction) (hTr : DegreeTransfer) (hRed : ReducedPairExists)
    (hIrr : IrreducibleBranch) (h₁ : CoreLemma1) (h₃ : CoreLemma3)
    (hSplit : SplitSpecializationInput) {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ ↦ lrStretch lam μ ν n) ∧ f 1 = k}.Finite := by
  apply (finite_lrStretch_iff_exists_lrDim_le' hk).mpr
  obtain ⟨D, hD⟩ := exists_lrDim_bound_of_core_inputs
    hRec hTr hRed hIrr h₁ h₃ hSplit k hk
  exact ⟨D, fun lam μ ν hcoeff ↦ hD ⟨lam, μ, ν⟩ hcoeff⟩

end StretchedLRFiniteness.Skeleton
