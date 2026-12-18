/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Inputs
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorCharacter
import AFPublic.Shared.RingTheory.MvPolynomial.FactorCharacterAssembly
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Application bridges for the Stage-II skeleton -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace GeometricFactorLabels

variable {σ τ : Type} {P : MvPolynomial (σ ⊕ τ) ℂ} (labels : GeometricFactorLabels P)

local notation "F" => FractionRing (MvPolynomial τ ℂ)
local notation "L" => AlgebraicClosure F

/-- The factor polynomial is defined over the fixed rational-function field. -/
theorem map_geometricGenericTarget
    (g : L ≃ₐ[F] L) :
    MvPolynomial.map g.toRingHom (atGeometricGenericTarget P) =
      atGeometricGenericTarget P := by
  ext d
  simp [atGeometricGenericTarget, MvPolynomial.coeff_map]

/-- Each conjugate has exactly one label, by primality and pairwise nonassociation. -/
theorem existsUnique_conjugate
    (g : L ≃ₐ[F] L)
    (i : Fin labels.count) :
    ∃! j, Associated (MvPolynomial.map g.toRingHom (labels.factor i)) (labels.factor j) := by
  classical
  have hirr : Irreducible (MvPolynomial.map g.toRingHom (labels.factor i)) :=
    (labels.irreducible i).map (MvPolynomial.mapEquiv σ g.toRingEquiv)
  have hd : labels.factor i ∣ atGeometricGenericTarget P :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans labels.complete.symm.dvd
  have hmap := map_dvd (MvPolynomial.map g.toRingHom) hd
  rw [map_geometricGenericTarget] at hmap
  obtain ⟨j, _, hj⟩ := hirr.prime.dvd_finsetProd_iff labels.factor |>.mp
    (hmap.trans labels.complete.dvd)
  have ha := hirr.associated_of_dvd (labels.irreducible j) hj
  exact ⟨j, ha, fun k hk ↦ labels.distinct k j (hk.symm.trans ha)⟩

/-- Distinguish the label types of two systems even when their counts coincide. -/
structure Label where
  index : Fin labels.count
  deriving DecidableEq

/-- Labels are equivalent to the original finite indexing set. -/
def labelEquiv : labels.Label ≃ Fin labels.count where
  toFun := Label.index
  invFun := Label.mk
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

instance : Fintype labels.Label := Fintype.ofEquiv (Fin labels.count) labels.labelEquiv.symm

/-- The tagged label set has the original number of factors. -/
@[simp] theorem card_label : Fintype.card labels.Label = labels.count := by
  simpa using Fintype.card_congr labels.labelEquiv

/-- Products are unchanged by tagging the finite labels. -/
theorem prod_label_factor : (∏ i : labels.Label, labels.factor i.index) =
    ∏ i, labels.factor i := by
  exact Fintype.prod_equiv labels.labelEquiv _ _ (fun _ ↦ rfl)

/-- Completeness on the actual finite Galois set, as used in `core-lemma-2`. -/
theorem complete_label : Associated (atGeometricGenericTarget P)
    (∏ i : labels.Label, labels.factor i.index) := by
  rw [labels.prod_label_factor]
  exact labels.complete

/-- The unique representative of the conjugate factor. -/
def conjugate
    (g : L ≃ₐ[F] L)
    (i : labels.Label) : labels.Label :=
  ⟨(labels.existsUnique_conjugate g i.index).choose⟩

/-- The chosen permutation respects the actual polynomial representatives up to units. -/
theorem conjugate_factor
    (g : L ≃ₐ[F] L)
    (i : labels.Label) :
    Associated (MvPolynomial.map g.toRingHom (labels.factor i.index))
      (labels.factor (labels.conjugate g i).index) :=
  (labels.existsUnique_conjugate g i.index).choose_spec.1

/-- The Galois action supplied by complete, irreducible, distinct factor labels. -/
instance galoisAction : MulAction (L ≃ₐ[F] L) labels.Label where
  smul := labels.conjugate
  one_smul i := by
    apply labels.labelEquiv.injective
    apply labels.distinct
    change Associated (labels.factor (labels.conjugate 1 i).index) (labels.factor i.index)
    have he : MvPolynomial.map (1 : L ≃ₐ[F] L).toRingHom (labels.factor i.index) =
        labels.factor i.index := by
      ext d
      rfl
    exact he ▸ (labels.conjugate_factor 1 i).symm
  mul_smul g h i := by
    apply labels.labelEquiv.injective
    apply labels.distinct
    have hh := (labels.conjugate_factor h i).map (MvPolynomial.map g.toRingHom)
    have he : (MvPolynomial.map g.toRingHom)
        (MvPolynomial.map h.toRingHom (labels.factor i.index)) =
        MvPolynomial.map (g * h).toRingHom (labels.factor i.index) := by
      ext d
      rfl
    rw [he] at hh
    exact (labels.conjugate_factor (g * h) i).symm.trans
      (hh.trans (labels.conjugate_factor g (labels.conjugate h i)))

/-- The factor map is equivariant up to association. -/
theorem smul_factor
    (g : L ≃ₐ[F] L)
    (i : labels.Label) :
    Associated (MvPolynomial.map g.toRingHom (labels.factor i.index))
      (labels.factor (g • i).index) :=
  labels.conjugate_factor g i

end GeometricFactorLabels

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- The original relation on the canonically tagged finite label types. -/
def labelRelation (i : T.rowLabels.Label) (j : T.columnLabels.Label) : Prop :=
  T.relation i.index j.index

/-- The skeleton's association formulation gives precisely the action invariance
required by `MvPolynomial.exists_character_factor_of_generic_relation`. -/
theorem galois_invariant
    (g : TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
      TargetAlgebraicClosure p.target) (i : T.rowLabels.Label) (j : T.columnLabels.Label) :
    T.labelRelation (g • i) (g • j) ↔ T.labelRelation i j := by
  exact (T.invariant g _ _ _ _ (T.rowLabels.smul_factor g i)
    (T.columnLabels.smul_factor g j)).symm

/-- Constant column sizes are preserved by the canonical equivalence of label sets. -/
theorem column_card (j : T.columnLabels.Label) [DecidableRel T.labelRelation] :
    (Finset.univ.filter (fun i : T.rowLabels.Label ↦ T.labelRelation i j)).card =
      T.columnSize := by
  classical
  let e : {i : T.rowLabels.Label // T.labelRelation i j} ≃
      {i : Fin T.rowLabels.count // T.relation i j.index} :=
    { toFun := fun i ↦ ⟨i.val.index, i.property⟩
      invFun := fun i ↦ ⟨⟨i.val⟩, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = Nat.card {i : T.rowLabels.Label // T.labelRelation i j} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card {i : Fin T.rowLabels.count // T.relation i j.index} := Nat.card_congr e
    _ = T.columnSize := T.column_count j.index

end TestRelation

section Weights

variable {k Q : Type*} [Field k] [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] {α : Q → ℕ}

/-- Base-field inverse gauge substitutions, written in matrix coordinates. -/
def gaugeSubstitution (α : Q → ℕ)
    (g : GaugeGroup k Q (fun i ↦ Fin (α i) → k)) (i : RepVar α) :
    MvPolynomial (RepVar α) k :=
  matrixGaugePullback (matricesOfLinearGauge g) (MvPolynomial.X i)

/-- Gauge-character membership over an extension field implies the base-defined
polynomial substitution identity required by `core-lemma-2`. -/
theorem hasPolynomialCharacter_of_mem_semiInvariants
    {K : Type*} [Field K] [Infinite K] (base : k →+* K) {θ : Q → ℤ}
    {f : MvPolynomial (RepVar α) K} (hf : f ∈ semiInvariants K α θ) :
    MvPolynomial.HasPolynomialCharacter base (gaugeSubstitution α)
      (fun g ↦ (weightCharacter θ g : k)) f := by
  intro g
  let U := matricesOfLinearGauge g
  let V := fun i ↦ Matrix.GeneralLinearGroup.map base (U i)
  have he : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ MvPolynomial.map base (gaugeSubstitution α g i)) =
      (matrixGaugePullback V).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [MvPolynomial.eval₂Hom_X', gaugeSubstitution,
        map_matrixGaugePullback, MvPolynomial.map_X]
      rfl
  have hw : (weightCharacter θ (linearGaugeOfMatrices V) : K) =
      base (weightCharacter θ g : k) := by
    have hU : linearGaugeOfMatrices U = g := linearGaugeOfMatrices_matricesOfLinearGauge g
    rw [← hU]
    simp [weightCharacter, det_linearGaugeOfMatrices, V, Matrix.GeneralLinearGroup.map_det]
  change MvPolynomial.eval₂Hom MvPolynomial.C _ f = _
  rw [he]
  change matrixGaugePullback V f = _
  rw [matrixGaugePullback_eq_polynomialGaugePullback, hf, hw]
  exact MvPolynomial.smul_eq_C_mul _ _

/-- Units are constants and have weight zero, including any nonzero scalar factor. -/
theorem mem_semiInvariants_zero_of_isUnit {f : MvPolynomial (RepVar α) k}
    (hf : IsUnit f) : f ∈ semiInvariants k α 0 := by
  obtain ⟨c, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hf
  simpa only [smul_eq_mul, mul_one, MvPolynomial.smul_eq_C_mul] using
    (semiInvariants k α 0).smul_mem c (one_mem_semiInvariants (k := k) (α := α))

/-- Factorization upgrades the irreducible-factor theorem to every divisor of a
nonzero semi-invariant. No algebraic closure, spanning, or positivity is needed. -/
theorem exists_weight_of_dvd_semiInvariant [Infinite k] {θ : Q → ℤ}
    {s f : MvPolynomial (RepVar α) k} (hs : s ∈ semiInvariants k α θ)
    (hs0 : s ≠ 0) (hfs : f ∣ s) : ∃ γ : Q → ℤ, f ∈ semiInvariants k α γ := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs0 (zero_dvd_iff.mp hfs)).elim
  | unit f hf => exact ⟨0, mem_semiInvariants_zero_of_isUnit hf⟩
  | mul f r _ hr ih =>
    obtain ⟨γ, hγ⟩ := ih ((dvd_mul_left f r).trans hfs)
    obtain ⟨ε, hε⟩ := exists_weight_of_irreducible_dvd hs hs0 hr
      ((dvd_mul_right r f).trans hfs)
    exact ⟨ε + γ, mul_mem_semiInvariants hε hγ⟩

end Weights

namespace TestRelation

variable {p : Pair} (T : TestRelation p)

/-- The row characters in P7 have exactly the base-defined polynomial-character
form expected by the original-parameter theorem `core-lemma-2`. -/
theorem row_hasPolynomialCharacter (i : T.rowLabels.Label) :
    MvPolynomial.HasPolynomialCharacter
      ((algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)).comp
        ((algebraMap (MvPolynomial (RepVar p.target) ℂ) (TargetFunctionField p.target)).comp
          MvPolynomial.C))
      (gaugeSubstitution (T.decomposition.dimension T.row))
      (fun g ↦ (weightCharacter T.rowCharacter g : ℂ)) (T.rowLabels.factor i.index) := by
  exact hasPolynomialCharacter_of_mem_semiInvariants _ (T.character i.index)

end TestRelation

namespace ReducedDeterminant

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {α β : Q → ℕ} (P : ReducedDeterminant α β)

/-- A nonzero greatest common divisor forces at least one determinant evaluation
nonzero; otherwise zero itself would be a common divisor. -/
theorem exists_nonzero_evaluation :
    ∃ B : CoordRep ℂ Q β, schofieldPolyLeft P.indexing B ≠ 0 := by
  by_contra h
  push Not at h
  exact P.isGcd.1 (zero_dvd_iff.mp (P.isGcd.2.2 0 (by simp [h])))

/-- The source gcd always has a character, supplying the missing input to P6. -/
theorem exists_gcd_weight : ∃ γ : Q → ℤ, P.gcd ∈ semiInvariants ℂ α γ := by
  obtain ⟨B, hB⟩ := P.exists_nonzero_evaluation
  exact exists_weight_of_dvd_semiInvariant (schofieldPolyLeft_mem_semiInvariants P.indexing B)
    hB (P.isGcd.2.1 B)

end ReducedDeterminant

end StretchedLRFiniteness.Skeleton
