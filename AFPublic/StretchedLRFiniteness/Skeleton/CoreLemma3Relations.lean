/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Connectivity
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import Mathlib.Tactic
import AFPublic.Shared.GroupTheory.GroupAction.FiniteRelation
import AFPublic.Shared.FieldTheory.Galois.FactorAction
import AFPublic.StretchedLRFiniteness.Skeleton.SplitDiagonal
public import AFPublic.StretchedLRFiniteness.Skeleton.Bridges
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Transitive geometric labels and residue-relation cardinalities

## Main declarations

* `GeometricFactorLabels.isPretransitive_galoisAction`: transitivity over the full algebraic
  closure, with no finite-extension restriction.
* `GeometricFactorLabels.exists_common_character`: the equal nonzero supported row character.
* `ExtensionResidueSystem.toTestRelation`: a proper nonempty invariant Ext relation supplies
  exactly the existing `TestRelation` fields.

Source: companion `core-lemma-3` and the preceding factor-character bookkeeping. The
existence of residue relations is not asserted in this file. `ExtensionResidueSystem`
records their finite combinatorial shadow; the separate cycle-realization input connects
that shadow to actual local determinant deformation data.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

namespace GeometricFactorLabels

variable {σ τ : Type} {P : MvPolynomial (σ ⊕ τ) ℂ} (labels : GeometricFactorLabels P)

/-- An irreducible rational generic polynomial has a transitive geometric factor action. -/
theorem isPretransitive_galoisAction (hP : Irreducible (atGenericTarget P)) :
    MulAction.IsPretransitive
      (AlgebraicClosure (FractionRing (MvPolynomial τ ℂ)) ≃ₐ[
        FractionRing (MvPolynomial τ ℂ)] AlgebraicClosure (FractionRing (MvPolynomial τ ℂ)))
      labels.Label := by
  exact MvPolynomial.isPretransitive_factorAction_of_irreducible _ hP
    (fun i : labels.Label ↦ labels.factor i.index) (fun i ↦ labels.irreducible i.index)
    (fun i j h ↦ labels.labelEquiv.injective (labels.distinct _ _ h))
    labels.complete_label labels.smul_factor

end GeometricFactorLabels

namespace GeometricFactorLabels

variable {p : Pair} {D : TestDecomposition p} {t : Fin D.count}
    (labels : GeometricFactorLabels (D.test t).polynomial)

/-- Complete labels of a nonzero generic irreducible test cannot be empty. -/
theorem count_pos (hP : Irreducible (atGenericTarget (D.test t).polynomial)) :
    0 < labels.count := by
  by_contra hn
  have hz : labels.count = 0 := by lia
  have hu : IsUnit (atGeometricGenericTarget (D.test t).polynomial) := by
    apply labels.complete.isUnit_iff.mpr
    simp [hz]
  exact MvPolynomial.not_isUnit_map_of_irreducible (algebraMap _ _)
    (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)).injective hP hu

/-- Every geometric factor of a test has the same nonzero character on source support.
Galois transitivity preserves the base-defined gauge identity; divisor character rigidity
then upgrades it to the full algebraic-closure gauge identity. -/
theorem exists_common_character :
    ∃ χ : p.quiver.Vertex → ℤ,
      (∃ v, D.dimension t v ≠ 0 ∧ χ v ≠ 0) ∧
      ∀ i, labels.factor i ∈ semiInvariants (TargetAlgebraicClosure p.target)
        (D.dimension t) χ := by
  let K := TargetAlgebraicClosure p.target
  let B : CoordRep K p.quiver.Vertex p.target :=
    (arrowCoords p.target p.target K).symm
      (fun j ↦ algebraMap (MvPolynomial (RepVar p.target) ℂ) K (MvPolynomial.X j))
  let s := schofieldPolyLeft (D.test t).indexing B
  have hs : s ∈ semiInvariants K (D.dimension t) (eulerWeightRight p.target) :=
    schofieldPolyLeft_mem_semiInvariants _ B
  have hpoly : atFieldTarget (D.test t).polynomial (arrowCoords p.target p.target K B) =
      atGeometricGenericTarget (D.test t).polynomial := by
    simp only [atFieldTarget_eq_eval₂Hom, atGeometricGenericTarget_eq_eval₂,
      B, LinearEquiv.apply_symm_apply]
    refine MvPolynomial.eval₂Hom_congr rfl ?_ rfl
    funext a
    cases a with
    | inl i => rfl
    | inr j =>
      exact congrArg MvPolynomial.C
        (IsScalarTower.algebraMap_apply (MvPolynomial (RepVar p.target) ℂ)
          (TargetFunctionField p.target) K (MvPolynomial.X j))
  have hsEq : s = MvPolynomial.map (algebraMap ℂ K) (D.test t).gcd *
      atGeometricGenericTarget (D.test t).polynomial := by
    dsimp only [s]
    rw [(D.test t).field_factorization B, hpoly]
  have hs₀ : s ≠ 0 := by
    rw [hsEq]
    apply mul_ne_zero
    · exact fun hz ↦ (D.test t).isGcd.1
        (MvPolynomial.map_injective _ (algebraMap ℂ K).injective (hz.trans (map_zero _).symm))
    · exact fun hz ↦ (D.generic_irreducible t).ne_zero
        (MvPolynomial.map_injective _ (algebraMap (TargetFunctionField p.target) K).injective
          (hz.trans (map_zero _).symm))
  have hdvd (i : Fin labels.count) : labels.factor i ∣ s := by
    exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
      labels.complete.symm.dvd).trans (hsEq ▸ dvd_mul_left _ _)
  let i₀ : Fin labels.count := ⟨0, labels.count_pos (D.generic_irreducible t)⟩
  obtain ⟨χ, hχ⟩ := exists_weight_of_irreducible_dvd hs hs₀
    (labels.irreducible i₀) (hdvd i₀)
  have htrans := labels.isPretransitive_galoisAction (D.generic_irreducible t)
  let : MulAction.IsPretransitive
      (TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
        TargetAlgebraicClosure p.target) labels.Label := htrans
  have hall (i : Fin labels.count) : labels.factor i ∈ semiInvariants K (D.dimension t) χ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
        TargetAlgebraicClosure p.target) (⟨i₀⟩ : labels.Label) (⟨i⟩ : labels.Label)
    have hc := (hasPolynomialCharacter_of_mem_semiInvariants (algebraMap ℂ K) hχ).map g.toRingHom
    have hb : g.toRingHom.comp (algebraMap ℂ K) = algebraMap ℂ K := by
      ext c
      exact g.commutes (algebraMap ℂ (TargetFunctionField p.target) c)
    rw [hb] at hc
    have ha := labels.smul_factor g (⟨i₀⟩ : labels.Label)
    rw [hg] at ha
    exact mem_semiInvariants_of_dvd_hasPolynomialCharacter (algebraMap ℂ K) hs hs₀ (hdvd i)
      (hasPolynomialCharacter_of_associated ha hc)
  refine ⟨χ, ?_, hall⟩
  by_contra hn
  push Not at hn
  have hzero : labels.factor i₀ ∈ semiInvariants K (D.dimension t) 0 := by
    rw [← semiInvariants_eq_of_weight_eq_on_support (D.dimension t) χ 0
      (fun v hv ↦ hn v hv)]
    exact hχ
  have hQ : IsAcyclicBy p.quiver.height := p.quiver.increasing
  change labels.factor i₀ ∈ (semiInvariants K (D.dimension t) 0 : Set _) at hzero
  rw [semiInvariants_zero_eq_range_C hQ] at hzero
  obtain ⟨c, hc⟩ := hzero
  have hc₀ : c ≠ 0 := by
    intro hz
    exact (labels.irreducible i₀).ne_zero (by simpa [hz] using hc.symm)
  exact (labels.irreducible i₀).not_isUnit (hc ▸ hc₀.isUnit.map MvPolynomial.C)

end GeometricFactorLabels

/-- The finite shadow of residues attached to each off-diagonal Ext arrow.
No properness or column-count conclusion is included. -/
structure ExtensionResidueSystem {p : Pair} (D : TestDecomposition p) where
  labels : ∀ t, GeometricFactorLabels (D.test t).polynomial
  relation : ∀ t u, Fin (labels t).count → Fin (labels u).count → Prop
  nonempty : ∀ t u, t ≠ u → D.extArrow t u → ∃ i j, relation t u i j
  invariant : ∀ t u (g : TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
      TargetAlgebraicClosure p.target) i i' j j',
    Associated (MvPolynomial.map g.toRingHom ((labels t).factor i)) ((labels t).factor i') →
    Associated (MvPolynomial.map g.toRingHom ((labels u).factor j)) ((labels u).factor j') →
      (relation t u i j ↔ relation t u i' j')

namespace ExtensionResidueSystem

variable {p : Pair} {D : TestDecomposition p} (S : ExtensionResidueSystem D)

/-- Association invariance is equivariance for the canonical tagged label actions. -/
theorem invariant_labels (t u : Fin D.count)
    (g : TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
      TargetAlgebraicClosure p.target) (i : (S.labels t).Label) (j : (S.labels u).Label) :
    S.relation t u (g • i).index (g • j).index ↔ S.relation t u i.index j.index := by
  exact (S.invariant t u g _ _ _ _ ((S.labels t).smul_factor g i)
    ((S.labels u).smul_factor g j)).symm

/-- Properness is the only additional relation property needed to fill `TestRelation`. -/
theorem toTestRelation (t u : Fin D.count) (hgroups : D.group t ≠ D.group u)
    (hExt : D.extArrow t u) (hproper : ¬ ∀ i j, S.relation t u i j) :
    Nonempty (TestRelation p) := by
  classical
  let : MulAction.IsPretransitive
      (TargetAlgebraicClosure p.target ≃ₐ[TargetFunctionField p.target]
        TargetAlgebraicClosure p.target) (S.labels u).Label :=
    (S.labels u).isPretransitive_galoisAction (D.generic_irreducible u)
  have htu : t ≠ u := fun h ↦ hgroups (congrArg D.group h)
  obtain ⟨i, j, hij⟩ := S.nonempty t u htu hExt
  let R (i : (S.labels t).Label) (j : (S.labels u).Label) := S.relation t u i.index j.index
  obtain ⟨l, hl, hlm, hcard⟩ := MulAction.invariantRelation_column_card R
    (S.invariant_labels t u) ⟨⟨i⟩, ⟨j⟩, hij⟩
    (fun h ↦ hproper (fun i j ↦ h ⟨i⟩ ⟨j⟩))
  obtain ⟨χ, hχ₀, hχ⟩ := (S.labels t).exists_common_character
  refine ⟨{
    decomposition := D
    row := t
    column := u
    different_groups := hgroups
    extension := hExt
    rowLabels := S.labels t
    columnLabels := S.labels u
    rowCharacter := χ
    character_nonzero := hχ₀
    character := hχ
    relation := S.relation t u
    columnSize := l
    positive := hl
    proper := by simpa using hlm
    column_count := ?_
    columns_nonempty := (S.labels u).count_pos (D.generic_irreducible u)
    invariant := S.invariant t u }⟩
  intro j
  let e : {i : (S.labels t).Label // R i ⟨j⟩} ≃
      {i : Fin (S.labels t).count // S.relation t u i j} :=
    { toFun := fun i ↦ ⟨i.val.index, i.property⟩
      invFun := fun i ↦ ⟨⟨i.val⟩, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).symm.trans (hcard ⟨j⟩)

end ExtensionResidueSystem

end StretchedLRFiniteness.Skeleton
