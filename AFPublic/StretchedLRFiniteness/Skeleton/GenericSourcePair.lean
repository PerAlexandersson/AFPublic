/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.StretchedLRFiniteness.Skeleton.CommonBaseIdeal
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.StretchedLRFiniteness.Skeleton.TestFixedDivisor
import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import AFPublic.Shared.RingTheory.MvPolynomial.IndependentCoprime
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Two generic sources for the test determinants

The two source blocks have disjoint variables. Primitivity over the target
polynomial ring gives relative primeness, which survives passage to the field
of the source variables.
-/

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)

/-- The field of the two independent source blocks. -/
public abbrev genericSourceField (i j : Fin D.count) : Type :=
  FractionRing (MvPolynomial (RepVar (D.dimension i) ⊕ RepVar (D.dimension j)) ℂ)

/-- The generic source in the first block. -/
@[expose] public def genericSourceLeft (i j : Fin D.count) :
    CoordRep (D.genericSourceField i j) p.quiver.Vertex (D.dimension i) :=
  (arrowCoords (D.dimension i) (D.dimension i) (D.genericSourceField i j)).symm fun a ↦
    algebraMap (MvPolynomial (RepVar (D.dimension i) ⊕ RepVar (D.dimension j)) ℂ)
      (D.genericSourceField i j) (X (Sum.inl a))

/-- The generic source in the second block. -/
@[expose] public def genericSourceRight (i j : Fin D.count) :
    CoordRep (D.genericSourceField i j) p.quiver.Vertex (D.dimension j) :=
  (arrowCoords (D.dimension j) (D.dimension j) (D.genericSourceField i j)).symm fun a ↦
    algebraMap (MvPolynomial (RepVar (D.dimension i) ⊕ RepVar (D.dimension j)) ℂ)
      (D.genericSourceField i j) (X (Sum.inr a))

private def fullTestSourcePolynomial (t : Fin D.count) :
    MvPolynomial (RepVar (D.dimension t)) (MvPolynomial (RepVar p.target) ℂ) :=
  sumAlgEquiv ℂ _ _ (determinantPolynomial (D.test t).indexing)

private theorem eval_fullTestSourcePolynomial (t : Fin D.count)
    (A : CoordRep ℂ p.quiver.Vertex (D.dimension t)) :
    eval₂Hom (RingHom.id _) (fun a ↦ C (arrowCoords _ _ ℂ A a))
      (D.fullTestSourcePolynomial t) = targetDeterminant (D.test t).indexing A := by
  let ev := eval₂Hom (RingHom.id (MvPolynomial (RepVar p.target) ℂ))
    (fun a ↦ C (arrowCoords (D.dimension t) (D.dimension t) ℂ A a))
  have he : ev.comp ((sumAlgEquiv ℂ (RepVar (D.dimension t)) (RepVar
    p.target)).toRingEquiv.toRingHom.comp (map (Int.castRingHom ℂ))) =
      eval₂Hom (Int.castRingHom _) (Sum.elim
        (fun a ↦ C (arrowCoords (D.dimension t) (D.dimension t) ℂ A a)) X) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [ev]
    · intro a; cases a <;> simp [ev]
  exact RingHom.congr_fun he (schofieldDetPoly _ _ (D.test t).indexing)

private theorem fullTestSourcePolynomial_ne_zero (t : Fin D.count) :
    D.fullTestSourcePolynomial t ≠ 0 := by
  obtain ⟨x, hx⟩ := (D.target_integral t).exists_point
  exact fun h ↦ hx.ne_zero ((D.eval_fullTestSourcePolynomial t
    ((arrowCoords _ _ ℂ).symm x)).symm.trans (by rw [h, map_zero]))

private theorem fullTestSourcePolynomial_primitive (hp : p.IsReduced) (t : Fin D.count)
    (c : MvPolynomial (RepVar p.target) ℂ) (hc : C c ∣ D.fullTestSourcePolynomial t) :
    IsUnit c := by
  classical
  by_contra hn
  have hc0 : c ≠ 0 := by
    intro hz
    simp only [hz, map_zero, zero_dvd_iff] at hc
    exact D.fullTestSourcePolynomial_ne_zero t hc
  obtain ⟨q, hq, hqc⟩ := WfDvdMonoid.exists_irreducible_factor hn hc0
  obtain ⟨A, hA⟩ := D.exists_test_not_dvd hp t hq
  apply hA
  have hd := map_dvd (eval₂Hom (RingHom.id (MvPolynomial (RepVar p.target) ℂ))
    (fun a ↦ C (arrowCoords (D.dimension t) (D.dimension t) ℂ A a))) hc
  rw [eval₂Hom_C, RingHom.id_apply, D.eval_fullTestSourcePolynomial] at hd
  exact hqc.trans hd

private theorem genericOuter_fullTestSourcePolynomial {υ : Type} (t : Fin D.count)
    (d : RepVar (D.dimension t) → υ) :
    let F := FractionRing (MvPolynomial υ ℂ)
    let u : RepVar (D.dimension t) → F := fun a ↦ algebraMap (MvPolynomial υ ℂ) F (X (d a))
    genericOuter (rename d (D.fullTestSourcePolynomial t)) =
      schofieldPolyRight (D.test t).indexing ((arrowCoords _ _ F).symm u) := by
  dsimp only
  let S := RepVar (D.dimension t)
  let T := RepVar p.target
  let F := FractionRing (MvPolynomial υ ℂ)
  let u : S → F := fun a ↦ algebraMap (MvPolynomial υ ℂ) F (X (d a))
  let E : MvPolynomial (S ⊕ T) ℂ →+* MvPolynomial T F :=
    genericOuter.comp ((rename d).toRingHom.comp (sumAlgEquiv ℂ S T).toRingHom)
  have he : E.comp (map (Int.castRingHom ℂ)) =
      eval₂Hom (Int.castRingHom _) (Sum.elim (fun a ↦ C (u a)) X) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [E]
    · intro a
      cases a <;> simp [E, u, F, genericOuter, genericRight]
  have he' := RingHom.congr_fun he (schofieldDetPoly _ _ (D.test t).indexing)
  change genericOuter (rename d (D.fullTestSourcePolynomial t)) = _ at he'
  simpa only [schofieldPolyRight, LinearEquiv.apply_symm_apply] using he'

/-- The two Schofield polynomials over the generic source field are nonzero and
relatively prime. -/
public theorem genericSourcePair_coprime (hp : p.IsReduced) (i j : Fin D.count) :
    let f := schofieldPolyRight (D.test i).indexing (D.genericSourceLeft i j)
    let g := schofieldPolyRight (D.test j).indexing (D.genericSourceRight i j)
    f ≠ 0 ∧ g ≠ 0 ∧ IsRelPrime f g := by
  dsimp only
  let σ := RepVar (D.dimension i) ⊕ RepVar (D.dimension j)
  have hleft : genericOuter (rename (Sum.inl : _ → σ) (D.fullTestSourcePolynomial i)) =
      schofieldPolyRight (D.test i).indexing (D.genericSourceLeft i j) := by
    simpa only [genericSourceLeft] using
      D.genericOuter_fullTestSourcePolynomial (υ := σ) i Sum.inl
  have hright : genericOuter (rename (Sum.inr : _ → σ) (D.fullTestSourcePolynomial j)) =
      schofieldPolyRight (D.test j).indexing (D.genericSourceRight i j) := by
    simpa only [genericSourceRight] using
      D.genericOuter_fullTestSourcePolynomial (υ := σ) j Sum.inr
  rw [← hleft, ← hright]
  have hi := D.fullTestSourcePolynomial_ne_zero i
  have hj := D.fullTestSourcePolynomial_ne_zero j
  refine ⟨?_, ?_, isRelPrime_genericOuter
    (isRelPrime_independent_of_primitive _ _ hi hj (D.fullTestSourcePolynomial_primitive hp i))⟩
  · exact (map_ne_zero_iff _ genericOuter_injective).mpr
      ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr hi)
  · exact (map_ne_zero_iff _ genericOuter_injective).mpr
      ((map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).mpr hj)

/-- The two source tuples together are algebraically independent and generate
their coefficient field. -/
public theorem genericSourcePair_independent (i j : Fin D.count) :
    let u := D.sourcePairCoords (D.genericSourceLeft i j) (D.genericSourceRight i j)
    AlgebraicIndependent ℂ u ∧ IntermediateField.adjoin ℂ (Set.range u) = ⊤ := by
  dsimp only
  let σ := RepVar (D.dimension i) ⊕ RepVar (D.dimension j)
  let R := MvPolynomial σ ℂ
  let F := D.genericSourceField i j
  let u := algebraMap R F ∘ (X : σ → R)
  have he : D.sourcePairCoords (D.genericSourceLeft i j) (D.genericSourceRight i j) = u := by
    funext a
    cases a <;> simp only [sourcePairCoords, genericSourceLeft, genericSourceRight,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearEquiv.apply_symm_apply, u, R, σ, F]
  rw [he]
  refine ⟨?_, ?_⟩
  · exact (algebraicIndependent_X σ ℂ).map' (f := IsScalarTower.toAlgHom ℂ R F)
      (IsFractionRing.injective R F)
  · let T := IntermediateField.adjoin ℂ (Set.range u)
    change T = ⊤
    have hmem (q : R) : algebraMap R F q ∈ T := by
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ R F]
        exact T.algebraMap_mem a
      | add q r hq hr =>
        rw [map_add]
        exact T.add_mem hq hr
      | mul_X q a hq =>
        rw [map_mul]
        exact T.mul_mem hq (IntermediateField.subset_adjoin ℂ _ ⟨a, rfl⟩)
    apply top_unique
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
    exact T.div_mem (hmem a) (hmem b)

end StretchedLRFiniteness.Skeleton.TestDecomposition
