/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.BasedExtension
public import AFPublic.Shared.RingTheory.MvPolynomial.SeparatedIndependence
import AFPublic.Shared.RingTheory.MvPolynomial.LocalPair
import AFPublic.Shared.RingTheory.MvPolynomial.SourceDirections
import Mathlib.Tactic

/-!
# The local two-test ideal at a common base

In `local-extension-blocks-and-residues`, pass from the pair of special
sources witnessing independence of first variations to independently
general test sources. Their determinants generate the evaluation prime
after localization.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)
  {k : Type} [Field k] [Algebra ℂ k] [IsAlgClosed k]
variable {i j : Fin D.count} {B : CoordRep k p.quiver.Vertex p.target}
  (hij : i ≠ j)
  (hi : ∀ f ∈ D.testSections k i, eval (arrowCoords p.target p.target k B) f = 0)
  (hj : ∀ g ∈ D.testSections k j, eval (arrowCoords p.target p.target k B) g = 0)

include hij hi hj

variable {L : Type} [Field L] [CharZero L] [Algebra ℂ L] [Algebra L k]
  [IsScalarTower ℂ L k] {A : CoordRep k p.quiver.Vertex p.source}
  {ι : Type} [Fintype ι] {d : ι → RepVar p.target}
  (ha : AlgebraicIndependent L (arrowCoords p.source p.source k A))
  (hb : Set.range (arrowCoords p.target p.target k B) ⊆ Set.range (algebraMap L k))
  (hd : AlgebraicIndependent ℂ (arrowCoords p.target p.target k B ∘ d))
  (hc : Fintype.card (RepVar p.target) ≤ Fintype.card ι + 2)
  (h : SubquotientNonneg A B)

include ha hb hd hc h

variable {F : Type} [Field F] [Algebra ℂ F] [Algebra F k] [IsScalarTower ℂ F k]
  (U : CoordRep F p.quiver.Vertex (D.dimension i))
  (V : CoordRep F p.quiver.Vertex (D.dimension j))

/-- The coordinates of the two sources, before extending scalars. -/
@[expose] noncomputable def sourcePairCoords :
    RepVar (D.dimension i) ⊕ RepVar (D.dimension j) → F :=
  Sum.elim (arrowCoords _ _ F U) (arrowCoords _ _ F V)

omit [Algebra ℂ F] [IsScalarTower ℂ F k] in
/-- The nonzero minor persists at any pair of jointly independent sources. -/
theorem minor_of_common_base
    (huv : AlgebraicIndependent L (algebraMap F k ∘ D.sourcePairCoords U V)) :
    let x := arrowCoords p.target p.target k B
    let f := map (algebraMap F k) (schofieldPolyRight (D.test i).indexing U)
    let g := map (algebraMap F k) (schofieldPolyRight (D.test j).indexing V)
    ∃ s t : RepVar p.target → k,
      (lineAt x s f).coeff 1 * (lineAt x t g).coeff 1 ≠
        (lineAt x t f).coeff 1 * (lineAt x s g).coeff 1 := by
  let x := arrowCoords p.target p.target k B
  obtain ⟨y, z, _, ⟨U₀, rfl⟩, _, ⟨V₀, rfl⟩, hm⟩ :=
    D.independent_tests_of_common_base hij hi hj ha hb hd hc h
  let u := algebraMap F k ∘ arrowCoords _ _ F U
  let v := algebraMap F k ∘ arrowCoords _ _ F V
  have hs : AlgebraicIndependent L (Sum.elim u v) := by
    convert huv using 1
    funext l
    cases l <;> rfl
  change (lineAt x y (map _ (schofieldPolyRight (D.test i).indexing U₀))).coeff 1 *
        (lineAt x z (map _ (schofieldPolyRight (D.test j).indexing V₀))).coeff 1 ≠
      (lineAt x z (map _ (schofieldPolyRight (D.test i).indexing U₀))).coeff 1 *
        (lineAt x y (map _ (schofieldPolyRight (D.test j).indexing V₀))).coeff 1 at hm
  simp only [map_schofieldPolyRight] at hm
  let u₀ := algebraMap ℂ k ∘ arrowCoords _ _ ℂ U₀
  let v₀ := algebraMap ℂ k ∘ arrowCoords _ _ ℂ V₀
  let P := schofieldDetPoly _ _ (D.test i).indexing
  let Q := schofieldDetPoly _ _ (D.test j).indexing
  have he (l : Fin D.count) (w : RepVar (D.dimension l) → k) :
      schofieldPolyRight (D.test l).indexing ((arrowCoords _ _ k).symm w) =
        sourceSection (schofieldDetPoly _ _ (D.test l).indexing) w := by
    simp only [schofieldPolyRight, sourceSection, LinearEquiv.apply_symm_apply]
  simp only [he] at hm
  obtain ⟨s, t, ht⟩ :=
    exists_minor_at_independent_sources P Q x y z hb (u₀ := u₀) (v₀ := v₀) hs hm
  refine ⟨s, t, ?_⟩
  simp only [map_schofieldPolyRight, he]
  exact ht

/-- The two full determinants generate the maximal ideal at the
common base. Equivalently, vanishing is membership after multiplying
by a polynomial nonzero there. -/
theorem local_pair_of_common_base
    (huv : AlgebraicIndependent L (algebraMap F k ∘ D.sourcePairCoords U V))
    (hF : IntermediateField.adjoin ℂ (Set.range (D.sourcePairCoords U V)) = ⊤)
    (q : MvPolynomial (RepVar p.target) F) :
    let x := arrowCoords p.target p.target k B
    aeval x q = 0 ↔ ∃ r : MvPolynomial (RepVar p.target) F, aeval x r ≠ 0 ∧
      r * q ∈ Ideal.span {schofieldPolyRight (D.test i).indexing U,
        schofieldPolyRight (D.test j).indexing V} := by
  let x := arrowCoords p.target p.target k B
  have hd' := hd.over_sourceField ((Set.range_comp_subset_range _ _).trans hb) huv hF
  obtain ⟨s, t, ht⟩ := D.minor_of_common_base hij hi hj ha hb hd hc h U V huv
  exact local_pair_iff x s t hd' hc (D.aeval_eq_zero_of_based hi U)
    (D.aeval_eq_zero_of_based hj V) ht q

end StretchedLRFiniteness.Skeleton.TestDecomposition
