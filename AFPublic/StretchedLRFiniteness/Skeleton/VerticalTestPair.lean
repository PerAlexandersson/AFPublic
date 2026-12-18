/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import AFPublic.StretchedLRFiniteness.Skeleton.SemistableBase
import AFPublic.StretchedLRFiniteness.Skeleton.TestFixedDivisor
import AFPublic.Shared.RingTheory.MvPolynomial.VerticalPair
import AFPublic.Shared.RingTheory.MvPolynomial.HeightIndependent
import Mathlib.Tactic

/-!
# Vertical prime exclusion for two Schofield matrices

We apply the vertical component calculation in
`local-extension-blocks-and-residues` to the actual test determinants.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)
  {k F : Type} [Field k] [Algebra ℂ k] [Field F] [Algebra ℂ F] [Algebra F k]
  [IsScalarTower ℂ F k]
  {i j : Fin D.count} {B : CoordRep k p.quiver.Vertex p.target}
  (U : CoordRep F p.quiver.Vertex (D.dimension i))
  (V : CoordRep F p.quiver.Vertex (D.dimension j))

omit [Algebra ℂ F] [IsScalarTower ℂ F k] in
private theorem specialize {a : p.quiver.Vertex → ℕ} (τ : AIdx a p.target ≃ VIdx a p.target)
    (A : CoordRep F p.quiver.Vertex a) (x : RepVar p.target → k) :
    aeval (Sum.elim (algebraMap F k ∘ arrowCoords a a F A) x) (determinantPolynomial τ) =
      aeval x (schofieldPolyRight τ A) := by
  rw [determinantPolynomial, aeval_eq_eval₂Hom, eval₂Hom_map_hom, schofieldPolyRight,
    ← AlgHom.coe_toRingHom, map_eval₂Hom]
  apply eval₂Hom_congr
  · ext t
    simp
  · funext i
    cases i <;> simp
  · rfl

/-- At a vertical prime of height at most two, both systems are based
and the two source tuples are jointly independent over the target. -/
theorem based_of_vertical (hp : p.IsReduced)
    (huv : AlgebraicIndependent ℂ (algebraMap F k ∘ D.sourcePairCoords U V))
    (hh : (RingHom.ker
      (aeval (R := F) (arrowCoords p.target p.target k B)).toRingHom).height ≤ 2)
    (hx : ¬ AlgebraicIndependent ℂ (arrowCoords p.target p.target k B))
    (hi : aeval (arrowCoords p.target p.target k B)
      (schofieldPolyRight (D.test i).indexing U) = 0)
    (hj : aeval (arrowCoords p.target p.target k B)
      (schofieldPolyRight (D.test j).indexing V) = 0) :
    let x := arrowCoords p.target p.target k B
    AlgebraicIndependent (IntermediateField.adjoin ℂ (Set.range x))
      (algebraMap F k ∘ D.sourcePairCoords U V) ∧
      (∀ f ∈ D.testSections k i, eval x f = 0) ∧
      (∀ g ∈ D.testSections k j, eval x g = 0) := by
  let x := arrowCoords p.target p.target k B
  let : Infinite k := Infinite.of_injective _ (algebraMap ℂ k).injective
  let u := algebraMap F k ∘ arrowCoords (D.dimension i) (D.dimension i) F U
  let v := algebraMap F k ∘ arrowCoords (D.dimension j) (D.dimension j) F V
  have he : algebraMap F k ∘ D.sourcePairCoords U V = Sum.elim u v := by
    funext l
    cases l <;> rfl
  have hsub : Set.range (algebraMap F k ∘ D.sourcePairCoords U V) ⊆
      Set.range (algebraMap F k) := Set.range_comp_subset_range _ _
  have hh' := height_le_of_independent_parameters (n := 2) huv hsub (by simpa using! hh :
    (RingHom.ker (aeval (R := F) x).toRingHom).height ≤ ↑(2 : ℕ))
  rw [he] at hh'
  have test (l : Fin D.count) (f : MvPolynomial (RepVar p.target) ℂ)
      (hf : Irreducible f) (hd : ∀ a : MvPolynomial (RepVar p.target) ℂ, aeval x a = 0 → f ∣ a) :
      ∃ w : RepVar (D.dimension l) → k,
        aeval (Sum.elim w x) (determinantPolynomial (D.test l).indexing) ≠ 0 := by
    obtain ⟨A, hA⟩ := D.exists_test_not_dvd hp l hf
    refine ⟨algebraMap ℂ k ∘ arrowCoords _ _ ℂ A, ?_⟩
    rw [specialize]
    exact fun h ↦ hA (hd _ h)
  obtain ⟨h, h₁, h₂⟩ := independent_of_vertical_pair x u v hx (by simpa using hh')
    (determinantPolynomial (D.test i).indexing) (determinantPolynomial (D.test j).indexing)
    ((specialize _ U x).trans hi) ((specialize _ V x).trans hj)
    (fun f hf hd ↦ ⟨test i f hf hd, test j f hf hd⟩)
  dsimp only
  rw [he]
  refine ⟨h, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    rw [eval_map]
    exact (specialize _ A x).symm.trans (h₁ _)
  · rintro _ ⟨A, rfl⟩
    rw [eval_map]
    exact (specialize _ A x).symm.trans (h₂ _)

variable [IsAlgClosed k]
  (hp : p.IsReduced) (hij : i ≠ j)
  (huv : AlgebraicIndependent ℂ (algebraMap F k ∘ D.sourcePairCoords U V))
  (hF : IntermediateField.adjoin ℂ (Set.range (D.sourcePairCoords U V)) = ⊤)
  (hh : (RingHom.ker
    (aeval (R := F) (arrowCoords p.target p.target k B)).toRingHom).height ≤ 2)
  (hs : IsSemistable (leftEulerWeight p.source) B)
  {z : RepVar p.source → k}
  (hz : AlgebraicIndependent
    (IntermediateField.adjoin ℂ (Set.range (arrowCoords p.target p.target k B))) z)

include hp hij huv hF hh hs hz

/-- All arrow cochains split locally at semistable vertical points of
codimension at most two in the generic two-source fiber. -/
theorem cochain_boundary_of_vertical
    (hx : ¬ AlgebraicIndependent ℂ (arrowCoords p.target p.target k B))
    (hi : aeval (arrowCoords p.target p.target k B)
      (schofieldPolyRight (D.test i).indexing U) = 0)
    (hj : aeval (arrowCoords p.target p.target k B)
      (schofieldPolyRight (D.test j).indexing V) = 0)
    (η : ArrowMaps F p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → F)
      (fun v ↦ Fin (D.dimension j v) → F)) :
    ∃ r : MvPolynomial (RepVar p.target) F, aeval (arrowCoords p.target p.target k B) r ≠ 0 ∧
      ∃ S T : Matrix (AIdx (D.dimension i) p.target) (AIdx (D.dimension j) p.target)
        (MvPolynomial (RepVar p.target) F),
        r • ((extensionMatrix η).submatrix id (D.test j).indexing).map C =
          rightSchofieldMatrix (D.test i).indexing U * S +
          T * rightSchofieldMatrix (D.test j).indexing V := by
  let x := arrowCoords p.target p.target k B
  let L := IntermediateField.adjoin ℂ (Set.range x)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let : Infinite L := Infinite.of_injective _ (algebraMap ℂ L).injective
  have hb : Set.range x ⊆ Set.range (algebraMap L k) := by
    intro a ha
    exact ⟨⟨a, IntermediateField.subset_adjoin ℂ _ ha⟩, rfl⟩
  obtain ⟨hu, h₁, h₂⟩ := D.based_of_vertical U V hp huv hh hx hi hj
  obtain ⟨A, ha, he⟩ := D.exists_independent_source_of_semistable hz hs
  obtain ⟨ι, _, d, hd, hc⟩ := exists_independent_of_height_le (n := 2)
    (x := x) (K := F) (by simpa using! hh)
  have hd' := hd.restrictScalars (algebraMap ℂ F).injective
  exact D.cochain_boundary_of_common_base hij h₁ h₂ ha hb hd' hc he U V hu hF η

end StretchedLRFiniteness.Skeleton.TestDecomposition
