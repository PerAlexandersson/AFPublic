/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.VerticalTestPair
import AFPublic.Shared.RingTheory.MvPolynomial.PolynomialDepth
import AFPublic.Shared.RingTheory.MvPolynomial.LargeGenericPoint
import AFPublic.Shared.LinearAlgebra.Matrix.NonboundarySupport
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.King
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RayStabilityDescent
import Mathlib.Tactic

/-!
# Moving support of a class on a semistable chart

In `local-extension-blocks-and-residues`, a class surviving on a chart
has a supporting prime of height at most two there. The common-base
calculation forces that prime to dominate the target space.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {p : Pair} (D : TestDecomposition p)
  {F : Type} [Field F] [Algebra ℂ F]
  {i j : Fin D.count}
  (U : CoordRep F p.quiver.Vertex (D.dimension i))
  (V : CoordRep F p.quiver.Vertex (D.dimension j))
  (η : ArrowMaps F p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → F)
    (fun v ↦ Fin (D.dimension j v) → F))

open scoped Classical in
/-- For two independently general tests, a source cochain which is not
a boundary on a semistable chart survives at a target-dominating prime. -/
theorem exists_moving_support_of_nonboundary
    (hp : p.IsReduced) (hij : i ≠ j)
    (huv : AlgebraicIndependent ℂ (D.sourcePairCoords U V))
    (hF : IntermediateField.adjoin ℂ (Set.range (D.sourcePairCoords U V)) = ⊤)
    (hf : schofieldPolyRight (D.test i).indexing U ≠ 0)
    (hg : schofieldPolyRight (D.test j).indexing V ≠ 0)
    (hc : IsRelPrime (schofieldPolyRight (D.test i).indexing U)
      (schofieldPolyRight (D.test j).indexing V))
    {m : ℕ} (hm : 0 < m) {s : MvPolynomial (RepVar p.target) F}
    (hs : s ∈ semiInvariants F p.target (m • leftEulerWeight p.source))
    (hn : ¬ ∃ (n : ℕ) (S T : Matrix (AIdx (D.dimension i) p.target)
      (AIdx (D.dimension j) p.target) (MvPolynomial (RepVar p.target) F)),
        s ^ n • ((extensionMatrix η).submatrix id (D.test j).indexing).map C =
          rightSchofieldMatrix (D.test i).indexing U * S +
          T * rightSchofieldMatrix (D.test j).indexing V) :
    ∃ P : Ideal (MvPolynomial (RepVar p.target) F),
      P.IsPrime ∧ P.height ≤ 2 ∧ s ∉ P ∧
      schofieldPolyRight (D.test i).indexing U ∈ P ∧
      schofieldPolyRight (D.test j).indexing V ∈ P ∧
      (∀ a : MvPolynomial (RepVar p.target) ℂ, map (algebraMap ℂ F) a ∈ P → a = 0) ∧
      ∃ a b, ∀ r : MvPolynomial (RepVar p.target) F,
        r * ((rightSchofieldMatrix (D.test i).indexing U).adjugate *
        ((extensionMatrix (b := p.target) η).submatrix id (D.test j).indexing).map
          (C (σ := RepVar p.target)) *
        (rightSchofieldMatrix (D.test j).indexing V).adjugate :
          Matrix (AIdx (D.dimension i) p.target) (AIdx (D.dimension j) p.target)
            (MvPolynomial (RepVar p.target) F)) a b ∈
          Ideal.span {schofieldPolyRight (D.test i).indexing U,
            schofieldPolyRight (D.test j).indexing V} → r ∈ P := by
  classical
  let : Infinite F := Infinite.of_injective _ (algebraMap ℂ F).injective
  let M := rightSchofieldMatrix (D.test i).indexing U
  let N := rightSchofieldMatrix (D.test j).indexing V
  have hf' : M.det ≠ 0 := by rwa [rightSchofieldMatrix_det]
  have hg' : N.det ≠ 0 := by rwa [rightSchofieldMatrix_det]
  have hc' : IsRelPrime M.det N.det := by
    rwa [rightSchofieldMatrix_det, rightSchofieldMatrix_det]
  obtain ⟨a, b, P, hP, hsp, hi, hj, hbound⟩ :=
    Matrix.exists_support_of_nonboundary M N _ hf' hg' hc' s hn
  have hp' : P.IsPrime := hP.1.1
  have hh := height_le_two_of_pair_colon hP hf' hc'
  rw [rightSchofieldMatrix_det] at hi hj
  refine ⟨P, hp', hh, hsp, hi, hj, ?_, a, b, fun r hr ↦ ?_⟩
  case refine_2 =>
    apply hP.1.2
    rw [Submodule.mem_colon_singleton, rightSchofieldMatrix_det, rightSchofieldMatrix_det]
    exact hr
  obtain ⟨k, _, _, _, _, _, x, z, he, hz⟩ :=
    exists_large_generic_point (K := ℂ) P (RepVar p.source)
  let : Infinite k := Infinite.of_injective _ (algebraMap ℂ k).injective
  let B : CoordRep k p.quiver.Vertex p.target := (arrowCoords _ _ k).symm x
  have hB : arrowCoords p.target p.target k B = x := LinearEquiv.apply_symm_apply _ _
  rw [← hB] at he hz
  have hmem (f : MvPolynomial (RepVar p.target) F) :
      aeval (arrowCoords p.target p.target k B) f = 0 ↔ f ∈ P := by
    rw [← he]
    rfl
  have hss : IsSemistable (leftEulerWeight p.source) B := by
    have hv : eval (arrowCoords p.target p.target k B) (map (algebraMap F k) s) ≠ 0 := by
      rw [eval_map]
      exact mt (hmem s).mp hsp
    intro W
    have hw := isSemistable_of_eval_ne_zero (Spanning.map_mem_semiInvariants hs) B hv W
    rw [weight_nsmul_character] at hw
    exact nonpos_of_mul_nonpos_right hw (by exact_mod_cast hm)
  have hu : AlgebraicIndependent ℂ (algebraMap F k ∘ D.sourcePairCoords U V) :=
    huv.map' (f := IsScalarTower.toAlgHom ℂ F k) (algebraMap F k).injective
  have hdom : AlgebraicIndependent ℂ (arrowCoords p.target p.target k B) := by
    by_contra hx
    obtain ⟨r, hr, ht⟩ := D.cochain_boundary_of_vertical U V hp hij hu hF (by rwa [he])
      hss hz hx ((hmem _).mpr hi) ((hmem _).mpr hj) η
    exact hr ((hmem r).mpr (hbound r ht))
  intro q hq
  apply hdom.eq_zero_of_aeval_eq_zero q
  have hq' := (hmem _).mpr hq
  rwa [aeval_eq_eval₂Hom, eval₂Hom_map_hom, ← IsScalarTower.algebraMap_eq ℂ F k] at hq'

end StretchedLRFiniteness.Skeleton.TestDecomposition
