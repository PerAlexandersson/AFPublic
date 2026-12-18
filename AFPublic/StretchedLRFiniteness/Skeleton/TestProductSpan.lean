/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
import Mathlib.Algebra.CharZero.Infinite
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FieldDescent
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition

/-!
# Scalar extension of the test-product span

The target determinant at a source over an extension field is spanned by scalar extensions
of products of the complex test determinants. Interpolation reduces the assertion to the
span identity in `TestDecomposition`.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

/-- The products of complex tests span every right determinant over an extension of `ℂ`. -/
theorem TestDecomposition.right_mem_product_span {p : Pair} (D : TestDecomposition p)
    {k : Type} [Field k] [Algebra ℂ k] (A : CoordRep k p.quiver.Vertex p.source) :
    Reduction.schofieldPolyRight D.indexing A ∈ Submodule.span k (Set.range
      fun T : ∀ i, CoordRep ℂ p.quiver.Vertex (D.dimension i) =>
        ∏ i, map (algebraMap ℂ k) (targetDeterminant (D.test i).indexing (T i))) := by
  let φ := algebraMap ℂ k
  let P := rename Sum.swap (determinantPolynomial D.indexing)
  have he : specializeRight (arrowCoords p.source p.source k A) (map φ P) =
      Reduction.schofieldPolyRight D.indexing A := by
    change specializeRight _ (map φ (rename Sum.swap (determinantPolynomial _))) = _
    rw [map_rename]
    unfold determinantPolynomial
    rw [map_map, show φ.comp (Int.castRingHom ℂ) = Int.castRingHom k from RingHom.ext_int _ _]
    unfold specializeRight Reduction.schofieldPolyRight
    rw [eval₂Hom_rename, eval₂Hom_map_hom]
    rw [show C.comp (Int.castRingHom k) = Int.castRingHom (MvPolynomial (RepVar p.target) k)
      from RingHom.ext_int _ _]
    congr 2
    funext i
    cases i <;> rfl
  have hmem : Reduction.schofieldPolyRight D.indexing A ∈ sourceEvaluationSpan (map φ P) :=
    Submodule.subset_span ⟨_, he⟩
  let : Infinite k := Infinite.of_injective φ φ.injective
  rw [Spanning.sourceEvaluationSpan_eq_coefficientSpan, Spanning.sourceCoefficientSpan_map] at hmem
  refine (Submodule.span_le.mpr ?_) hmem
  rintro _ ⟨q, hq, rfl⟩
  have hq' : q ∈ targetEvaluationSpan (determinantPolynomial D.indexing) := by
    change q ∈ sourceEvaluationSpan P
    rw [Spanning.sourceEvaluationSpan_eq_coefficientSpan]
    exact Submodule.subset_span hq
  rw [targetEvaluationSpan_determinantPolynomial, ← D.spans] at hq'
  have hmap := (Spanning.map_mem_span_image_iff (K := k) _ q).mpr hq'
  simpa only [← Set.range_comp', map_prod, SetLike.mem_coe] using hmap

end StretchedLRFiniteness.Skeleton
