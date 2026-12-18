/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CommonBaseIdeal
public import AFPublic.StretchedLRFiniteness.Skeleton.CommonBaseBlocks
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
import AFPublic.Shared.LinearAlgebra.Matrix.LocalDoubleAdjugate
import AFPublic.Shared.RingTheory.MvPolynomial.LocalVariation
import AFPublic.Shared.RingTheory.PairDivisor
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic

/-!
# The local boundary at a common base

In `local-extension-blocks-and-residues`, clear denominators in the
local ring of the common base of two tests. The polynomial extension
matrix is a raw boundary there. A common factor of the determinants
is a unit there by independence of the first variations.
-/

public section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

open scoped Classical in
private theorem map_right_matrix {Q k F : Type} [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] [Field k] [Field F] [Algebra F k] {a b : Q → ℕ}
    (τ : AIdx a b ≃ VIdx a b) (U : CoordRep F Q a) (B : CoordRep k Q b) :
    (aeval (R := F) (arrowCoords b b k B)).toRingHom.mapMatrix (rightSchofieldMatrix τ U) =
      (diffMatrix ((arrowCoords a a k).symm (algebraMap F k ∘ arrowCoords a a F U)) B).submatrix
        id τ := by
  let V := (arrowCoords a a k).symm (algebraMap F k ∘ arrowCoords a a F U)
  have he (r : MvPolynomial (RepVar a ⊕ RepVar b) ℤ) :
      aeval (arrowCoords b b k B) (rightSpecialization U r) = aeval (coords V B) r := by
    change (aeval (arrowCoords b b k B)).toRingHom _ = _
    rw [rightSpecialization, map_eval₂Hom]
    congr 1
    ext i
    · simp
    · cases i <;> simp [coords, V]
  erw [diffMatrix_eq_aeval V B]
  ext i j
  exact he _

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
  (huv : AlgebraicIndependent L (algebraMap F k ∘ D.sourcePairCoords U V))
  (hF : IntermediateField.adjoin ℂ (Set.range (D.sourcePairCoords U V)) = ⊤)

include huv hF

/-- For a polynomial block specializing to an actual source extension,
a single denominator away from the base makes the block a raw boundary. -/
theorem local_boundary_of_common_base
    (H : Matrix (AIdx (D.dimension i) p.target) (AIdx (D.dimension j) p.target)
      (MvPolynomial (RepVar p.target) F))
    (ξ : ArrowMaps k p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → k)
      (fun v ↦ Fin (D.dimension j v) → k))
    (he : H.map (aeval (R := F) (arrowCoords p.target p.target k B)) =
      (extensionMatrix ξ).submatrix id (D.test j).indexing) :
    ∃ r : MvPolynomial (RepVar p.target) F, aeval (arrowCoords p.target p.target k B) r ≠ 0 ∧
      ∃ S T : Matrix (AIdx (D.dimension i) p.target) (AIdx (D.dimension j) p.target)
        (MvPolynomial (RepVar p.target) F),
        r • H = rightSchofieldMatrix (D.test i).indexing U * S +
          T * rightSchofieldMatrix (D.test j).indexing V := by
  classical
  let : NormalizedGCDMonoid (MvPolynomial (RepVar p.target) F) := Classical.choice inferInstance
  let x := arrowCoords p.target p.target k B
  let φ := (aeval (R := F) x).toRingHom
  obtain ⟨s, t, ht⟩ := D.minor_of_common_base hij hi hj ha hb hd hc h U V huv
  have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨h₁, h₂, h₃⟩ := Ideal.no_common_divisor_of_independent (RingHom.ker φ)
    (pair_independent_of_lineAt x s t (D.aeval_eq_zero_of_based hi U)
      (D.aeval_eq_zero_of_based hj V) ht)
  refine Matrix.exists_smul_boundary_of_local_pair φ (rightSchofieldMatrix (D.test i).indexing U)
    (rightSchofieldMatrix (D.test j).indexing V) H ?_ ?_ ?_ ?_ ?_
  · rwa [rightSchofieldMatrix_det]
  · rwa [rightSchofieldMatrix_det]
  · rw [rightSchofieldMatrix_det, rightSchofieldMatrix_det]
    exact h₃
  · rw [rightSchofieldMatrix_det, rightSchofieldMatrix_det]
    exact D.local_pair_of_common_base hij hi hj ha hb hd hc h U V huv hF
  · have hh : H.map φ = (extensionMatrix ξ).submatrix id (D.test j).indexing := he
    rw [hh]
    unfold φ x
    rw [map_right_matrix, map_right_matrix]
    exact D.numerator_zero_of_common_base hij hi hj ha hb hd hc h _ _ ξ

/-- Every arrow cochain over the two-source field is a raw boundary
locally at the common base of its two tests. -/
theorem cochain_boundary_of_common_base
    (η : ArrowMaps F p.quiver.Vertex (fun v ↦ Fin (D.dimension i v) → F)
      (fun v ↦ Fin (D.dimension j v) → F)) :
    ∃ r : MvPolynomial (RepVar p.target) F, aeval (arrowCoords p.target p.target k B) r ≠ 0 ∧
      ∃ S T : Matrix (AIdx (D.dimension i) p.target) (AIdx (D.dimension j) p.target)
        (MvPolynomial (RepVar p.target) F),
        r • ((extensionMatrix η).submatrix id (D.test j).indexing).map C =
          rightSchofieldMatrix (D.test i).indexing U * S +
          T * rightSchofieldMatrix (D.test j).indexing V := by
  classical
  let ξ := (arrowCoords (D.dimension i) (D.dimension j) k).symm
    (algebraMap F k ∘ arrowCoords (D.dimension i) (D.dimension j) F η)
  refine D.local_boundary_of_common_base hij hi hj ha hb hd hc h U V huv hF _ ξ ?_
  ext a c
  simp only [Matrix.map_apply, Matrix.submatrix_apply, aeval_C, extensionMatrix_apply,
    map_neg, map_sum, map_mul, ξ, LinearEquiv.apply_symm_apply, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp [Pi.single_apply]

end StretchedLRFiniteness.Skeleton.TestDecomposition
