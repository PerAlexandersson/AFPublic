/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGenericMatrices
import Mathlib.Tactic
import AFPublic.Shared.FieldTheory.Galois.SquarefreePolynomial
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLabelIndependence
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleConnectingMap
public import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleModelAssembly
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import AFPublic.StretchedLRFiniteness.Skeleton.TerminalTestRefinementProof
import Mathlib.Algebra.CharZero.Infinite

/-!
# Reduce geometric residue detection to the actual moving connecting map

## Main declarations

* `TestDecomposition.geometricLabels`: complete geometric labels constructed algebraically.
* `TestDecomposition.relation_iff_nonzero_connecting`: the actual unbased connecting map
  at the generic pair component is equivalent to the frozen raw residue relation.
* `MovingConnectingDetectionWithModel`: the remaining local geometric assertion, with
  canonical labels and all corank, source-genericity and standard-cochain data removed.
* `geometricResidueDetection_iff_moving_connecting`: equivalence with the frozen premise.

Source: companion `local-extension-blocks-and-residues`, nonzero first Ext localized on
moving codimension-two support; `local-lemma-4` excludes common-base support. The remaining
implication from positive quiver Ext to a nonzero moving connecting map is not assumed to
follow from field algebra or from the closed-point orbit data of `FinalModel`.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace MvPolynomial Matrix

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p)

/-- Rational irreducibility over the characteristic-zero target field supplies complete
geometric labels without any geometric model hypothesis. -/
theorem exists_geometric_labels (t : Fin D.count) :
    Nonempty (GeometricFactorLabels (D.test t).polynomial) := by
  have hn : atGeometricGenericTarget (D.test t).polynomial ≠ 0 := by
    intro hz
    exact (D.generic_irreducible t).ne_zero
      (map_injective _ (algebraMap (TargetFunctionField p.target)
        (TargetAlgebraicClosure p.target)).injective (hz.trans (map_zero _).symm))
  apply exists_geometricFactorLabels _ hn
  exact squarefree_map_of_irreducible_of_isGalois (D.generic_irreducible t)

/-- Fix labels algebraically, before asking for any model-scoped detection theorem. -/
def geometricLabels (t : Fin D.count) : GeometricFactorLabels (D.test t).polynomial :=
  Classical.choice (D.exists_geometric_labels t)

open scoped Classical in
/-- The basis-free local connecting map is nonzero for at least one actual arrow cochain.
The matrices and their field are canonical restrictions to this moving pair component. -/
def NonzeroMovingConnectingMap
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t u : Fin D.count) (i : Fin (labels t).count) (j : Fin (labels u).count) : Prop :=
  ∃ ξ : ArrowMaps (D.PairComponentField labels t u i j) p.quiver.Vertex
      (fun v ↦ Fin (D.dimension t v) → D.PairComponentField labels t u i j)
      (fun v ↦ Fin (D.dimension u v) → D.PairComponentField labels t u i j),
    kernelCokernelMap (D.pairLeftMatrix labels t u i j) (D.pairRightMatrix labels t u i j)
      ((extensionMatrix (b := p.target) ξ).submatrix id (D.test u).indexing) ≠ 0

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The raw adjugate relation and the nonzero actual connecting map are equivalent.
Both coranks and extraction of a standard arrow cochain are proved algebraically. -/
theorem relation_iff_nonzero_connecting
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)
    (t u : Fin D.count) (i : Fin (labels t).count) (j : Fin (labels u).count) :
    D.polynomialResidueRelation labels t u i j ↔
      D.NonzeroMovingConnectingMap labels t u i j := by
  let L := D.PairComponentField labels t u i j
  let : Field L := inferInstance
  let A := D.pairLeftMatrix labels t u i j
  let B := D.pairRightMatrix labels t u i j
  have hA := D.det_pairLeftMatrix labels t u i j
  have hB := D.det_pairRightMatrix labels t u i j
  have hrA := D.pairLeftMatrix_corank_one labels t u i j
  have hrB := D.pairRightMatrix_corank_one labels t u i j
  rw [D.relation_iff_generic_residue]
  constructor
  · rintro ⟨w, hw⟩
    let ξ := (arrowCoords (D.dimension t) (D.dimension u) L).symm (Pi.single w.1 1)
    refine ⟨ξ, ?_⟩
    apply (kernelCokernelMap_ne_zero_iff_adjugate A B
      ((extensionMatrix (b := p.target) ξ).submatrix id (D.test u).indexing)
      hA hB hrA hrB).mpr
    intro hz
    apply hw
    rw [D.generic_rawResidue,
      D.map_rawExtensionMatrix t u (D.pairResidueHom labels t u i j) w.1]
    exact congrArg (fun M ↦ M w.2.1 w.2.2) hz
  · rintro ⟨ξ, hξ⟩
    have hn := (kernelCokernelMap_ne_zero_iff_adjugate A B
      ((extensionMatrix (b := p.target) ξ).submatrix id (D.test u).indexing)
      hA hB hrA hrB).mp hξ
    obtain ⟨w, a, c, hw⟩ := exists_standard_residue
      (d := D.dimension t) (e := D.dimension u) (b := p.target) A B (D.test u).indexing ξ hn
    refine ⟨⟨w, a, c⟩, ?_⟩
    rw [D.generic_rawResidue,
      D.map_rawExtensionMatrix t u (D.pairResidueHom labels t u i j) w]
    exact hw

end TestDecomposition

/-- The sole remaining geometric implication: positive generic quiver Ext has a nonzero
actual connecting map at a moving pair component over the fixed generic target. Complete
labels, their function fields, both line coranks, primitive/projective source genericity,
and standard-cochain extraction are supplied by the preceding algebraic theorems.

This is the moving-support localization step of `local-extension-blocks-and-residues`;
its common-base exclusion uses `local-lemma-4`, not just purity or pointwise rank bounds. -/
def MovingConnectingDetectionWithModel (Model : Pair → Type*) : Prop :=
  ∀ p : Pair, p.IsReduced → Model p → ∀ D : TestDecomposition p,
    ∀ t u, t ≠ u → D.extArrow t u →
      ∃ i j, D.NonzeroMovingConnectingMap D.geometricLabels t u i j

/-- The reduced geometric premise is equivalent to the frozen detection input, rather
than an additional stronger choice of labels or an assumed corank condition. -/
theorem geometricResidueDetection_iff_moving_connecting {Model : Pair → Type*} :
    GeometricResidueDetectionWithModel Model ↔ MovingConnectingDetectionWithModel Model := by
  constructor
  · intro h p hp model D
    obtain ⟨labels, hd⟩ := h p hp model D
    have hc := D.polynomialResidueDetection_independent_labels labels D.geometricLabels hd
    intro t u htu hext
    obtain ⟨i, j, hij⟩ := hc t u htu hext
    exact ⟨i, j, (D.relation_iff_nonzero_connecting D.geometricLabels t u i j).mp hij⟩
  · intro h p hp model D
    refine ⟨D.geometricLabels, ?_⟩
    intro t u htu hext
    obtain ⟨i, j, hij⟩ := h p hp model D t u htu hext
    exact ⟨i, j, (D.relation_iff_nonzero_connecting D.geometricLabels t u i j).mpr hij⟩

end StretchedLRFiniteness.Skeleton
