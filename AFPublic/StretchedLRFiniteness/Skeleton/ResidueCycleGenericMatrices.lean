/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleGenericPoints
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.CorankOneDetection
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePrimitiveGenericity
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleProducts
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
import Mathlib.Algebra.CharZero.Infinite

/-!
# Automatic determinantal geometry at the actual pair-component point

## Main declarations

* `TestDecomposition.pairLeftMatrix`, `pairRightMatrix`: actual full test matrices at
  the explicit generic point of the same pair component.
* `TestDecomposition.pairLeftMatrix_corank_one`, `pairRightMatrix_corank_one`: primitivity,
  distinct labels and determinant derivatives prove both coranks without geometric inputs.
* `TestDecomposition.generic_rawResidue`: specialization of the actual standard cochain.

Source: companion `local-extension-blocks-and-residues`, the line-cokernel locus of the
integral test divisors. No smoothness or transverse-intersection hypothesis is assumed.
-/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver.RepSpace MvPolynomial

variable {p : Pair} (D : TestDecomposition p)
    (labels : ∀ t, GeometricFactorLabels (D.test t).polynomial)

/-- The full test differential over the geometric target coefficient field. -/
def geometricTestMatrix (t : Fin D.count) :
    Matrix (AIdx (D.dimension t) p.target) (AIdx (D.dimension t) p.target)
      (MvPolynomial (RepVar (D.dimension t)) (TargetAlgebraicClosure p.target)) :=
  (D.residueTestMatrix t).map
    (map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target)))

open scoped Classical in
/-- Its determinant is the actual full test, with its source gcd retained. -/
theorem det_geometricTestMatrix (t : Fin D.count) :
    (D.geometricTestMatrix t).det =
      atGeometricGenericTarget (determinantPolynomial (D.test t).indexing) := by
  classical
  rw [geometricTestMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    D.det_residueTestMatrix]
  rfl

/-- Restrict the pair-component point to its first geometric source block. -/
def pairLeftHom (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    MvPolynomial (RepVar (D.dimension t)) (TargetAlgebraicClosure p.target) →+*
      D.PairComponentField labels t u i j :=
  (D.pairComponentHom labels t u i j).comp
    (rename (R := TargetAlgebraicClosure p.target) Sum.inl).toRingHom

/-- Restrict the pair-component point to its second geometric source block. -/
def pairRightHom (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    MvPolynomial (RepVar (D.dimension u)) (TargetAlgebraicClosure p.target) →+*
      D.PairComponentField labels t u i j :=
  (D.pairComponentHom labels t u i j).comp
    (rename (R := TargetAlgebraicClosure p.target) Sum.inr).toRingHom

/-- The kernel in the first block is exactly its principal label prime. -/
theorem pairLeftHom_eq_zero_iff (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count)
    (P : MvPolynomial (RepVar (D.dimension t)) (TargetAlgebraicClosure p.target)) :
    D.pairLeftHom labels t u i j P = 0 ↔ (labels t).factor i ∣ P := by
  rw [pairLeftHom, RingHom.comp_apply]
  exact (primeGenericPoint_eq_zero_iff (D.pairComponentIdeal labels t u i j) _).trans
    (ResiduePolynomial.rename_left_mem_pairIdeal_iff
      ((labels t).irreducible i) ((labels u).irreducible j) P)

/-- The kernel in the second block is exactly its principal label prime. -/
theorem pairRightHom_eq_zero_iff (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count)
    (P : MvPolynomial (RepVar (D.dimension u)) (TargetAlgebraicClosure p.target)) :
    D.pairRightHom labels t u i j P = 0 ↔ (labels u).factor j ∣ P := by
  rw [pairRightHom, RingHom.comp_apply]
  exact (primeGenericPoint_eq_zero_iff (D.pairComponentIdeal labels t u i j) _).trans
    (ResiduePolynomial.rename_right_mem_pairIdeal_iff
      ((labels t).irreducible i) ((labels u).irreducible j) P)

/-- The first actual full test matrix over the component function field. -/
def pairLeftMatrix (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    Matrix (AIdx (D.dimension t) p.target) (AIdx (D.dimension t) p.target)
      (D.PairComponentField labels t u i j) :=
  (D.geometricTestMatrix t).map (D.pairLeftHom labels t u i j)

/-- The second actual full test matrix over the component function field. -/
def pairRightMatrix (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    Matrix (AIdx (D.dimension u) p.target) (AIdx (D.dimension u) p.target)
      (D.PairComponentField labels t u i j) :=
  (D.geometricTestMatrix u).map (D.pairRightHom labels t u i j)

open scoped Classical in
/-- The first determinant vanishes identically on the pair component. -/
theorem det_pairLeftMatrix (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    (D.pairLeftMatrix labels t u i j).det = 0 := by
  rw [pairLeftMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    D.det_geometricTestMatrix, D.pairLeftHom_eq_zero_iff]
  exact ResiduePolynomial.label_dvd_full_test D labels t i

open scoped Classical in
/-- The second determinant vanishes identically on the pair component. -/
theorem det_pairRightMatrix (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    (D.pairRightMatrix labels t u i j).det = 0 := by
  rw [pairRightMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    D.det_geometricTestMatrix, D.pairRightHom_eq_zero_iff]
  exact ResiduePolynomial.label_dvd_full_test D labels u j

open scoped Classical in
/-- The first generic corank is one by the simple label multiplicity. -/
theorem pairLeftMatrix_corank_one (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    (D.pairLeftMatrix labels t u i j).rank + 1 =
      Fintype.card (AIdx (D.dimension t) p.target) := by
  apply Matrix.rank_add_one_eq_card_of_simple_factor
    (D.geometricTestMatrix t) (D.pairLeftHom labels t u i j) ((labels t).irreducible i)
  · rw [D.det_geometricTestMatrix]
    exact ResiduePolynomial.label_dvd_full_test D labels t i
  · rw [D.det_geometricTestMatrix]
    exact D.label_simple_full_test labels t i
  · exact D.pairLeftHom_eq_zero_iff labels t u i j

open scoped Classical in
/-- The second generic corank is one by the simple label multiplicity. -/
theorem pairRightMatrix_corank_one (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) :
    (D.pairRightMatrix labels t u i j).rank + 1 =
      Fintype.card (AIdx (D.dimension u) p.target) := by
  apply Matrix.rank_add_one_eq_card_of_simple_factor
    (D.geometricTestMatrix u) (D.pairRightHom labels t u i j) ((labels u).irreducible j)
  · rw [D.det_geometricTestMatrix]
    exact ResiduePolynomial.label_dvd_full_test D labels u j
  · rw [D.det_geometricTestMatrix]
    exact D.label_simple_full_test labels u j
  · exact D.pairRightHom_eq_zero_iff labels t u i j

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The frozen raw cochain polynomial evaluates to the actual adjugate product at
this component's generic point. All coefficient maps and both source blocks agree. -/
theorem generic_rawResidue (t u : Fin D.count)
    (i : Fin (labels t).count) (j : Fin (labels u).count) (w : D.ResidueIndex t u) :
    D.pairResidueHom labels t u i j (D.rawResiduePolynomial t u w) =
      ((D.pairLeftMatrix labels t u i j).adjugate *
        (D.rawExtensionMatrix t u w.1).map (D.pairResidueHom labels t u i j) *
          (D.pairRightMatrix labels t u i j).adjugate) w.2.1 w.2.2 := by
  let : Field (D.PairComponentField labels t u i j) := inferInstance
  have he := D.map_rawResiduePolynomial t u (D.pairResidueHom labels t u i j) w
  rw [← D.map_rawExtensionMatrix t u (D.pairResidueHom labels t u i j) w.1] at he
  have hl : (D.residueTestMatrix t).map (fun q ↦
      D.pairResidueHom labels t u i j (rename Sum.inl q)) =
        D.pairLeftMatrix labels t u i j := by
    apply Matrix.ext
    intro a c
    change D.pairComponentHom labels t u i j
      (map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
        (rename Sum.inl _)) = D.pairComponentHom labels t u i j (rename Sum.inl (map _ _))
    rw [map_rename]
  have hr : (D.residueTestMatrix u).map (fun q ↦
      D.pairResidueHom labels t u i j (rename Sum.inr q)) =
        D.pairRightMatrix labels t u i j := by
    apply Matrix.ext
    intro a c
    change D.pairComponentHom labels t u i j
      (map (algebraMap (TargetFunctionField p.target) (TargetAlgebraicClosure p.target))
        (rename Sum.inr _)) = D.pairComponentHom labels t u i j (rename Sum.inr (map _ _))
    rw [map_rename]
  rw [hl, hr] at he
  exact he

end StretchedLRFiniteness.Skeleton.TestDecomposition
