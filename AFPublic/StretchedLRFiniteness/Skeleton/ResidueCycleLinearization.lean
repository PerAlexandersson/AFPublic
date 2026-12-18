/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePullback
public import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialRankNormalization
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.PolynomialDifferential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Linearization of the actual full source-family differential -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} {D : TestDecomposition p} {S : ExtensionResidueSystem D}
  {t u : Fin D.count} {K : Type*} [Field K] [Algebra ℂ K]

open scoped Classical in
/-- The constant differential in the same original full-source frames. -/
def cycleSplitDifferential (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (B : CoordRep K p.quiver.Vertex p.target) :
    Matrix (AIdx p.source p.target) (AIdx p.source p.target) K :=
  (LinearMap.toMatrix' (matrixDifferential p.source p.target K
    (fun i j a r s ↦ D.splitSourceEntry A ⟨⟨i, j, a⟩, r, s⟩)
    (fun i j a r s ↦ arrowCoords p.target p.target K B ⟨⟨i, j, a⟩, r, s⟩))).submatrix
      id D.indexing

end StretchedLRFiniteness.Skeleton.TestDecomposition
