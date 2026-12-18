/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleTuple
public import AFPublic.Shared.LinearAlgebra.Matrix.PolynomialRankNormalization
public import Mathlib.Topology.Path
public import AFPublic.Shared.LinearAlgebra.Matrix.BlockRankNormalization
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleBlockCoordinates
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleLinearization
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleCochains
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePullback
public import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma3Cycle
import Mathlib.Tactic
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleTorus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-! # Assigned-label divisibility gives the actual group-factor vanishing -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace

namespace TestDecomposition

variable {p : Pair} (D : TestDecomposition p) {K : Type*} [Field K]

open scoped Classical in
/-- The universal split source uses independent coordinates on all original tests. -/
def splitSourceCoordinate (a : RepVar p.source) :
    MvPolynomial (Σ j, RepVar (D.dimension j)) K :=
  ∑ j, ∑ r : Fin (D.dimension j a.1.2.1), ∑ s : Fin (D.dimension j a.1.1),
    if D.sourceBlockIndex a.1.2.1 ⟨j, r⟩ = a.2.1 ∧
        D.sourceBlockIndex a.1.1 ⟨j, s⟩ = a.2.2 then MvPolynomial.X ⟨j, a.1, r, s⟩ else 0

/-- Source restriction on coordinate rings, before choosing any labelled source tuple. -/
def splitSourceSubstitution : MvPolynomial (RepVar p.source) K →ₐ[K]
    MvPolynomial (Σ j, RepVar (D.dimension j)) K :=
  MvPolynomial.aeval (D.splitSourceCoordinate (K := K))

open scoped Classical in
/-- Specializing the universal split coordinates gives exactly the frozen split entries. -/
theorem aeval_splitSourceCoordinate
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j)) (a : RepVar p.source) :
    MvPolynomial.aeval (fun s : Σ j, RepVar (D.dimension j) ↦
      arrowCoords (D.dimension s.1) (D.dimension s.1) K (A s.1) s.2)
        (D.splitSourceCoordinate (K := K) a) = D.splitSourceEntry A a := by
  simp [splitSourceCoordinate, splitSourceEntry, apply_ite]

/-- The universal polynomial source restriction specializes functorially. -/
theorem aeval_splitSourceSubstitution
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j))
    (f : MvPolynomial (RepVar p.source) K) :
    MvPolynomial.aeval (fun s : Σ j, RepVar (D.dimension j) ↦
      arrowCoords (D.dimension s.1) (D.dimension s.1) K (A s.1) s.2)
        (D.splitSourceSubstitution f) = MvPolynomial.aeval (D.splitSourceEntry A) f := by
  rw [splitSourceSubstitution, MvPolynomial.comp_aeval_apply]
  have he : (fun i ↦ MvPolynomial.aeval (fun s : Σ j, RepVar (D.dimension j) ↦
      arrowCoords (D.dimension s.1) (D.dimension s.1) K (A s.1) s.2)
        (D.splitSourceCoordinate (K := K) i)) = D.splitSourceEntry A :=
    funext (D.aeval_splitSourceCoordinate A)
  rw [he]

/-- The actual original group factor on the universal split-source locus at the fixed target. -/
def splitGroupPolynomial (g : Fin D.groupCount) :
    MvPolynomial (Σ j, RepVar (D.dimension j)) (TargetAlgebraicClosure p.target) :=
  D.splitSourceSubstitution (atGeometricGenericTarget (D.groupPolynomial g))

variable {D} {S : ExtensionResidueSystem D} {t u : Fin D.count}

end TestDecomposition

end StretchedLRFiniteness.Skeleton
