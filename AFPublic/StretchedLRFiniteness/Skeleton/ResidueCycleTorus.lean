/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleTuple
public import AFPublic.Shared.RepresentationTheory.Quiver.DiagonalGauge
import AFPublic.StretchedLRFiniteness.Skeleton.CoreLemma1
import Mathlib.Tactic
public import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCyclePullback
import AFPublic.StretchedLRFiniteness.Skeleton.ResidueCycleBlockCoordinates
import AFPublic.Shared.RingTheory.MvPolynomial.CycleRescaling
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Equivariance of the actual cycle source coordinates -/

@[expose] public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton.TestDecomposition

open Quiver Quiver.RepSpace

variable {p : Pair} (D : TestDecomposition p) {K : Type*} [Field K]

/-- Coordinate scalars in the frozen constant source frames. -/
def summandUnits (scales : Fin D.count → Kˣ) (v : p.quiver.Vertex) (r : Fin (p.source v)) : Kˣ :=
  scales ((D.sourceBlockIndex v).symm r).1

/-- Scale each original test source by its own unit. -/
def summandGauge (scales : Fin D.count → Kˣ) :
    GaugeGroup K p.quiver.Vertex (fun v ↦ Fin (p.source v) → K) :=
  coordinateDiagonalGauge (D.summandUnits scales)

/-- The inverse-gauge multiplier on one original arrow coordinate. -/
def summandRatio (scales : Fin D.count → Kˣ) (a : RepVar p.source) : K :=
  (D.summandUnits scales a.1.2.1 a.2.1 : K)⁻¹ * D.summandUnits scales a.1.1 a.2.2

/-- Every split-source point is fixed by all independent summand scalings. -/
theorem summandRatio_mul_splitSourceEntry (scales : Fin D.count → Kˣ)
    (A : ∀ j, CoordRep K p.quiver.Vertex (D.dimension j)) (a : RepVar p.source) :
    D.summandRatio scales a * D.splitSourceEntry A a = D.splitSourceEntry A a := by
  classical
  rcases a with ⟨a, r, s⟩
  simp only [splitSourceEntry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r' _
  apply Finset.sum_congr rfl
  intro s' _
  split_ifs with h
  · rw [← h.1, ← h.2]
    simp [summandRatio, summandUnits]
  · simp

variable {D} {S : ExtensionResidueSystem D} {t u : Fin D.count}

end StretchedLRFiniteness.Skeleton.TestDecomposition
