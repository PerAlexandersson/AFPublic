/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Young.YoungDiagram
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
public import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Tactic

/-!
# Omega on Schur functions indexed by Young diagrams

This diagram-indexed adapter preserves the LR conjugation interface over the pinned
Tau Ceti `d91980bd` partition-indexed API. Its proof was retained from AF's port of
Tau Ceti `2843bb3f` (Apache-2.0).
-/

public section

namespace TauCeti.SymmetricFunction

open MvPolynomial DirectSum

variable {R : Type*} [CommRing R]

/-- **`ω(s_λ) = s_(λᵗ)` for a Young diagram**: the involution `ω` sends the Schur function of a
diagram `λ`, in degree `|λ|`, to the Schur function of the transposed diagram. -/
theorem omega_of_stableSchur_shapePartition (μ : YoungDiagram) :
    omega R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      DirectSum.of _ μ.transpose.card (stableSchur R (shapePartition μ.transpose)) := by
  rw [omega_of_stableSchur]
  refine ext_specialization fun d ↦ ?_
  simp only [specialization_of, coe_stableSymmetricProj_stableSchur,
    schurPoly_eq_rename, YoungDiagram.ofPartition_conjugate, ofPartition_shapePartition]

end TauCeti.SymmetricFunction
