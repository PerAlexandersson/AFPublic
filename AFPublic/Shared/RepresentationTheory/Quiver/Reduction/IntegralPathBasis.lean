/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathProjectiveHomDimensions
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
public import AFPublic.Shared.RepresentationTheory.Quiver.RepSpace
public import Mathlib.Combinatorics.Quiver.Path

/-!
# The integral path-count basis

## Main declarations

* `pathDimensionZ`: integral dimensions counting paths out of a vertex.
* `eulerForm_left_ext`: integral Euler nondegeneracy when all path sets are finite.
* `pathDimensionZ_expansion`: an explicit integral expansion in projective dimensions.

Source: companion revision 6b849680, `models-proposition-1`, dimension-lattice paragraph.
TauCeti `RepresentationTheory/Quiver/EulerForm.lean`, d91980bd (Apache-2.0), supplies both
path-count evaluation identities. The conclusion is integral, with no saturation assumption.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)] [∀ i j : Q, Finite (_root_.Quiver.Path i j)]

/-- The actual integral path-count vector out of i. -/
def pathDimensionZ (Q : Type) [Quiver.{0} Q] (i : Q) : Q → ℤ :=
  fun v ↦ (Nat.card (_root_.Quiver.Path i v) : ℤ)

/-- Pairing a projective path-count vector on the left evaluates the other vector. -/
theorem eulerForm_pathDimensionZ_left (i : Q) (y : Q → ℤ) :
    eulerForm Q (pathDimensionZ Q i) y = y i := by
  rw [← tauCeti_eulerForm_eq]
  exact TauCeti.eulerForm_card_path_left Q i y

/-- Integral Euler functionals on the coordinate vectors distinguish all integral vectors. -/
theorem eulerForm_left_ext [DecidableEq Q] {x y : Q → ℤ}
    (h : ∀ i, eulerForm Q x (Pi.single i 1) = eulerForm Q y (Pi.single i 1)) : x = y := by
  ext i
  rw [← TauCeti.eulerForm_card_path_right Q x i, ← TauCeti.eulerForm_card_path_right Q y i,
    tauCeti_eulerForm_eq, tauCeti_eulerForm_eq, eulerForm_right_basis, eulerForm_right_basis]
  simp_rw [h]

/-- The projective dimensions span the full integral lattice, with explicit Euler coefficients. -/
theorem pathDimensionZ_expansion [DecidableEq Q] (x : Q → ℤ) :
    x = fun v ↦ ∑ i, eulerForm Q x (Pi.single i 1) * pathDimensionZ Q i v := by
  refine eulerForm_left_ext fun j ↦ ?_
  rw [eulerForm_sum_left]
  simp_rw [eulerForm_mul_left, eulerForm_pathDimensionZ_left]
  simp [Pi.single_apply, eq_comm]

end Quiver.RepSpace.Reduction
