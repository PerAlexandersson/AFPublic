/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.RationalPolytope
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Stretched Littlewood–Richardson coefficients: definitions

## Main declarations

* `LittlewoodRichardson.lrStretch lam μ ν n`: the stretched coefficient `c^{nν}_{nλ,nμ}`,
  counted by Littlewood–Richardson tableaux of shape `nν/nλ` and content `nμ`.
* `LittlewoodRichardson.lrPolytopeAt r lam μ ν`: the Littlewood–Richardson polytope in `r` rows.
* `LittlewoodRichardson.lrDim lam μ ν`: its dimension, in the least number of rows.
-/

public section

namespace LittlewoodRichardson

/-- `n ↦ c^{nν}_{nλ,nμ}`: Littlewood–Richardson tableaux of shape `nν/nλ` and content `nμ`. -/
@[expose]
noncomputable def lrStretch (lam μ ν : YoungDiagram) (n : ℕ) : ℕ :=
  Nat.card (TauCeti.LRTableau (lam.stretch n) (ν.stretch n) (μ.stretch n))

/-- The least number of rows that holds the three diagrams. -/
@[expose]
def lrRank (lam μ ν : YoungDiagram) : ℕ := max (lam.colLen 0) (max (μ.colLen 0) (ν.colLen 0))

/-- The Littlewood–Richardson polytope of `c^ν_{λμ}` in `r` rows. -/
@[expose]
noncomputable def lrPolytopeAt (r : ℕ) (lam μ ν : YoungDiagram) :
    RationalPolytope (Fin (r + 1) × Fin r) :=
  SkewGT.lrRationalPolytope (SkewGT.shapeVec r ν) (SkewGT.shapeVec r lam) (SkewGT.shapeVec r μ)

/-- The dimension of the Littlewood–Richardson polytope (equal to the hive dimension). -/
@[expose]
noncomputable def lrDim (lam μ ν : YoungDiagram) : ℕ :=
  Module.finrank ℚ (vectorSpan ℚ (lrPolytopeAt (lrRank lam μ ν) lam μ ν).toSet)

end LittlewoodRichardson
