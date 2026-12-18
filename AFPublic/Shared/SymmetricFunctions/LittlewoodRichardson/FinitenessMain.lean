/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.MoveSpanningProof
import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.Finiteness
public import AFPublic.Shared.SymmetricFunctions.LittlewoodRichardson.StretchDefs

/-!
# Unconditional finiteness of LR stretching functions

The move-spanning theorem discharges the geometric input in the Stage-I finiteness results.

## Main declarations

* `LittlewoodRichardson.finite_lrStretch_of_lrDim_le'`.
* `LittlewoodRichardson.finite_lrStretch_iff_exists_lrDim_le'`.
-/

public section

namespace LittlewoodRichardson

theorem finite_lrStretch_of_lrDim_le' {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧
      f 1 = k ∧ lrDim lam μ ν ≤ d}.Finite := by
  exact finite_lrStretch_of_lrDim_le SkewGT.lrMoveSpanning hk d

theorem finite_lrStretch_iff_exists_lrDim_le' {k : ℕ} (hk : 1 ≤ k) :
    {f : ℕ+ → ℕ | ∃ lam μ ν : YoungDiagram,
      (f = fun n : ℕ+ => lrStretch lam μ ν n) ∧ f 1 = k}.Finite ↔
    ∃ D : ℕ, ∀ lam μ ν : YoungDiagram,
      lrStretch lam μ ν 1 = k → lrDim lam μ ν ≤ D := by
  exact finite_lrStretch_iff_exists_lrDim_le SkewGT.lrMoveSpanning hk

end LittlewoodRichardson

end
