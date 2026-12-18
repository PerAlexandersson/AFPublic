/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.PlaceDescent
import AFPublic.Shared.RingTheory.Kaehler.ConstantClosed
import Mathlib.Tactic

/-! # Closedness descends along a differential place -/

public section

namespace DifferentialPlace

open Derivation KaehlerDifferential

variable {k L K : Type} [Field k] [Field L] [Field K]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- Brackets of lifts are lifts of brackets. Thus the closedness
equation can be checked after lifting the two derivations. -/
theorem closed (p : DifferentialPlace L K) {ω : KaehlerDifferential k L}
    (h : TensorClosed (map k k L K ω)) : TensorClosed ω := by
  apply h.of_lifts
  intro X hx
  obtain ⟨U, hu, _⟩ := p.lift X
  refine ⟨U, (mem_relative _).mpr fun c ↦ ?_, hu⟩
  rw [IsScalarTower.algebraMap_apply k L K, hu, (mem_relative _).mp hx, map_zero]

end DifferentialPlace
