/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval
import AFPublic.Shared.RingTheory.Kaehler.FieldInjection
import Mathlib.Tactic

/-! # Independence of pulled-back rational differentials -/

public section

namespace Derivation

/-- After pullback to a larger function field, no nonzero ground-field
combination of independent differentials vanishes on all relative derivations. -/
theorem kaehlerEval_map_independent {k L K R : Type} [Field k] [Field L] [Field K]
    [CharZero L] [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    [Algebra.EssFiniteType L K] [Fintype R] {ω : R → KaehlerDifferential k L}
    (hi : LinearIndependent k ω) (c : R → k) (hc : c ≠ 0) :
    ∃ X ∈ relative k K, (∑ r, algebraMap k K (c r) •
      kaehlerEval k K (KaehlerDifferential.map k k L K (ω r))) X ≠ 0 := by
  have hn : (∑ r, c r • ω r) ≠ 0 := fun h ↦ hc (funext (Fintype.linearIndependent_iff.mp hi c h))
  let f := KaehlerDifferential.map k k L K
  have hm : f (∑ r, c r • ω r) ≠ 0 := by
    intro h
    exact hn (KaehlerDifferential.map_injective_of_charZero k L K (h.trans (map_zero f).symm))
  obtain ⟨X, hx, hX⟩ := exists_kaehlerEval_ne_zero hm
  refine ⟨X, hx, ?_⟩
  simpa only [f, map_sum, LinearMap.map_smul_of_tower, algebraMap_smul] using hX

end Derivation
