/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Independent families from scalar extensions of subspaces -/

public section

namespace Submodule

/-- The span of the image after scalar extension has rank at most that of the source subspace. -/
theorem exists_linearIndependent_of_span_image {k C W Y : Type} [Field k] [Field C] [Algebra k C]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module C Y] [Module k Y]
    [IsScalarTower k C Y] (U : Submodule k W) (f : W →ₗ[k] Y) {n : ℕ} {v : Fin n → Y}
    (hv : LinearIndependent C v) (hm : ∀ i, v i ∈ Submodule.span C (f '' (U : Set W))) :
    ∃ w : Fin n → W, LinearIndependent k w ∧ ∀ i, w i ∈ U := by
  let S := Submodule.span C ((U.map f : Submodule k Y) : Set Y)
  let v' (i : Fin n) : S := ⟨v i, hm i⟩
  have hv' : LinearIndependent C v' := LinearIndependent.of_comp (v := v') S.subtype hv
  have hrank : Cardinal.mk (Fin n) ≤ Module.rank k U :=
    hv'.cardinal_le_rank.trans ((Submodule.rank_span_le_rank (U.map f)).trans
      (rank_map_le f U))
  rw [Module.Free.rank_eq_card_chooseBasisIndex] at hrank
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hrank
  let b := Module.Free.chooseBasis k U
  refine ⟨fun i ↦ (b (e i)).val, ?_, fun i ↦ (b (e i)).property⟩
  exact (b.linearIndependent.comp e e.injective).map' U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)

end Submodule
