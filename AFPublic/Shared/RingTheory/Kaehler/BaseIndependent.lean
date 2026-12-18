/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import AFPublic.Shared.RingTheory.Kaehler.FieldInjection

/-! # Independence of differential bases after scalar extension -/

public section

namespace KaehlerDifferential

/-- A basis of differentials stays linearly independent over a characteristic-zero
extension field of essentially finite type. -/
theorem linearIndependent_map_basis {k L K I : Type} [Field k] [Field L] [Field K]
    [CharZero L] [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    [Algebra.EssFiniteType L K] (b : Module.Basis I L (KaehlerDifferential k L)) :
    LinearIndependent K (fun i ↦ KaehlerDifferential.map k k L K (b i)) := by
  simpa only [Function.comp_def, Module.Basis.baseChange_apply, mapBaseChange_tmul, one_smul]
    using (b.baseChange K).linearIndependent.map' (mapBaseChange k L K)
      (LinearMap.ker_eq_bot.mpr (mapBaseChange_injective_of_charZero k L K))

end KaehlerDifferential
