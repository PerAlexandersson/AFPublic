/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import AFPublic.Shared.RingTheory.Kaehler.ConstantClosed

/-! # Independence of differential bases under separable field extensions -/

public section

namespace KaehlerDifferential

open Derivation

/-- Separable algebraic extensions of the differential base and the ambient field
preserve the independence of a basis of differentials. -/
theorem linearIndependent_map_basis_algebraic {k C L M I : Type} [Field k] [Field C] [Field L]
    [Field M] [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
    [IsScalarTower k C M] [IsScalarTower k L M] [Algebra.IsSeparable k C]
    [Algebra.IsSeparable L M] (b : Module.Basis I L (KaehlerDifferential k L)) :
    LinearIndependent M (fun i ↦ KaehlerDifferential.map k C L M (b i)) := by
  classical
  rw [linearIndependent_iff']
  intro s a he i hi
  let d := (b.coord i).compDer (D k L)
  let X := d.restrictScalars ℤ
  have hx : X ∈ relative k L := (mem_relative _).mpr d.map_algebraMap
  obtain ⟨U, hu, h⟩ := exists_constant_lift (M := M) (C := C) X hx
  have hd : (kaehlerEval k L).flip X = b.coord i := by
    apply Derivation.liftKaehlerDifferential_unique
    exact Derivation.ext fun x ↦ kaehlerEval_D hx x
  have hv (j : I) : (kaehlerEval C M).flip U (map k C L M (b j)) = if j = i then 1 else 0 := by
    rw [LinearMap.flip_apply, eval_constant_extension _ hx hu h, ← LinearMap.flip_apply, hd]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, apply_ite]
  simpa [map_sum, _root_.map_smul, hv, hi] using congrArg ((kaehlerEval C M).flip U) he

end KaehlerDifferential
