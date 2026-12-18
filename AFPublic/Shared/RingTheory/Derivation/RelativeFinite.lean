/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MixedKernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import AFPublic.Shared.RingTheory.Derivation.ChartDirections

/-! # Finite-dimensional spaces of relative derivations -/

public section

namespace Derivation

/-- Relative derivations are detected by a finite family over which the field is algebraic,
provided that they annihilate the coefficients of that family. -/
theorem finiteDimensional_relative {K k F ι : Type} [Field K] [CharZero K] [Field k]
    [Algebra k K] [Field F] [Algebra F K] [Finite ι] (f : ι → K)
    (h : ∀ a : F, algebraMap F K a ∈ Set.range (algebraMap k K))
    [Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range f)) K] :
    FiniteDimensional K (relative k K) := by
  have hbase (X : relative k K) (a : F) : X.val (algebraMap F K a) = 0 := by
    obtain ⟨b, hb⟩ := h a
    rw [← hb]
    exact (mem_relative X.val).mp X.property b
  have hr (X : relative k K) : X.val ∈ relative F K := (mem_relative _).mpr (hbase X)
  apply FiniteDimensional.of_injective (chartEval (relative k K) f)
  intro X Y hXY
  refine Subtype.ext (Derivation.ext fun a ↦ ?_)
  exact eq_on_chart_algebraic (x := f) (hr X) (hr Y) (fun i ↦ congrFun hXY i)
    (Algebra.IsAlgebraic.isAlgebraic a)

end Derivation
