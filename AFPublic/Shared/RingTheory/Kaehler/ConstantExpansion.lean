/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Kaehler.Basic
import AFPublic.Shared.FieldTheory.ScalarExpansion
import Mathlib.Tactic.Choose
import AFPublic.Shared.RingTheory.ConstantLocalization

/-! # Expansion of differentials after extending the constants -/

public section

namespace KaehlerDifferential

/-- On an algebraic compositum, each differential is a finite sum of pullbacks
with linearly independent constants as coefficients. -/
theorem exists_constant_expansion (k L : Type) {C M : Type}
    [Field k] [Field C] [Field L] [Field M] [Algebra k C] [Algebra k L] [Algebra k M]
    [Algebra C M] [Algebra L M] [IsScalarTower k C M] [IsScalarTower k L M]
    [Algebra.IsSeparable L M]
    (hg : IntermediateField.adjoin L (Set.range (algebraMap C M)) = ⊤)
    (ω : KaehlerDifferential C M) :
    ∃ (I : Type) (_ : Fintype I) (c : I → C) (η : I → KaehlerDifferential k L),
      LinearIndependent k c ∧ (∑ i, c i • map k C L M (η i)) = ω := by
  let f := (map k C L M).restrictScalars k
  let V := LinearMap.range f
  let P := Submodule.span C (V : Set (KaehlerDifferential C M))
  have hm : ω ∈ Submodule.span M (Set.range (D C M)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  have hp : ω ∈ P := by
    induction hm using Submodule.closure_induction with
    | zero => exact P.zero_mem
    | add _ _ _ _ hx hy => exact P.add_mem hx hy
    | smul_mem m _ hx =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨I, _, c, y, _, rfl⟩ := Subalgebra.exists_constant_expansion k C L hg x
      obtain ⟨J, _, d, z, _, rfl⟩ := Subalgebra.exists_constant_expansion k C L hg m
      rw [_root_.map_sum, Finset.smul_sum]
      refine P.sum_mem fun i _ ↦ ?_
      rw [(D C M).map_smul, smul_comm, ← map_D k C L M, Finset.sum_smul]
      refine P.smul_mem _ (P.sum_mem fun j _ ↦ ?_)
      rw [smul_assoc, IsScalarTower.algebraMap_smul M, ← map_smul]
      exact P.smul_mem _ (Submodule.subset_span (show _ ∈ V from ⟨_, rfl⟩))
  obtain ⟨I, _, c, v, hc, hv, he⟩ := V.scalar_expansion hp
  choose η hη using hv
  refine ⟨I, inferInstance, c, η, hc, ?_⟩
  exact (Finset.sum_congr rfl fun i _ ↦ congrArg (c i • ·) (hη i)).trans he

end KaehlerDifferential
