/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.RegularClosed
public import AFPublic.Shared.RingTheory.Kaehler.RegularDescent
import AFPublic.Shared.RingTheory.Kaehler.Conjugation
import AFPublic.Shared.RingTheory.Kaehler.ConstantClosed
import AFPublic.Shared.RingTheory.Kaehler.ConstantExpansion
import AFPublic.Shared.LinearAlgebra.SpanIndependent
import Mathlib.Tactic

/-! # Descent of independent regular closed forms from the geometric field -/

public section

namespace KaehlerDifferential

variable {k C L M : Type} [Field k] [Field C] [Field L] [Field M]
  [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
  [IsScalarTower k C M] [IsScalarTower k L M] [Infinite k] [IsGalois k C] [IsGalois L M]

/-- Every regular closed form over the geometric field is a linear combination,
over the new constants, of pullbacks of regular closed forms. -/
theorem mem_span_regularClosed (h : algebraicClosure k L = ⊥)
    (hg : IntermediateField.adjoin L (Set.range (algebraMap C M)) = ⊤)
    {ω : KaehlerDifferential C M} (hω : ω ∈ regularClosed C M) :
    ω ∈ Submodule.span C (map k C L M '' (regularClosed k L : Set (KaehlerDifferential k L))) := by
  obtain ⟨I, _, c, η, hc, rfl⟩ := exists_constant_expansion k L hg ω
  have he (i : I) : map k C L M (η i) ∈ regularClosed C M := by
    refine IsGalois.mem_of_conjugate_sums (M := M) h hc _ (fun j ↦ map k C L M (η j)) ?_ i
    intro σ
    obtain ⟨g, hf, hs, hr⟩ := exists_conjugation (k := k) (C := C) σ
    simpa only [map_sum, hs, hf] using hr _ hω
  apply Submodule.sum_mem
  intro i _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨η i, ?_, rfl⟩)
  exact ⟨(he i).1.of_constant_extension h hg, (he i).2.of_constant_extension⟩

/-- The lower bound on the number of regular closed forms descends through a
Galois extension of constants, including the algebraic closure in characteristic zero. -/
theorem independent_regular_of_constants (h : algebraicClosure k L = ⊥)
    (hg : IntermediateField.adjoin L (Set.range (algebraMap C M)) = ⊤)
    {n : ℕ} {ω : Fin n → KaehlerDifferential C M}
    (hi : LinearIndependent C ω) (hr : ∀ i, ValuativelyRegular (ω i) ∧ TensorClosed (ω i)) :
    ∃ η : Fin n → KaehlerDifferential k L, LinearIndependent k η ∧
      ∀ i, ValuativelyRegular (η i) ∧ TensorClosed (η i) := by
  exact (regularClosed k L).exists_linearIndependent_of_span_image
    ((map k C L M).restrictScalars k) hi (fun i ↦ mem_span_regularClosed h hg (hr i))

end KaehlerDifferential
