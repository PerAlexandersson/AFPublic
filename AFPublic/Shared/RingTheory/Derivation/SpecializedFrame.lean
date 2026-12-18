/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.FrameExpansion
public import AFPublic.Shared.RingTheory.Derivation.ChartEvaluation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

/-! # Evaluating a finite family of changes of frame -/

public section

namespace Derivation.LineFrame

variable {K F E I : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E] [Finite I]

/-- Every specialization has an evaluation homomorphism, and just one finite set
of curve factors has to be fixed for all charts and all specializations. -/
theorem specialized_frame (A : I → Subalgebra K F) (W : Subalgebra K E)
    (T : IntermediateField K E) (hd : T.LinearDisjoint F) (hw : W ≤ T.toSubalgebra)
    {G H : I → LineFrame E} (h : ∀ i, (G i).Compatible (H i) (chart (A i) W.toSubring))
    (C : ∀ i, ConnectionTerms (A i) E)
    (hc : ∀ i, IsFrameExpansion (A i) W.toSubring (h i) (C i)) :
    ∃ S : Set E, S.Finite ∧ S ⊆ W ∧
      ∀ (i : I) (y : A i →ₐ[K] K), ∃ f : chart (A i) W.toSubring →+* E,
        EvaluatesAt y f ∧ ∀ (k : Type) [Field k] [Algebra k K]
          (X : Derivation k K K) (Y : Derivation ℤ E E),
          (∀ z, Y (algebraMap K E z) = algebraMap K E (X z)) → (∀ z ∈ S, Y z = 0) →
            (C i).pointValue y X = transitionValue (h i) f Y := by
  choose S hs hw' hv using hc
  refine ⟨⋃ i, S i, Set.finite_iUnion hs, Set.iUnion_subset hw', ?_⟩
  intro i y
  obtain ⟨f, hf⟩ := chart_evaluation (A i) W T hd hw y
  refine ⟨f, hf, ?_⟩
  intro k _ _ X Y he hz
  exact hv i k y f hf X Y he fun z hmem ↦ hz z (Set.mem_iUnion.mpr ⟨i, hmem⟩)

end Derivation.LineFrame
