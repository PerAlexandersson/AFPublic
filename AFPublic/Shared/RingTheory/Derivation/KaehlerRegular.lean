/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.KaehlerEval
public import AFPublic.Shared.RingTheory.Derivation.RegularForm
import all AFPublic.Shared.RingTheory.Derivation.RegularForm
import Mathlib.Tactic.Ring

/-! # Valuative regularity and closedness of Kähler forms -/

public section

namespace Derivation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- A differential admitting a lift to every discrete valuation ring of the extension
contracts into each such ring on derivations preserving that ring. -/
theorem regularForm_kaehlerEval {ω : KaehlerDifferential k K}
    (h : ∀ (S : Subalgebra k K) [IsDiscreteValuationRing S] [IsFractionRing S K],
      ω ∈ LinearMap.range (KaehlerDifferential.map k k S K)) :
    RegularForm k (kaehlerEval k K ω) := by
  intro S _ _ X hX hS
  obtain ⟨η, rfl⟩ := h S
  clear h
  have hm : η ∈ Submodule.span S (Set.range (KaehlerDifferential.D k S)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    rw [KaehlerDifferential.map_D, kaehlerEval_D hX]
    exact hS a
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact S.zero_mem
  | add a b _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact S.add_mem ha hb
  | smul a b _ hb =>
    rw [(KaehlerDifferential.map k k S K).map_smul]
    change (kaehlerEval k K (algebraMap S K a • KaehlerDifferential.map k k S K b)) X ∈ S
    rw [(kaehlerEval k K).map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact S.mul_mem a.property hb

/-- The alternating derivative of coefficients in a presentation as a sum of
multiples of exact differentials tests closedness on relative derivations. -/
theorem isClosedFormOn_kaehlerEval {I : Type} [Fintype I] {ω : KaehlerDifferential k K}
    (u v : I → K) (hω : ω = ∑ i, u i • KaehlerDifferential.D k K (v i))
    (h : ∀ X ∈ relative k K, ∀ Y ∈ relative k K,
      (∑ i, (X (u i) * Y (v i) - Y (u i) * X (v i))) = 0) :
    IsClosedFormOn (relative k K) (kaehlerEval k K ω) := by
  have he (X : Derivation ℤ K K) (hX : X ∈ relative k K) :
      kaehlerEval k K ω X = ∑ i, u i * X (v i) := by
    rw [hω]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(kaehlerEval k K).map_smul, LinearMap.smul_apply, kaehlerEval_D hX, smul_eq_mul]
  intro X hX Y hY
  have hb : ⁅X, Y⁆ ∈ relative k K :=
    vertical_bracket (⊥ : IntermediateField k K) X hX Y hY
  have hterm (i : I) : X (u i * Y (v i)) - Y (u i * X (v i)) =
      (X (u i) * Y (v i) - Y (u i) * X (v i)) + u i * ⁅X, Y⁆ (v i) := by
    simp only [leibniz, smul_eq_mul, commutator_apply]
    ring
  simp only [he X hX, he Y hY, he _ hb, map_sum, ← Finset.sum_sub_distrib, hterm,
    Finset.sum_add_distrib, h X hX Y hY, zero_add]

end Derivation
