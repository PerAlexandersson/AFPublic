/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Lifting Kähler differentials to valuation subalgebras -/

public section

namespace KaehlerDifferential

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- A differential is valuatively regular when it comes from every valuation
subalgebra containing the ground field. -/
@[expose] def ValuativelyRegular (ω : KaehlerDifferential k L) : Prop :=
  ∀ A : Subalgebra k L, (∀ a : L, a ∈ A ∨ a⁻¹ ∈ A) →
    ω ∈ LinearMap.range (KaehlerDifferential.map k k A L)

/-- Pullback along a field extension preserves valuative regularity. -/
theorem ValuativelyRegular.map {K : Type} [Field K] [Algebra k K] [Algebra L K]
    [IsScalarTower k L K] {ω : KaehlerDifferential k L} (h : ValuativelyRegular ω) :
    ValuativelyRegular (KaehlerDifferential.map k k L K ω) := by
  intro A hA
  let B := A.comap (IsScalarTower.toAlgHom k L K)
  have hB (a : L) : a ∈ B ∨ a⁻¹ ∈ B := by
    change algebraMap L K a ∈ A ∨ algebraMap L K a⁻¹ ∈ A
    rw [map_inv₀]
    exact hA (algebraMap L K a)
  obtain ⟨η, rfl⟩ := h B hB
  clear h
  have hm : η ∈ Submodule.span B (Set.range (D k B)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem β hβ =>
    obtain ⟨b, rfl⟩ := hβ
    let c : A := ⟨algebraMap L K b.val, b.property⟩
    refine ⟨D k A c, ?_⟩
    rw [map_D, map_D, map_D]
    rfl
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add α β _ _ hα hβ =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hα hβ
  | smul b β _ hβ =>
    obtain ⟨γ, hγ⟩ := hβ
    let c : A := ⟨algebraMap L K b.val, b.property⟩
    refine ⟨c • γ, ?_⟩
    rw [(KaehlerDifferential.map k k A K).map_smul, (KaehlerDifferential.map k k B L).map_smul]
    change (algebraMap A K c) • KaehlerDifferential.map k k A K γ =
      KaehlerDifferential.map k k L K
        (algebraMap B L b • KaehlerDifferential.map k k B L β)
    rw [(KaehlerDifferential.map k k L K).map_smul, hγ]
    change (algebraMap L K (algebraMap B L b)) • _ = _
    exact IsScalarTower.algebraMap_smul K (algebraMap B L b) _

/-- A valuatively regular differential lifts to each discrete valuation ring
with the given field of fractions. -/
theorem ValuativelyRegular.dvr {ω : KaehlerDifferential k L} (h : ValuativelyRegular ω)
    (S : Subalgebra k L) [IsDiscreteValuationRing S] [IsFractionRing S L] :
    ω ∈ LinearMap.range (KaehlerDifferential.map k k S L) := by
  refine h S fun x ↦ ?_
  rcases ValuationRing.isInteger_or_isInteger S x with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact Or.inl (ha ▸ a.property)
  · exact Or.inr (ha ▸ a.property)

end KaehlerDifferential
