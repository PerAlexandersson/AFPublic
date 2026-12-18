/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineProjection

/-! # Evaluation of the enlarged curve chart in the base algebra -/

public section

namespace Derivation.LineFrame

/-- If the mark is defined on a constant chart, adding coefficients from
a base algebra makes every residue belong to the same base algebra. -/
theorem chart_residue {K F E : Type} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra F E] [Algebra K E] {P : Subring E} {ρ : P →+* F}
    {U : Subalgebra K E} (A : Subalgebra K F)
    (hf : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x)
    (hu : U.toSubring ≤ P) (hu' : ∀ y : P, (y : E) ∈ U → ∃ a : K, ρ y = algebraMap K F a) :
    chart A U.toSubring ≤ P ∧ ∀ z : P, (z : E) ∈ chart A U.toSubring → ρ z ∈ A := by
  let R := A.toSubring.comap ρ
  have he : chart A U.toSubring ≤ R.map P.subtype := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, ha, rfl⟩ | h)
    · obtain ⟨z, hz, he⟩ := hf a
      exact ⟨z, show ρ z ∈ A by rw [he]; exact ha, hz⟩
    · let z : P := ⟨_, hu h⟩
      obtain ⟨a, ha⟩ := hu' z h
      exact ⟨z, show ρ z ∈ A by rw [ha]; exact A.algebraMap_mem a, rfl⟩
  constructor
  · intro x hx
    obtain ⟨z, _, hz⟩ := he hx
    exact (show (z : E) = x from hz) ▸ z.property
  · intro z hz
    obtain ⟨x, hx, ex⟩ := he hz
    exact (show x = z from Subtype.ext ex) ▸ (show ρ x ∈ A from hx)

end Derivation.LineFrame
