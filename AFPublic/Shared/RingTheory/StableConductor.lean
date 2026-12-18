/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic

/-!
# Derivations at a stable conductor ideal

An ideal which the integral closure carries into itself tests
integrality by the determinant trick. Consequently any derivation of
the fraction field preserving that ideal also preserves the closure.
-/

public section

namespace Derivation

/-- At the nodes of `local-lemma-4` we use the maximal ideal as `I`. -/
theorem integral_of_stable_conductor {R F : Type} [CommRing R] [IsNoetherianRing R]
    [Field F] [Algebra R F] (δ : Derivation ℤ F F) (I : Ideal R)
    (hne : ∃ a ∈ I, algebraMap R F a ≠ 0)
    (hc : ∀ z : F, IsIntegral R z → ∀ a ∈ I, ∃ b ∈ I, algebraMap R F b = z * algebraMap R F a)
    (hd : ∀ a ∈ I, ∃ b ∈ I, algebraMap R F b = δ (algebraMap R F a))
    {z : F} (hz : IsIntegral R z) : IsIntegral R (δ z) := by
  let f := Algebra.linearMap R F
  have hn : Submodule.map f I ≠ (⊥ : Submodule R F) := by
    obtain ⟨a, ha, h⟩ := hne
    intro he
    have hm : f a ∈ Submodule.map f I := ⟨a, ha, rfl⟩
    rw [he] at hm
    exact h hm
  apply isIntegral_of_smul_mem_submodule (Submodule.map f I) hn
    (Submodule.FG.map f I.fg_of_isNoetherianRing)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, he⟩ := hc z hz a ha
  obtain ⟨u, hu, hu'⟩ := hd b hb
  obtain ⟨v, hv, hv'⟩ := hd a ha
  obtain ⟨w, hw, hw'⟩ := hc z hz v hv
  refine ⟨u - w, I.sub_mem hu hw, ?_⟩
  change algebraMap R F (u - w) = δ z * algebraMap R F a
  rw [map_sub, hu', he, leibniz, hw', hv', smul_eq_mul, smul_eq_mul]
  ring

end Derivation
