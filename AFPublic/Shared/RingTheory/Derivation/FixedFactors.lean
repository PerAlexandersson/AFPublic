/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Choose
import AFPublic.Shared.RingTheory.Kaehler.FiniteConstants

/-! # Finite constants controlling differential relations among fixed factors -/

public section

namespace KaehlerDifferential

/-- On the span of the differentials of finitely many factors, vanishing of the relative
differential forces vanishing under every derivation fixing a common finite set of constants. -/
theorem fixed_factors (K : Type) {E : Type} [Field K] [Field E] [Algebra K E]
    (S : Set E) (hs : S.Finite) :
    ∃ s : Set K, s.Finite ∧ ∀ (Y : Derivation ℤ E E),
      (∀ z ∈ s, Y (algebraMap K E z) = 0) →
      ∀ ω ∈ Submodule.span E (D ℤ E '' S), map ℤ K E E ω = 0 →
        Y.liftKaehlerDifferential ω = 0 := by
  let P := Submodule.span E (D ℤ E '' S)
  let V := P ⊓ LinearMap.ker (map ℤ K E E)
  let : FiniteDimensional E P := FiniteDimensional.span_of_finite E (hs.image (D ℤ E))
  let : FiniteDimensional E V := Submodule.finiteDimensional_of_le (show V ≤ P from inf_le_left)
  let b := Module.finBasis E V
  choose t ht htspan using fun i : Fin (Module.finrank E V) ↦
    finite_constants (K := K) (b i : KaehlerDifferential ℤ E)
      (LinearMap.mem_ker.mp (b i).property.2)
  refine ⟨⋃ i, t i, Set.finite_iUnion ht, ?_⟩
  intro Y hY ω hω hzero
  have hvan : Y.liftKaehlerDifferential.comp V.subtype = 0 := by
    apply b.ext
    intro i
    change Y.liftKaehlerDifferential (b i : KaehlerDifferential ℤ E) = 0
    have hle : Submodule.span E ((fun c : K ↦ D ℤ E (algebraMap K E c)) '' t i) ≤
        LinearMap.ker Y.liftKaehlerDifferential := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨c, hc, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact hY c (Set.mem_iUnion.mpr ⟨i, hc⟩)
    exact LinearMap.mem_ker.mp (hle (htspan i))
  exact LinearMap.congr_fun hvan (⟨ω, hω, LinearMap.mem_ker.mpr hzero⟩ : V)

end KaehlerDifferential
