/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.Data.Set.Finite.Range
import TauCeti.RingTheory.Kaehler.BaseChange

/-! # Finite generation of an absolute form by constant differentials -/

public section

namespace KaehlerDifferential

/-- An absolute differential whose relative image vanishes is spanned by the differentials
of finitely many constants. -/
theorem finite_constants {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (ω : KaehlerDifferential ℤ A) (h : map ℤ K A A ω = 0) :
    ∃ s : Set K, s.Finite ∧
      ω ∈ Submodule.span A ((fun x : K ↦ D ℤ A (algebraMap K A x)) '' s) := by
  let d (x : K) := D ℤ A (algebraMap K A x)
  have he : map ℤ ℤ K A '' Set.range (D ℤ K) = d '' Set.univ := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, Set.mem_univ _, (map_D ℤ ℤ K A a).symm⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨D ℤ K a, ⟨a, rfl⟩, map_D ℤ ℤ K A a⟩
  have hspan : ω ∈ Submodule.span A (d '' Set.univ) := by
    have hk : ω ∈ LinearMap.ker (map ℤ K A A) := LinearMap.mem_ker.mpr h
    rw [← range_mapBaseChange,
      TauCeti.range_mapBaseChange_eq_span_image ℤ K A (span_range_derivation ℤ K), he] at hk
    exact hk
  obtain ⟨u, hu, hω⟩ := Submodule.mem_span_finite_of_mem_span hspan
  obtain ⟨s, -, hs, hs'⟩ := u.finite_toSet.exists_subset_finite_image_eq hu
  refine ⟨s, hs, ?_⟩
  change ω ∈ Submodule.span A (d '' s)
  rwa [hs']

end KaehlerDifferential
