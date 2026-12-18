/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.SetTheory.Cardinal.Basic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.CountableAvoidance

/-! # Independent complex points over countable fields -/

public section

namespace ParameterCurve

open MvPolynomial

/-- A countable field of coefficients admits algebraically independent complex tuples
of every finite size. -/
theorem independent_points (k : Type) [Field k] [Countable k] [Algebra k ℂ]
    (I : Type) [Finite I] : ∃ x : I → ℂ, AlgebraicIndependent k x := by
  let : Countable (MvPolynomial I k) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  let J := {p : MvPolynomial I k // p ≠ 0}
  let F (p : J) : MvPolynomial I ℂ := MvPolynomial.map (algebraMap k ℂ) p.val
  have hF (p : J) : F p ≠ 0 := by
    intro h
    apply p.property
    apply MvPolynomial.map_injective (algebraMap k ℂ) (algebraMap k ℂ).injective
    change MvPolynomial.map (algebraMap k ℂ) p.val = 0 at h
    simpa only [map_zero] using h
  have hg : Generically ℂ fun _ : I → ℂ ↦ True := Generically.of_forall fun _ ↦ trivial
  obtain ⟨x, _, hx⟩ := hg.exists_avoiding_countably_many F hF
  refine ⟨x, algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  by_contra hn
  apply hx ⟨p, hn⟩
  change eval x (MvPolynomial.map (algebraMap k ℂ) p) = 0
  rwa [eval_map, ← aeval_def]

end ParameterCurve
