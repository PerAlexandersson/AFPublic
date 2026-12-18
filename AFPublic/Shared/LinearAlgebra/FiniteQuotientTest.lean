/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Finite tests for membership in a submodule -/

public section

namespace Submodule

/-- On a finitely generated span, membership in a submodule is detected by finitely many
linear functionals that vanish on that submodule. -/
theorem finite_quotient_test {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (s : Set V) (hs : s.Finite) :
    ∃ (m : ℕ) (q : Fin m → V →ₗ[K] K), (∀ i, ∀ x ∈ U, q i x = 0) ∧
      ∀ x ∈ Submodule.span K s, (∀ i, q i x = 0) → x ∈ U := by
  let W : Submodule K (V ⧸ U) := span K (U.mkQ '' s)
  let : FiniteDimensional K W := FiniteDimensional.span_of_finite K (hs.image U.mkQ)
  let b := Module.finBasis K W
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  refine ⟨Module.finrank K W, fun i ↦ (b.coord i).comp (r.comp U.mkQ), ?_, ?_⟩
  · intro i x hx
    have hzero : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    simp only [LinearMap.comp_apply, hzero, map_zero]
  · intro x hx hq
    have hxW : U.mkQ x ∈ W := by
      change U.mkQ x ∈ span K (U.mkQ '' s)
      rw [← Submodule.map_span]
      exact ⟨x, hx, rfl⟩
    let y : W := ⟨U.mkQ x, hxW⟩
    have hry : r (U.mkQ x) = y := LinearMap.congr_fun hr y
    have hy : y = 0 := b.forall_coord_eq_zero_iff.mp fun i ↦ by
      rw [← hry]
      exact hq i
    exact (Submodule.Quotient.mk_eq_zero U).mp (congrArg Subtype.val hy)

end Submodule
