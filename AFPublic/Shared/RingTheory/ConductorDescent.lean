/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.DisjointAutomorphism
public import AFPublic.Shared.FieldTheory.FixedScalars
public import AFPublic.Shared.FieldTheory.ScalarDescent
public import AFPublic.Shared.RingTheory.StableNormalization
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # A conductor element over the field of definition -/

public section

namespace Subalgebra

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F]
  [CharZero k] [IsAlgClosed K]

omit [CharZero k] in
theorem span_field_eq_adjoin (K : Type) [Field K] [Algebra K F] (L : IntermediateField k F) :
    Submodule.span K (L : Set F) = (Algebra.adjoin K (L : Set F)).toSubmodule := by
  rw [Algebra.adjoin_eq_span, show (L : Set F) = (L.toSubalgebra.toSubmonoid : Set F) from rfl,
    Submonoid.closure_eq]

/-- A nonzero conductor element exists already over the original function field.
Indeed the conductor is stable under every automorphism of the scalars. -/
theorem conductor_descent {L : IntermediateField k F} (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤) {X : Set F} (hx : X ⊆ L)
    (h : ∃ d : F, d ≠ 0 ∧ ∀ z : F, IsIntegral (Algebra.adjoin K X) z →
      d * z ∈ Algebra.adjoin K X) :
    ∃ d ∈ L, d ≠ 0 ∧ ∀ z : F, IsIntegral (Algebra.adjoin K X) z →
      d * z ∈ Algebra.adjoin K X := by
  let R := Algebra.adjoin K X
  let P : Submodule K F :=
    { carrier := {d | ∀ z : F, IsIntegral R z → d * z ∈ R}
      zero_mem' := fun z _ ↦ by rw [zero_mul]; exact R.zero_mem
      add_mem' := fun hu hv z hz ↦ by rw [add_mul]; exact R.add_mem (hu z hz) (hv z hz)
      smul_mem' := fun a _ hu z hz ↦ by rw [smul_mul_assoc]; exact R.smul_mem (hu z hz) a }
  have hp : P ≤ Submodule.span K (L : Set F) := by
    rw [span_field_eq_adjoin]
    intro x hxi
    have hr : x * 1 ∈ R := hxi 1 isIntegral_one
    rw [mul_one] at hr
    exact Algebra.adjoin_mono hx hr
  have he : P = Submodule.span K {x : F | x ∈ L ∧ x ∈ P} := by
    apply Submodule.scalar_descent (IsAlgClosed.fixed_scalars (k := k))
      L.toSubalgebra.toSubmodule P hp
    intro σ
    obtain ⟨τ, hτ, hL⟩ := hd.extend_automorphism ht σ
    refine ⟨τ, hτ, hL, ?_⟩
    have hr := stable_generators (X := X) σ τ hτ (fun z hz ↦ hL z (hx hz))
    have hi (a : K) : τ.symm (algebraMap K F a) = algebraMap K F (σ.symm a) := by
      apply τ.injective
      rw [τ.apply_symm_apply, hτ, σ.apply_symm_apply]
    have hs := stable_generators (X := X) σ.symm τ.symm hi (fun z hz ↦
      τ.injective (by rw [τ.apply_symm_apply, hL z (hx hz)]))
    intro d hd' z hz
    have hm := hr _ (hd' _ (stable_normalization R τ.symm hs z hz))
    rwa [map_mul, τ.apply_symm_apply] at hm
  obtain ⟨d, hn, hd'⟩ := h
  by_contra hn'
  have hz : P ≤ ⊥ := by
    rw [he]
    refine Submodule.span_le.mpr fun x hxi ↦ (Submodule.mem_bot K).mpr ?_
    exact Classical.byContradiction fun hnx ↦ hn' ⟨x, hxi.1, hnx, hxi.2⟩
  exact hn ((Submodule.mem_bot K).mp (hz (show d ∈ P from hd')))

end Subalgebra
