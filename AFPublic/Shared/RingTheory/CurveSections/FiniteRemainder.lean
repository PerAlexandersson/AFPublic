/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # Finite remainders modulo a coordinate on an affine curve -/

public section

namespace ParameterCurve

open Polynomial

/-- The images of finitely many elements span the chart modulo the coordinate `t`. -/
theorem finite_remainder {K T : Type} [Field K] [Field T] [Algebra K T] (t : T)
    (U : Subalgebra K T) (ht : t ∈ U) (hf : U.FG)
    (hi : ∀ z ∈ U, IsIntegral (Algebra.adjoin K {t}) z) :
    ∃ s : Set T, s.Finite ∧ s ⊆ U ∧ ∀ z ∈ U,
      ∃ a ∈ U, ∃ b ∈ Submodule.span K s, z = t * a + b := by
  let R := Algebra.adjoin K ({t} : Set T)
  have hRU : R ≤ U := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  let : Algebra R U := (Subalgebra.inclusion hRU).toRingHom.toAlgebra
  let : IsScalarTower K R U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower R U T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsIntegral R U := ⟨fun z ↦
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R U T) Subtype.val_injective).mp
      (hi _ z.property)⟩
  let : Algebra.FiniteType K U := (Subalgebra.fg_iff_finiteType U).mp hf
  let : Algebra.FiniteType R U := Algebra.FiniteType.of_restrictScalars_finiteType K R U
  let : Module.Finite R U := Algebra.IsIntegral.finite
  obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := R) (M := U)
  let s : Set T := U.val '' (g : Set U)
  have hsplit (r : R) : ∃ c ∈ U, ∃ d : K, (r : T) = t * c + algebraMap K T d := by
    obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval K t r.property
    refine ⟨aeval t p.divX, hRU (Polynomial.aeval_mem_adjoin_singleton (p := p.divX) K t),
      p.coeff 0, ?_⟩
    have he := congrArg (aeval t : K[X] →ₐ[K] T) p.divX_mul_X_add
    rw [map_add, map_mul, aeval_X, aeval_C, mul_comm (aeval t p.divX) t, hp] at he
    exact he.symm
  have hrem (z : U) (hz : z ∈ Submodule.span R (g : Set U)) :
      ∃ a ∈ U, ∃ b ∈ Submodule.span K s, (z : T) = t * a + b := by
    induction hz using Submodule.span_induction with
    | mem z hz => exact ⟨0, U.zero_mem, z, Submodule.subset_span ⟨z, hz, rfl⟩, by simp⟩
    | zero => exact ⟨0, U.zero_mem, 0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hxb⟩ := hx
      obtain ⟨c, hc, d, hd, hyd⟩ := hy
      refine ⟨a + c, U.add_mem ha hc, b + d, Submodule.add_mem _ hb hd, ?_⟩
      change (x : T) + (y : T) = _
      rw [hxb, hyd]
      ring
    | smul r x _ hx =>
      obtain ⟨a, ha, b, hb, hxb⟩ := hx
      obtain ⟨c, hc, d, hrd⟩ := hsplit r
      refine ⟨c * (x : T) + algebraMap K T d * a,
        U.add_mem (U.mul_mem hc x.property) (U.mul_mem (U.algebraMap_mem d) ha),
        d • b, Submodule.smul_mem _ d hb, ?_⟩
      change (r : T) * (x : T) = _
      rw [hrd, Algebra.smul_def]
      linear_combination algebraMap K T d * hxb
  refine ⟨s, g.finite_toSet.image U.val, ?_, fun z hz ↦ hrem ⟨z, hz⟩ (by simp [hg])⟩
  rintro _ ⟨z, _, rfl⟩
  exact z.property

end ParameterCurve
