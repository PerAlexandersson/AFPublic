/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.AlgebraicBase
public import AFPublic.Shared.RingTheory.ConjugateCoefficients
import AFPublic.Shared.FieldTheory.Galois.OrbitSpan
import AFPublic.Shared.RingTheory.Kaehler.Conjugation
import Mathlib.Tactic

/-! # Independence of differential forms over an extension of constants -/

public section

variable {k C L M : Type} [Field k] [Field C] [Field L] [Field M]
  [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
  [IsScalarTower k C M] [IsScalarTower k L M] [Normal k C] [IsGalois L M]

/-- Over a relatively algebraically closed ground field, independent constants
remain independent over the function field. -/
theorem IsGalois.independent_constants (h : algebraicClosure k L = ⊥)
    {I : Type} {c : I → C} (hc : LinearIndependent k c) :
    LinearIndependent L (algebraMap C M ∘ c) := by
  classical
  by_contra hn
  obtain ⟨s, a, ha, i, hi, hne⟩ := not_linearIndependent_iff.mp hn
  have he : (∑ j : s, c j.val • algebraMap L M (a j.val)) = 0 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun j ↦ c j • algebraMap L M (a j))]
    simpa only [Function.comp_apply, Algebra.smul_def, mul_comm] using ha
  have hz : algebraMap L M (a i) ∈ (⊥ : Submodule C M) := by
    refine IsGalois.mem_of_conjugate_sums (M := M) h
      (hc.comp (fun j : s ↦ j.val) Subtype.val_injective) ⊥
      (fun j ↦ algebraMap L M (a j.val)) ?_ ⟨i, hi⟩
    intro σ
    rw [Submodule.mem_bot]
    simpa only [Function.comp_apply, Algebra.smul_def, IsGalois.restrict_constants_apply,
      map_sum, map_mul, AlgEquiv.commutes, map_zero] using congrArg σ he
  exact hne ((map_eq_zero _).mp ((Submodule.mem_bot C).mp hz))

/-- Independent functions stay independent after extending the constants. -/
theorem IsGalois.independent_functions (h : algebraicClosure k L = ⊥)
    {I : Type} {v : I → L} (hv : LinearIndependent k v) :
    LinearIndependent C (algebraMap L M ∘ v) := by
  have hi : LinearIndependent k (algebraMap L M ∘ v) :=
    hv.map' (IsScalarTower.toAlgHom k L M).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L M).injective)
  apply IsGalois.linearIndependent_of_invariant_relations _
    (IsGalois.fixed_constants (M := M) (C := C) h) hi
  rintro _ ⟨σ, rfl⟩ s a ha
  simpa only [map_sum, Function.comp_apply, Algebra.smul_def, map_mul,
    IsGalois.restrict_constants_apply, AlgEquiv.commutes, map_zero] using congrArg σ ha

/-- The pullbacks of independent forms over the original constants are independent
over the new constants, even for an infinite algebraic extension. -/
theorem KaehlerDifferential.independent_constant_extension [Algebra.IsSeparable k C]
    (h : algebraicClosure k L = ⊥) {I : Type} (v : I → KaehlerDifferential k L)
    (hv : LinearIndependent k v) : LinearIndependent C (map k C L M ∘ v) := by
  let b := Module.Free.chooseBasis L (KaehlerDifferential k L)
  have hf : Function.Injective (map k C L M) :=
    LinearMap.injective_of_linearIndependent b.span_eq
      ((linearIndependent_map_basis_algebraic (C := C) (M := M) b).restrict_scalars' (R := L))
  have hi := hv.map' ((map k C L M).restrictScalars k) (LinearMap.ker_eq_bot.mpr hf)
  apply IsGalois.linearIndependent_of_invariant_relations _
    (IsGalois.fixed_constants (M := M) (C := C) h) hi
  rintro _ ⟨σ, rfl⟩ s a ha
  obtain ⟨g, hg, gs, _⟩ := exists_conjugation (k := k) (C := C) σ
  simpa only [Function.comp_apply, LinearMap.restrictScalars_apply, map_sum, gs, hg,
    map_zero] using congrArg g ha
