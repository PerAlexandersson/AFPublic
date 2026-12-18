/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.RegularClosed
public import AFPublic.Shared.RingTheory.ConjugateCoefficients
import Mathlib.Tactic

/-! # Conjugation of one-forms by automorphisms of the constants -/

public section

namespace KaehlerDifferential

open IntermediateField

/-- A commutative square of field maps induces a semilinear map on differentials. -/
private theorem exists_semilinear {k L C M : Type} [Field k] [Field L] [Field C] [Field M]
    [Algebra k L] [Algebra C M] (α : k →+* C) (β : L →+* M)
    (h : ∀ c, algebraMap C M (α c) = β (algebraMap k L c)) :
    ∃ f : KaehlerDifferential k L →ₛₗ[β] KaehlerDifferential C M,
      ∀ a, f (D k L a) = D C M (β a) := by
  let _ : Algebra k C := α.toAlgebra
  let _ : Algebra L M := β.toAlgebra
  let _ : Algebra k M := (β.comp (algebraMap k L)).toAlgebra
  let _ : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower k C M := IsScalarTower.of_algebraMap_eq fun x ↦ (h x).symm
  exact ⟨{ toFun := map k C L M
           map_add' := _root_.map_add _
           map_smul' := fun a η ↦ ((map k C L M).map_smul a η).trans
             (IsScalarTower.algebraMap_smul M a _).symm }, map_D k C L M⟩

variable {k C L M : Type} [Field k] [Field C] [Field L] [Field M]
  [Algebra k C] [Algebra k L] [Algebra k M] [Algebra C M] [Algebra L M]
  [IsScalarTower k C M] [IsScalarTower k L M] [Normal k C]

/-- Conjugate the coefficients of a form over a field with extended constants.
The map fixes all forms pulled back from the original field. -/
theorem exists_conjugation (σ : M ≃ₐ[L] M) :
    ∃ g : KaehlerDifferential C M →ₛₗ[σ.toRingEquiv.toRingHom] KaehlerDifferential C M,
      (∀ η, g (map k C L M η) = map k C L M η) ∧
      (∀ c : C, ∀ ξ, g (c • ξ) = restrictRestrictAlgEquivMapHom k C L M σ c • g ξ) ∧
      ∀ ω ∈ regularClosed C M, g ω ∈ regularClosed C M := by
  let τ := restrictRestrictAlgEquivMapHom k C L M σ
  obtain ⟨g, hg⟩ := exists_semilinear τ.toRingEquiv.toRingHom σ.toRingEquiv.toRingHom
    (IsGalois.restrict_constants_apply (k := k) (C := C) σ)
  have gs (x : M) (η) : g (x • η) = σ x • g η := g.map_smulₛₗ x η
  have gd (x : M) : g (D C M x) = D C M (σ x) := hg x
  refine ⟨g, fun η ↦ ?_, fun c ξ ↦ ?_, ?_⟩
  · have he : η ∈ Submodule.span L (Set.range (D k L)) := by
      rw [span_range_derivation]
      exact Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem ξ hξ =>
      obtain ⟨x, rfl⟩ := hξ
      rw [map_D, gd, AlgEquiv.commutes]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul M, gs, AlgEquiv.commutes, hx]
  · rw [← IsScalarTower.algebraMap_smul M c, gs, ← IsGalois.restrict_constants_apply (k := k),
      IsScalarTower.algebraMap_smul M]
  rintro ω ⟨hr, hc⟩
  refine ⟨fun V hv ↦ ?_, ?_⟩
  · let A : Subalgebra C M :=
      { V.toSubring.comap σ.toRingEquiv.toRingHom with
        algebraMap_mem' c := by
          change σ (algebraMap C M c) ∈ V
          rw [← IsGalois.restrict_constants_apply (k := k)]
          exact V.algebraMap_mem _ }
    have ha (x : M) : x ∈ A ∨ x⁻¹ ∈ A := by
      change σ x ∈ V ∨ σ x⁻¹ ∈ V
      rw [map_inv₀]
      exact hv _
    obtain ⟨η, rfl⟩ := hr A ha
    clear hr hc
    have he : η ∈ Submodule.span A (Set.range (D C A)) := by
      rw [span_range_derivation]
      exact Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem ξ hξ =>
      obtain ⟨x, rfl⟩ := hξ
      refine ⟨D C V ⟨σ x.val, x.property⟩, ?_⟩
      rw [map_D, map_D, gd]
      rfl
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      obtain ⟨ξ, hξ⟩ := hx
      refine ⟨(⟨σ a.val, a.property⟩ : V) • ξ, ?_⟩
      rw [map_smul, map_smul, hξ]
      exact (gs a.val _).symm
  · obtain ⟨n, u, v, rfl, ht⟩ := hc
    refine ⟨n, σ ∘ u, σ ∘ v, ?_, ?_⟩
    · simp only [map_sum, gs, gd, Function.comp_apply]
    have he := congrArg (TensorProduct.map g g) ht
    simpa only [map_sum, map_sub, TensorProduct.map_tmul, gd, Function.comp_apply, map_zero]
      using he

end KaehlerDifferential
