/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.Tactic

/-! # Rank preservation under injective restrictions of both kernel spans -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {k X Y X' Y' : Type*} [Field k]

/-- Restriction of scalar functions is a linear map. -/
def kernelFunctionRestriction (g : Y' → Y) : (Y → k) →ₗ[k] (Y' → k) where
  toFun p y := p (g y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An injective restriction on a complete row span identifies it with the restricted row span. -/
def kernelRowRestrictionEquiv (c : X → Y → k) (g : Y' → Y)
    (hg : Function.Injective (fun r : rowSpan c ↦ fun y ↦ r.val (g y))) :
    rowSpan c ≃ₗ[k] rowSpan (fun x y ↦ c x (g y)) :=
  (LinearEquiv.ofInjective
    ((kernelFunctionRestriction g).domRestrict (rowSpan c)) hg).trans
      (LinearEquiv.ofEq _ _ (by
        rw [LinearMap.range_domRestrict, Submodule.map_span, ← Set.range_comp']
        rfl))

/-- The complete row and column restrictions preserve the scalar kernel rank. -/
theorem finrank_kernel_restriction (c : X → Y → k) (f : X' → X) (g : Y' → Y)
    [FiniteDimensional k (rowSpan c)]
    (hg : Function.Injective (fun r : rowSpan c ↦ fun y ↦ r.val (g y)))
    (hf : Function.Injective (fun r : columnSpan c ↦ fun x ↦ r.val (f x))) :
    Module.finrank k (rowSpan (fun x y ↦ c (f x) (g y))) =
      Module.finrank k (rowSpan c) := by
  let c₁ := fun x y ↦ c x (g y)
  let c₂ := fun x y ↦ c (f x) (g y)
  let e₁ := kernelRowRestrictionEquiv c g hg
  let : FiniteDimensional k (rowSpan c₁) := Module.Finite.equiv e₁
  let : FiniteDimensional k (columnSpan c₁) :=
    Module.Finite.of_injective (spanPairing (fun y x ↦ c₁ x y))
      (spanPairing_injective _)
  have hcol : columnSpan c₁ ≤ columnSpan c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (g y))
  have hf₁ : Function.Injective
      (fun r : columnSpan c₁ ↦ fun x ↦ r.val (f x)) := by
    intro r s hrs
    have h : (⟨r.val, hcol r.property⟩ : columnSpan c) = ⟨s.val, hcol s.property⟩ := hf hrs
    have he : r.val = s.val := congrArg (fun z : columnSpan c ↦ z.val) h
    exact Subtype.ext he
  let e₂ := kernelRowRestrictionEquiv (fun y x ↦ c₁ x y) f hf₁
  let : FiniteDimensional k (columnSpan c₂) := Module.Finite.equiv e₂
  let : FiniteDimensional k (rowSpan c₂) :=
    Module.Finite.of_injective (spanPairing c₂) (spanPairing_injective c₂)
  exact (finrank_span_range_eq_finrank_span_range_flip c₂).trans
    (e₂.finrank_eq.symm.trans
      ((finrank_span_range_eq_finrank_span_range_flip c₁).symm.trans e₁.finrank_eq.symm))

end Quiver.RepSpace.Reduction
