/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Tactic

/-!
# Polynomial cokernel comparison for an injective presentation

## Main declarations

* `differentialKernelMap`
* `injectiveCokernelComparison`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {R B₀ I₀ J₀ B₁ I₁ J₁ : Type*} [CommRing R]
  [AddCommGroup B₀] [Module R B₀] [AddCommGroup I₀] [Module R I₀]
  [AddCommGroup J₀] [Module R J₀] [AddCommGroup B₁] [Module R B₁]
  [AddCommGroup I₁] [Module R I₁] [AddCommGroup J₁] [Module R J₁]

/-- The map on kernels in a commutative square of differentials. -/
def differentialKernelMap (d₀ : I₀ →ₗ[R] I₁) (d₁ : J₀ →ₗ[R] J₁)
    (g₀ : I₀ →ₗ[R] J₀) (g₁ : I₁ →ₗ[R] J₁)
    (hg : g₁.comp d₀ = d₁.comp g₀) : LinearMap.ker d₀ →ₗ[R] LinearMap.ker d₁ :=
  { toFun := fun x ↦ ⟨g₀ x, by
      change d₁ (g₀ x) = 0
      rw [← LinearMap.comp_apply, ← hg, LinearMap.comp_apply, x.property, map_zero]⟩
    map_add' := fun x y ↦ Subtype.ext (map_add g₀ x.val y.val)
    map_smul' := fun r x ↦ Subtype.ext (map_smul g₀ r x.val) }

/-- Polynomial snake-lemma comparison. The middle differential is surjective, so the
cokernel of the map on kernels is the cokernel of the left differential.
This works over a commutative ring; no pointwise specialization is involved. -/
def injectiveCokernelComparison
    (dB : B₀ →ₗ[R] B₁) (d₀ : I₀ →ₗ[R] I₁) (d₁ : J₀ →ₗ[R] J₁)
    (i₀ : B₀ →ₗ[R] I₀) (g₀ : I₀ →ₗ[R] J₀) (h₀ : Function.Exact i₀ g₀)
    (i₁ : B₁ →ₗ[R] I₁) (g₁ : I₁ →ₗ[R] J₁) (h₁ : Function.Exact i₁ g₁)
    (hi : i₁.comp dB = d₀.comp i₀) (hg : g₁.comp d₀ = d₁.comp g₀)
    (hg₀ : Function.Surjective g₀) (hi₁ : Function.Injective i₁)
    (hd₀ : Function.Surjective d₀) :
    (LinearMap.ker d₁ ⧸ LinearMap.range (differentialKernelMap d₀ d₁ g₀ g₁ hg)) ≃ₗ[R]
      (B₁ ⧸ LinearMap.range dB) := by
  let δ := SnakeLemma.δ' dB d₀ d₁ i₀ g₀ h₀ i₁ g₁ h₁ hi hg
    (LinearMap.ker d₁).subtype (LinearMap.exact_subtype_ker_map d₁)
    (LinearMap.range dB).mkQ (LinearMap.exact_map_mkQ_range dB) hg₀ hi₁
  have he : Function.Exact (differentialKernelMap d₀ d₁ g₀ g₁ hg) δ :=
    SnakeLemma.exact_δ'_right dB d₀ d₁ i₀ g₀ h₀ i₁ g₁ h₁ hi hg
      (LinearMap.ker d₀).subtype (LinearMap.exact_subtype_ker_map d₀)
      (LinearMap.ker d₁).subtype (LinearMap.exact_subtype_ker_map d₁)
      (LinearMap.range dB).mkQ (LinearMap.exact_map_mkQ_range dB) hg₀ hi₁
      (differentialKernelMap d₀ d₁ g₀ g₁ hg) rfl Subtype.val_injective
  have hz : (0 : (B₁ ⧸ LinearMap.range dB) →ₗ[R]
      (I₁ ⧸ LinearMap.range d₀)).comp (LinearMap.range dB).mkQ =
        (LinearMap.range d₀).mkQ.comp i₁ := by
    ext x
    symm
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact hd₀ (i₁ x)
  have he' : Function.Exact δ (0 : (B₁ ⧸ LinearMap.range dB) →ₗ[R]
      (I₁ ⧸ LinearMap.range d₀)) :=
    SnakeLemma.exact_δ'_left dB d₀ d₁ i₀ g₀ h₀ i₁ g₁ h₁ hi hg
      (LinearMap.ker d₁).subtype (LinearMap.exact_subtype_ker_map d₁)
      (LinearMap.range dB).mkQ (LinearMap.exact_map_mkQ_range dB)
      (LinearMap.range d₀).mkQ (LinearMap.exact_map_mkQ_range d₀) hg₀ hi₁
      0 hz (Submodule.mkQ_surjective _)
  exact he.linearEquivOfSurjective ((LinearMap.exact_zero_iff_surjective _ δ).mp he')

end Quiver.RepSpace.Spanning
