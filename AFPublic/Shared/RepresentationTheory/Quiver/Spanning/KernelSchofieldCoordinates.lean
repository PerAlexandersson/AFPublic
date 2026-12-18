/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.InjectiveSurjectivity

/-!
# The actual kernel representation and its square Schofield differential

## Main declarations

* `kernelCoordinateRep`
* `kernelCoordinateInclusion_exact`
* `kernel_euler_eq_zero_of_hom_balance`
* `kernelSchofieldIndex`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {U W : Q → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {I : RepSpace k Q U} {J : RepSpace k Q W}

/-- The dimension of the actual kernel of the fixed injective map. -/
def kernelDimension (γ : homSpace I J) : Q → ℕ :=
  fun i ↦ Module.finrank k (LinearMap.ker (γ.val i))

variable [∀ i, FiniteDimensional k (U i)]

/-- Chosen coordinates on the actual kernel, rather than a representation of a guessed dimension. -/
def kernelCoordinateEquiv (γ : homSpace I J) (i : Q) :
    (Subrep.ker γ).carrier i ≃ₗ[k] (Fin (kernelDimension γ i) → k) :=
  LinearEquiv.ofFinrankEq _ _ (by exact (Module.finrank_fin_fun k).symm)

/-- The actual kernel representation in Schofield coordinates. -/
def kernelCoordinateRep (γ : homSpace I J) : CoordRep k Q (kernelDimension γ) :=
  transport (kernelCoordinateEquiv γ) (Subrep.ker γ).restrict

/-- The kernel coordinate inclusion is a morphism to the original injective. -/
def kernelCoordinateInclusion (γ : homSpace I J) : homSpace (kernelCoordinateRep γ) I :=
  ⟨fun i ↦ ((Subrep.ker γ).carrier i).subtype.comp (kernelCoordinateEquiv γ i).symm.toLinearMap,
    by
      rw [mem_homSpace]
      intro i j e
      refine LinearMap.ext fun x ↦ ?_
      simp [kernelCoordinateRep, transport, LinearMap.comp_apply, Subrep.restrict_apply]⟩

/-- The kernel inclusion has exactly the expected vertexwise image. -/
theorem kernelCoordinateInclusion_exact (γ : homSpace I J) (i : Q) :
    Function.Exact ((kernelCoordinateInclusion γ).val i) (γ.val i) := by
  intro x
  constructor
  · intro hx
    refine ⟨kernelCoordinateEquiv γ i ⟨x, hx⟩, ?_⟩
    change ((kernelCoordinateEquiv γ i).symm (kernelCoordinateEquiv γ i ⟨x, hx⟩)).val = x
    rw [LinearEquiv.symm_apply_apply]
  · rintro ⟨y, rfl⟩
    exact ((kernelCoordinateEquiv γ i).symm y).property

/-- The coordinate kernel inclusion is injective at every vertex. -/
theorem kernelCoordinateInclusion_injective (γ : homSpace I J) (i : Q) :
    Function.Injective ((kernelCoordinateInclusion γ).val i) :=
  Subtype.val_injective.comp (kernelCoordinateEquiv γ i).symm.injective

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (W i)]

omit [∀ i, FiniteDimensional k (W i)] in
/-- Exact vertex rows give the Euler identity for the actual kernel dimension. -/
theorem kernel_euler_eq_sub (a : Q → ℕ) (γ : homSpace I J)
    (hγ : ∀ i, Function.Surjective (γ.val i)) :
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (kernelDimension γ i : ℤ)) =
      eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (Module.finrank k (U i) : ℤ)) -
        eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (Module.finrank k (W i) : ℤ)) := by
  have hd (i : Q) : (kernelDimension γ i : ℤ) =
      Module.finrank k (U i) - Module.finrank k (W i) := by
    have h := LinearMap.finrank_range_add_finrank_ker (γ.val i)
    rw [LinearMap.range_eq_top.mpr (hγ i), finrank_top] at h
    dsimp only [kernelDimension]
    lia
  simp_rw [hd]
  simp only [eulerForm, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The two injective terms have equal Hom dimensions precisely when the kernel is Euler
orthogonal to the source. This yields a square Schofield differential for the actual kernel. -/
theorem kernel_euler_eq_zero_of_hom_balance {a : Q → ℕ} (A : CoordRep k Q a)
    (γ : homSpace I J) (hγ : ∀ i, Function.Surjective (γ.val i))
    (hI : Subsingleton (extSpace A I)) (hJ : Subsingleton (extSpace A J))
    (hHom : Module.finrank k (homSpace A I) = Module.finrank k (homSpace A J)) :
    eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (kernelDimension γ i : ℤ)) = 0 := by
  let := hI
  let := hJ
  rw [kernel_euler_eq_sub a γ hγ]
  have heI := finrank_homSpace_sub_finrank_extSpace A I
  have heJ := finrank_homSpace_sub_finrank_extSpace A J
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at heI heJ
  rw [← heI, ← heJ, hHom, sub_self]

/-- The actual square indexing attached to a balanced injective presentation. -/
def kernelSchofieldIndex {a : Q → ℕ} (A : CoordRep k Q a)
    (γ : homSpace I J) (hγ : ∀ i, Function.Surjective (γ.val i))
    (hI : Subsingleton (extSpace A I)) (hJ : Subsingleton (extSpace A J))
    (hHom : Module.finrank k (homSpace A I) = Module.finrank k (homSpace A J)) :
    AIdx a (kernelDimension γ) ≃ VIdx a (kernelDimension γ) :=
  schofieldIndexOfEulerZero a (kernelDimension γ)
    (kernel_euler_eq_zero_of_hom_balance A γ hγ hI hJ hHom)

end Quiver.RepSpace.Spanning
