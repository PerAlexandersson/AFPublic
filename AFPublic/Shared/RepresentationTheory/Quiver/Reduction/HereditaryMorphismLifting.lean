/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import AFPublic.Shared.RepresentationTheory.Quiver.HomologicalCores
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary

/-!
# Morphism lifting on actual vector spaces

## Main declarations

* `homComp_surjective_of_kernel_ext`: lifting without chosen finite coordinates.
* `ext_subsingleton_of_vertex_retract`: Ext vanishing passes to actual vertexwise retracts.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular category;
the hereditary six-term sequence. These statements also apply to actual image subspaces.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {V W X : Q → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
variable (A : RepSpace k Q V) (B : RepSpace k Q W) (C : RepSpace k Q X)

/-- Actual lifts against a vertexwise epimorphism, also for subspace representations. -/
theorem homComp_surjective_of_kernel_ext (f : homSpace A B)
    (hf : ∀ i, Function.Surjective (f.val i))
    (hExt : Subsingleton (extSpace C (Subrep.ker f).restrict)) :
    Function.Surjective (fun r : homSpace C A ↦ homComp f r) := by
  let s (i : Q) : (V i ⧸ (Subrep.ker f).carrier i) ≃ₗ[k] W i :=
    LinearMap.quotKerEquivOfSurjective (f.val i) (hf i)
  have hs (i j : Q) (c : i ⟶ j) (x : V i ⧸ (Subrep.ker f).carrier i) :
      s j ((Subrep.ker f).quotient i j c x) = B i j c (s i x) := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective ((Subrep.ker f).carrier i) x
    exact (LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j c) x).symm
  let := hExt
  intro g
  let g' : homSpace C (Subrep.ker f).quotient :=
    ⟨fun i ↦ (s i).symm.toLinearMap.comp (g.val i), by
      rw [mem_homSpace]
      intro i j c
      refine LinearMap.ext fun x ↦ (s j).injective ?_
      change s j ((Subrep.ker f).quotient i j c ((s i).symm (g.val i x))) =
        s j ((s j).symm (g.val j (C i j c x)))
      rw [hs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun ((mem_homSpace _ _ _).mp g.property i j c) x⟩
  obtain ⟨r, hr⟩ := ((covariant_six_term_exact C (Subrep.ker f)).2.2.1 g').mp
    (Subsingleton.elim _ 0)
  refine ⟨r, Subtype.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)⟩
  have h := congrArg (fun u ↦ s i (u.val i x)) hr
  change f.val i (r.val i x) = s i ((s i).symm (g.val i x)) at h
  simpa only [LinearEquiv.apply_symm_apply, homComp_apply] using h

/-- Actual Ext vanishing passes to a retract without any finite-coordinate assumption. -/
theorem ext_subsingleton_of_vertex_retract (i : homSpace A B) (p : homSpace B A)
    (hpi : ∀ v x, p.val v (i.val v x) = x) (hB : Subsingleton (extSpace B C)) :
    Subsingleton (extSpace A C) := by
  have hleft : Function.LeftInverse (extPullback i C) (extPullback p C) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      change extPullback i C (extPullback p C
        ((LinearMap.range (homDifferential A C)).mkQ z)) = _
      rw [extPullback_mk, extPullback_mk]
      refine congrArg (LinearMap.range (homDifferential A C)).mkQ
        (funext fun u ↦ funext fun v ↦ funext fun r ↦ LinearMap.ext fun y ↦ ?_)
      exact congrArg (z u v r) (hpi u y)
  let := hB
  exact hleft.injective.subsingleton

end Quiver.RepSpace.Reduction
