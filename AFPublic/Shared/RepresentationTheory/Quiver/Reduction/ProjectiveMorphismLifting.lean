/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.RepresentationEndAlgebra
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Hereditary
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub

/-!
# Actual morphism lifting from vanishing of the kernel Ext space

## Main declarations

* `kernelQuotientTargetEquiv`: the actual vertexwise first-isomorphism equivalences.
* `kernelQuotientTargetEquiv_comm`: these equivalences respect every quiver arrow.
* `homComp_surjective_of_ext_kernel`: lifting against a vertexwise epimorphism.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular-category
paragraph. The six-term Hom/Ext sequence supplies the lift; no categorical projectivity
or equivalence is assumed.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {a b p : Q → ℕ} (A : CoordRep k Q a) (B : CoordRep k Q b)
variable (f : homSpace A B) (hf : ∀ i, Function.Surjective (f.val i))

/-- The actual quotient by the kernel is the prescribed target, vertex by vertex. -/
def kernelQuotientTargetEquiv (i : Q) :
    ((Fin (a i) → k) ⧸ (Subrep.ker f).carrier i) ≃ₗ[k] (Fin (b i) → k) :=
  LinearMap.quotKerEquivOfSurjective (f.val i) (hf i)

@[simp] theorem kernelQuotientTargetEquiv_mk (i : Q) (x : Fin (a i) → k) :
    kernelQuotientTargetEquiv A B f hf i (((Subrep.ker f).carrier i).mkQ x) =
      f.val i x := rfl

/-- The first-isomorphism equivalences commute with every arrow, on the actual quotients. -/
theorem kernelQuotientTargetEquiv_comm (i j : Q) (c : i ⟶ j)
    (x : (Fin (a i) → k) ⧸ (Subrep.ker f).carrier i) :
    kernelQuotientTargetEquiv A B f hf j ((Subrep.ker f).quotient i j c x) =
      B i j c (kernelQuotientTargetEquiv A B f hf i x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective ((Subrep.ker f).carrier i) x
  change f.val j (A i j c x) = B i j c (f.val i x)
  exact (LinearMap.congr_fun ((mem_homSpace _ _ _).mp f.property i j c) x).symm

include hf in
/-- Vanishing of the ACTUAL kernel Ext space gives actual lifts of every representation map. -/
theorem homComp_surjective_of_ext_kernel [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (P : CoordRep k Q p) (hExt : Subsingleton (extSpace P (Subrep.ker f).restrict)) :
    Function.Surjective (fun r : homSpace P A ↦ homComp f r) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  let _ := hExt
  let s := kernelQuotientTargetEquiv A B f hf
  intro g
  let g' : homSpace P (Subrep.ker f).quotient :=
    ⟨fun i ↦ (s i).symm.toLinearMap.comp (g.val i), by
      rw [mem_homSpace]
      intro i j c
      refine LinearMap.ext fun x ↦ ?_
      apply (s j).injective
      change s j ((Subrep.ker f).quotient i j c ((s i).symm (g.val i x))) =
        s j ((s j).symm (g.val j (P i j c x)))
      rw [kernelQuotientTargetEquiv_comm, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun ((mem_homSpace _ _ _).mp g.property i j c) x⟩
  have he := (covariant_six_term_exact P (Subrep.ker f)).2.2.1
  obtain ⟨r, hr⟩ := (he g').mp (Subsingleton.elim _ 0)
  refine ⟨r, ?_⟩
  apply Subtype.ext
  funext i
  refine LinearMap.ext fun x ↦ ?_
  have h := congrArg (fun u ↦ s i (u.val i x)) hr
  change s i (((Subrep.ker f).carrier i).mkQ (r.val i x)) =
    s i ((s i).symm (g.val i x)) at h
  simpa only [s, kernelQuotientTargetEquiv_mk, LinearEquiv.apply_symm_apply, homComp_apply] using h

end Quiver.RepSpace.Reduction
