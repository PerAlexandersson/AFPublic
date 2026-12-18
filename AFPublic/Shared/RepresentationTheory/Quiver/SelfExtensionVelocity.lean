/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SchofieldDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability

/-! # Arrow velocities and self-extension classes -/

public section

namespace Quiver.RepSpace

variable {k Q : Type} [Field k] [Quiver.{0} Q] {s : Q → ℕ}

/-- An arrow-coordinate velocity defines a self-extension class modulo the
image of the Hom differential. -/
@[expose] noncomputable def extensionVelocity (A : CoordRep k Q s) :
    (RepVar s → k) →ₗ[k] extSpace A A :=
  (LinearMap.range (homDifferential A A)).mkQ.comp (arrowCoords s s k).symm.toLinearMap

/-- Every self-extension class is represented by an arrow-coordinate velocity. -/
theorem extensionVelocity_surjective (A : CoordRep k Q s) :
    Function.Surjective (extensionVelocity A) :=
  (LinearMap.range (homDifferential A A)).mkQ_surjective.comp
    (arrowCoords s s k).symm.surjective

/-- The nonzero identity endomorphism gives a lower bound on self-extensions
by the Euler identity. -/
theorem euler_le_selfExt [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (A : CoordRep k Q s) (hs : s ≠ 0) :
    (1 - eulerForm Q (fun i ↦ (s i : ℤ)) (fun i ↦ (s i : ℤ))).toNat ≤
      Module.finrank k (extSpace A A) := by
  have hh : 0 < Module.finrank k (homSpace A A) :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr
      ⟨Reduction.homSpaceId A, Reduction.homSpaceId_ne_zero_of_dimension_ne_zero A hs⟩
  have he := finrank_homSpace_sub_finrank_extSpace A A
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  apply Int.toNat_le.mpr
  lia

end Quiver.RepSpace
