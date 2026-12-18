/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.FiniteExtFamily
import Mathlib.Tactic

/-! # Multiplicity coordinates for the degree-one term of the new Hom complex -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction.FiniteExtFamily

variable {k R : Type} [Field k] [Quiver.{0} R]

open scoped Classical in
/-- The entire degree-one space is its scalar arrow coordinates at ordered pairs of copies. -/
def arrowMultiplicityEquiv (x y : R → ℕ) :
    ArrowMaps k R (fun i ↦ Fin (x i) → k) (fun i ↦ Fin (y i) → k) ≃ₗ[k]
      (∀ (p : Copy x) (q : Copy y), (p.1 ⟶ q.1) → k) where
  toFun η p q a := η p.1 q.1 a (Pi.single p.2 1) q.2
  invFun z i j a := Matrix.toLin' (fun r s ↦ z ⟨i, s⟩ ⟨j, r⟩ a)
  left_inv η := by
    funext i j a
    apply (Pi.basisFun k (Fin (x i))).ext
    intro s
    funext r
    simp [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  right_inv z := by
    funext p q a
    rcases p with ⟨i, s⟩
    rcases q with ⟨j, r⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Quiver.RepSpace.Reduction.FiniteExtFamily
