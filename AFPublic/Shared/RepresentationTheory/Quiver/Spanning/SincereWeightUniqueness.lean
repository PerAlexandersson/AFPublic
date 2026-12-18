/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import all AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Tactic

/-!
# Uniqueness of the weight of a nonzero sincere semi-invariant

## Main declarations

* `semiInvariant_weight_unique_of_sincere`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

variable {k Q : Type*} [Field k] [Infinite k] [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a : Q → ℕ} {θ η : Q → ℤ} {P : MvPolynomial (RepVar a) k}

/-- A nonzero polynomial has a unique character as a semi-invariant on sincere dimensions.
The proof reuses the elementary single-coordinate diagonal gauge and polynomial-power
argument from `SemiInvariant/WeightSpaces.lean`; no spanning theorem is used. -/
theorem semiInvariant_weight_unique_of_sincere (ha : ∀ i, 0 < a i) (hP : P ≠ 0)
    (hθ : P ∈ semiInvariants k a θ) (hη : P ∈ semiInvariants k a η) : θ = η := by
  classical
  have hχ (g : GaugeGroup k Q (fun i ↦ Fin (a i) → k)) :
      weightCharacter θ g = weightCharacter η g := by
    apply Units.ext
    apply MvPolynomial.C_injective
    apply mul_right_cancel₀ hP
    exact (by simpa only [MvPolynomial.smul_eq_C_mul] using (hθ g).symm.trans (hη g))
  funext i
  have he : θ i - η i = 0 := by
    apply Quiver.RepSpace.eq_zero_of_forall_units_zpow_eq_one (k := k)
    intro u
    let j : Fin (a i) := ⟨0, ha i⟩
    let g : GaugeGroup k Q (fun r ↦ Fin (a r) → k) :=
      Function.update 1 i (Quiver.RepSpace.coordinateScale j u)
    have hd (r : Q) : LinearEquiv.det (g r) = if r = i then u else 1 := by
      by_cases hr : r = i
      · subst r
        simp [g, Quiver.RepSpace.det_coordinateScale]
      · simp [g, hr]
    have hu := hχ g
    simp only [weightCharacter] at hu
    simp_rw [hd] at hu
    have hu' : u ^ θ i = u ^ η i := by simpa using hu
    rw [zpow_sub, hu', mul_inv_cancel]
  exact sub_eq_zero.mp he

end Quiver.RepSpace.Spanning
