/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveSums
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic

/-!
# Scalar extension of the actual path-dual injectives

## Main declarations

* `scalarPathCoordinates`
* `scalarPathCoordinates_arrow`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct
open Reduction

variable {k Q I : Type} [Field k] [Quiver.{0} Q]
variable {R : Type*} [CommRing R] [Algebra k R]
variable (v : I → Q) [Finite I] [∀ x b, Finite (Path x (v b))]

/-- Scalar extension of an actual finite product of path-dual injectives. -/
def scalarPathCoordinates (x : Q) :
    (R ⊗[k] (∀ b, Path x (v b) → k)) ≃ₗ[R] (∀ b, Path x (v b) → R) := by
  classical
  let _ := Fintype.ofFinite I
  let _ : ∀ b, Fintype (Path x (v b)) := fun b ↦ Fintype.ofFinite _
  exact (TensorProduct.piRight k R R (fun b ↦ Path x (v b) → k)).trans
    (LinearEquiv.piCongrRight fun b ↦ TensorProduct.piScalarRight k R R (Path x (v b)))

/-- Characteristic formula of the scalar-extension coordinates. -/
theorem scalarPathCoordinates_tmul (x : Q) (r : R) (z : ∀ b, Path x (v b) → k)
    (b : I) (p : Path x (v b)) :
    scalarPathCoordinates v x (r ⊗ₜ[k] z) b p = r * algebraMap k R (z b p) := by
  classical
  simp [scalarPathCoordinates, Algebra.smul_def, mul_comm]

/-- In these coordinates the scalar-extended injective arrow still prepends the actual path. -/
theorem scalarPathCoordinates_arrow {x y : Q} (e : x ⟶ y)
    (z : R ⊗[k] (∀ b, Path x (v b) → k)) (b : I) (p : Path y (v b)) :
    scalarPathCoordinates v y ((pathInjectiveSum v x y e).baseChange R z) b p =
      scalarPathCoordinates v x z b (e.toPath.comp p) := by
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    rw [LinearMap.baseChange_tmul, scalarPathCoordinates_tmul, scalarPathCoordinates_tmul]
    rfl
  | add z t hz ht => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hz ht

end Quiver.RepSpace.Spanning
