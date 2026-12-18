/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularAffineTransverse
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.AffineKernelCircleComparison
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.InjectiveStabilization
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularPathPresentation
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularSimpleDimensions

/-! # Circle preservation under the actual perpendicular simple-dimension map -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k] [Finite Q] [Quiver.{0} Q]
variable [∀ i j : Q, Finite (i ⟶ j)]
variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}

namespace PerpendicularBasicPresentation

variable (P : PerpendicularBasicPresentation E T)
variable (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧
  Subsingleton (extSpace E (T v).total)) {height : Q → ℕ} (hQ : IsAcyclicBy height)

/-- The actual simple-dimension map preserves circle coefficients for all balanced pairs.
Generic Hom vanishing is not required. -/
theorem affineExtFamily_circ (x y : P.Vertex → ℕ)
    (hxy : eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0) :
    circ k (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ y) = circ k x y := by
  classical
  have hi := P.simpleDimensionMapZ_euler_isometry hT hQ
    (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ))
  rw [P.simpleDimensionMap_map_nat, P.simpleDimensionMap_map_nat] at hi
  have hOld := hi.symm.trans hxy
  let τ := schofieldIndexOfEulerZero x y hxy
  let σ := schofieldIndexOfEulerZero (P.simpleDimensionMap hT hQ x)
    (P.simpleDimensionMap hT hQ y) hOld
  obtain ⟨u, hu⟩ := P.affineExtFamily_schofieldDet hT hQ x y τ σ
  have hS := sourceDeterminantalSpanningInput_of_acyclic hQ
    (fun a ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := k) a hQ)
  have hS' := sourceDeterminantalSpanningInput_of_acyclic (P.acyclicBy hT hQ)
    (fun a ↦ Spanning.determinantalSpanning_charZero_of_acyclic (k := k) a (P.acyclicBy hT hQ))
  exact circ_eq_of_kernel_comparison (P.affineExtFamily hT hQ x) (P.affineExtFamily hT hQ y)
    σ τ (hS _ _ σ) (hS' _ _ τ)
    (P.affineExtFamily_evaluation_injective hT hQ x _)
    (P.affineExtFamily_evaluation_injective hT hQ y _) u hu

/-- The independent natural dilations required by `PerpendicularLatticeData.circ_map`. -/
theorem simpleDimensionMap_circ_scaled (x y : P.Vertex → ℕ)
    (hxy : eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ)) = 0) (M N : ℕ) :
    circ k (M • x) (N • y) = circ k (P.simpleDimensionMap hT hQ (M • x))
      (P.simpleDimensionMap hT hQ (N • y)) := by
  apply (P.affineExtFamily_circ hT hQ (M • x) (N • y) ?_).symm
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  rw [eulerForm_mul_left, eulerForm_mul_right, hxy, mul_zero, mul_zero]

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
