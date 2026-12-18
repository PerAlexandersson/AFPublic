/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerProfileCovers
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularEulerIsometry
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegree
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder

/-!
# Euler profile covers in the perpendicular category

For `models-proposition-1`, restriction along the affine Ext family transports
the cover of each dilated semi-invariant space in both orientations.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

attribute [local instance] Fintype.ofFinite

variable {k Q : Type} [Field k] [IsAlgClosed k] [CharZero k]
  [Finite Q] [Quiver.{0} Q] [∀ i j : Q, Finite (i ⟶ j)]

namespace PerpendicularBasicPresentation

variable {e : Q → ℕ} {E : CoordRep k Q e} {T : ∀ v, UniversalProjectiveExtension E v}
  (P : PerpendicularBasicPresentation E T)
  (hT : ∀ v, Subsingleton (homSpace E (T v).total) ∧ Subsingleton (extSpace E (T v).total))
  {height : Q → ℕ} (hQ : IsAcyclicBy height)

include hT hQ in
/-- The affine Ext family carries Euler profile covers to the perpendicular quiver. -/
theorem affineExtFamily_profileCovers {R : (ℕ → ℕ) → Prop} {m : ℕ}
    (h : EulerProfileCovers k Q R m) : EulerProfileCovers k P.Vertex R m := by
  intro x y hxy
  have hiso := P.simpleDimensionMapZ_euler_isometry hT hQ
    (fun v ↦ (x v : ℤ)) (fun v ↦ (y v : ℤ))
  rw [P.simpleDimensionMap_map_nat, P.simpleDimensionMap_map_nat] at hiso
  obtain ⟨hsource, htarget⟩ := h (P.simpleDimensionMap hT hQ x) (P.simpleDimensionMap hT hQ y)
    (hiso.symm.trans hxy)
  constructor
  · refine hsource.of_map (MvPolynomial.aeval (R := k) (P.affineExtFamily_polynomials hT hQ x))
      ?_ (fun n ↦ P.affineExtFamily_restriction_injective hT hQ x _)
    intro n
    have hz : eulerForm P.Vertex (fun v ↦ (x v : ℤ)) (fun v ↦ ((n • y) v : ℤ)) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      rw [eulerForm_mul_right, hxy, mul_zero]
    have hm := P.affineExtFamily_semiInvariants_map hT hQ x (n • y) hz
    rw [map_nsmul, eulerWeightRight_nsmul, eulerWeightRight_nsmul] at hm
    exact hm
  · refine htarget.of_map (MvPolynomial.aeval (R := k) (P.affineExtFamily_polynomials hT hQ y))
      ?_ (fun n ↦ P.affineExtFamily_restriction_injective hT hQ y _)
    intro n
    have hz : eulerForm P.Vertex (fun v ↦ ((n • x) v : ℤ)) (fun v ↦ (y v : ℤ)) = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      rw [eulerForm_mul_left, hxy, mul_zero]
    have hm := P.affineExtFamily_target_map hT hQ (n • x) y hz
    rw [map_nsmul, coordLeftEulerWeight_nsmul, coordLeftEulerWeight_nsmul] at hm
    have hw {I : Type} [Fintype I] [Quiver.{0} I] [∀ i j : I, Fintype (i ⟶ j)] (a : I → ℕ) :
        leftEulerWeight a = coordLeftEulerWeight a := by
      classical
      funext i
      exact (coordLeftEulerWeight_eq_eulerForm a i).symm
    rwa [hw, hw] at hm

end PerpendicularBasicPresentation

end Quiver.RepSpace.Reduction
