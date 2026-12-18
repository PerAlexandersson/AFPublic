/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeConnectingCertificate
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDimensions
public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDerivativeSpan
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetExtensionLine
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
import Mathlib.Tactic

/-! # The injective case of the coefficient-three bound -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a c : Q.Vertex → ℕ}

local notation "F" => ChartDiagonalField ℂ a c
local notation "D" => MvPolynomial (ChartDiagonalVar a c) ℂ

set_option maxHeartbeats 600000 in
-- The line evaluation compares ring homomorphisms on three polynomial rings.
theorem eval_target_line (τ : AIdx a (a + c) ≃ VIdx a (a + c))
    (w : RepVar a → F) (z : AIdx c a → F) (t : F) :
    let d : CoordRep F Q.Vertex a := (arrowCoords a a F).symm w
    let x := diagonalSource ℂ a c
    let y : RepVar c → F := fun i => algebraMap D F (X (.inr i))
    Polynomial.eval t (Polynomial.map (eval z)
      (evalLeftLine x w (chartExtensionRestriction ℂ a c) (determinantPolynomial τ))) =
      schofieldDet τ (diagonalSubrep a c + t • d) (extensionTarget x y z) := by
  intro d x y
  let : Algebra ℤ F := Ring.toIntAlgebra F
  let ψ := chartExtensionRestriction ℂ a c
  let φ := ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval z))).comp
    ((evalLeftLine x w ψ).comp (MvPolynomial.map (Int.castRingHom ℂ)))
  have he : φ = (aeval (R := ℤ) (coords (diagonalSubrep a c + t • d)
      (extensionTarget x y z))).toRingHom := by
    apply ringHom_ext'
    · exact Subsingleton.elim _ _
    · rintro (i | j)
      · have hv : arrowCoords a a F (diagonalSubrep a c + t • d) = x + t • w := by
          change arrowCoords a a F ((arrowCoords a a F).symm x +
            t • (arrowCoords a a F).symm w) = _
          rw [map_add, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simpa [φ, evalLeftLine, coords, hv] using mul_comm (w i) t
      · simp [φ, evalLeftLine, coords, extensionTarget, ψ,
          eval_chartExtensionRestriction, x, y]
  rw [schofieldDet_eq_aeval]
  simpa only [φ, ψ, determinantPolynomial, RingHom.comp_apply, Polynomial.coe_evalRingHom,
    Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using!
    DFunLike.congr_fun he (schofieldDetPoly a (a + c) τ)

-- The coefficients are fractions over the full diagonal polynomial ring.
set_option synthInstance.maxHeartbeats 80000 in
-- The final span equality uses the extension and both diagonal representations.
set_option maxHeartbeats 800000 in
/-- The connecting matrix at arbitrary coefficient, assuming generic
Ext vanishing and dominance of the source unit system. -/
theorem connecting_certificate_of_dominant {k : ℕ}
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = k)
    (hExt : genericExt a c ℂ = 0) (hdom : SourceUnitDominant ⟨Q, a, a + c⟩) :
    Nonempty (AffineConnectingCertificate (Pair.sourceDegree ⟨Q, a, a + c⟩) k) := by
  classical
  let _ : Infinite F := Infinite.of_injective _ ((IsFractionRing.injective D F).comp
    (C_injective _ _))
  have hi := Reduction.exists_schofieldIndex_nsmul hp.1.1.1 1
  rw [one_smul] at hi
  obtain ⟨τ⟩ := hi
  obtain ⟨L, v, hv, hLv, hP, hg⟩ :=
    exists_target_derivative_range_of_dominant hp hk hExt hdom τ
  let A := diagonalSubrep a c
  let B := diagonalQuotient a c
  have hs : Function.Surjective (homDifferential A B) := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    have ht := diagonalQuotient_ext_zero_of_genericExt hExt
    rw [Module.finrank_zero_iff] at ht
    exact ht
  obtain ⟨hd, he⟩ := diagonal_connecting_dimensions_of_genericExt hp hExt
  let h := Module.finBasis F (homSpace A B)
  let e := Module.finBasisOfFinrankEq F (extSpace A A) he
  let P := fun w => (evalLeftLine (diagonalSource ℂ a c) w
    (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)).coeff 1
  obtain ⟨bZ, hbZ⟩ := range_schofield_extension τ (diagonalSource ℂ a c)
    (fun i => algebraMap D F (X (.inr i))) A B rfl rfl
    (Reduction.homSpaceId_ne_zero_of_dimension_ne_zero A hp.2.2.2.1.1)
    (diagonalSubrep_schur hp) hs h e P (by
      intro w z
      refine ⟨Polynomial.map (eval z) (evalLeftLine (diagonalSource ℂ a c) w
        (chartExtensionRestriction ℂ a c) (determinantPolynomial τ)), ?_,
        eval_target_line τ w z⟩
      rw [Polynomial.coeff_map])
  refine ⟨AffineConnectingCertificate.of_restriction_kernel F (AIdx c a) (hd.trans he)
    (targetConnectingMatrix A B h e bZ) ?_ L v hv hLv ?_ hg⟩
  · intro i j
    exact congrFun (congrFun (eval_zero_targetConnectingMatrix A B h e bZ) i) j
  · exact SetLike.coe_injective (hbZ.symm.trans hP)

/-- Under these two hypotheses the source degree is strictly below the
coefficient. No irreducibility hypothesis is needed. -/
theorem sourceDegree_le_of_dominant (hp : Pair.IsReduced ⟨Q, a, a + c⟩)
    (hExt : genericExt a c ℂ = 0) (hdom : SourceUnitDominant ⟨Q, a, a + c⟩) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ Pair.coeff ⟨Q, a, a + c⟩ - 1 := by
  obtain ⟨C⟩ := connecting_certificate_of_dominant hp rfl hExt hdom
  exact C.degree_le

/-- A reduced coefficient-three pair with smaller source admits a connecting
certificate using all extension coordinates. -/
theorem connecting_certificate_injective
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = 3) :
    Nonempty (AffineConnectingCertificate (Pair.sourceDegree ⟨Q, a, a + c⟩) 3) :=
  connecting_certificate_of_dominant hp hk (genericExt_eq_zero_of_reduced_injective hp hk.le)
    (sourceUnitDominant_three _ hp hk)

/-- The smaller source has self-Euler degree at most two at coefficient three. -/
theorem sourceDegree_le_two_of_reduced_injective
    (hp : Pair.IsReduced ⟨Q, a, a + c⟩) (hk : Pair.coeff ⟨Q, a, a + c⟩ = 3) :
    Pair.sourceDegree ⟨Q, a, a + c⟩ ≤ 2 := by
  obtain ⟨C⟩ := connecting_certificate_injective hp hk
  exact C.degree_le

end StretchedLRFiniteness.Skeleton
