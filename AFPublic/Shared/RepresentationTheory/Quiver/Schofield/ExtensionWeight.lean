/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FlatRestriction
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.InteriorDeterminant
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TargetExtensionLine
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.GaugeBaseChange
import AFPublic.Shared.RingTheory.MvPolynomial.ScaleLineDegree

/-!
# The quotient weight bounds the extension degree

Scaling the quotient summand scales the extension arrows and gives the
quotient weight as the exponent in the semi-invariant character.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q k L : Type} [Field k] [Field L] {b c : Q → ℕ}

private def rightScaleGauge (u : Lˣ) :
    GaugeGroup L Q (fun i => Fin ((b + c) i) → L) :=
  fun i => ((coordinatePairEquiv (b i) (c i)).symm.trans
    ((LinearEquiv.refl L _).prodCongr (LinearEquiv.smulOfUnit u))).trans
      (coordinatePairEquiv (b i) (c i))

private theorem rightScaleGauge_apply (u : Lˣ) (i : Q)
    (x : Fin (b i) → L) (y : Fin (c i) → L) :
    rightScaleGauge (b := b) (c := c) u i (coordinatePairEquiv _ _ (x, y)) =
      coordinatePairEquiv _ _ (x, (u : L) • y) := by
  simp only [rightScaleGauge, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

private theorem rightScaleGauge_symm_apply (u : Lˣ) (i : Q)
    (x : Fin (b i) → L) (y : Fin (c i) → L) :
    (rightScaleGauge (b := b) (c := c) u i).symm (coordinatePairEquiv _ _ (x, y)) =
      coordinatePairEquiv _ _ (x, ((u⁻¹ : Lˣ) : L) • y) := by
  apply (rightScaleGauge (b := b) (c := c) u i).injective
  rw [LinearEquiv.apply_symm_apply, rightScaleGauge_apply, smul_smul]
  have hu : (u : L) * ((u⁻¹ : Lˣ) : L) = 1 := u.mul_inv
  rw [hu, one_smul]

private theorem det_rightScaleGauge (u : Lˣ) (i : Q) :
    LinearEquiv.det (rightScaleGauge (b := b) (c := c) u i) = u ^ c i := by
  rw [rightScaleGauge, LinearEquiv.det_conj]
  apply Units.ext
  rw [LinearEquiv.coe_det]
  have he : (((LinearEquiv.refl L (Fin (b i) → L)).prodCongr
      (LinearEquiv.smulOfUnit (M := Fin (c i) → L) u)).toLinearMap) =
      (LinearMap.id : (Fin (b i) → L) →ₗ[L] (Fin (b i) → L)).prodMap
        ((u : L) • (LinearMap.id : (Fin (c i) → L) →ₗ[L] (Fin (c i) → L))) := by
    ext x <;> rfl
  rw [he]
  simp [LinearMap.det_prodMap, LinearMap.det_smul]

variable [Quiver.{0} Q] in
private theorem inverseGaugeCoords_rightScaleGauge (u : Lˣ)
    (x : RepVar b → L) (y : RepVar c → L) (z : AIdx c b → L) :
    inverseGaugeCoords (b + c) (rightScaleGauge u)
      (arrowCoords (b + c) (b + c) L (extensionTarget x y z)) =
      arrowCoords (b + c) (b + c) L (extensionTarget x y ((u : L) • z)) := by
  rw [inverseGaugeCoords_apply]
  apply congrArg (arrowCoords (b + c) (b + c) L)
  funext i j e
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨⟨r, s⟩, rfl⟩ := (coordinatePairEquiv (k := L) (b i) (c i)).surjective w
  change (rightScaleGauge (b := b) (c := c) u j).symm
      (extensionTarget x y z i j e
        (rightScaleGauge (b := b) (c := c) u i (coordinatePairEquiv _ _ (r, s)))) =
    extensionTarget x y ((u : L) • z) i j e (coordinatePairEquiv _ _ (r, s))
  rw [rightScaleGauge_apply, extensionTarget_apply, rightScaleGauge_symm_apply,
    extensionTarget_apply, map_smul]
  have hu : ((u⁻¹ : Lˣ) : L) * (u : L) = 1 := u.inv_mul
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_smul, hu, one_smul]

variable [Fintype Q] {θ : Q → ℤ} in
private theorem weightCharacter_rightScaleGauge (u : Lˣ) :
    weightCharacter θ (rightScaleGauge (b := b) (c := c) u) = u ^ weight θ c := by
  have hi (i : Q) : LinearEquiv.det (rightScaleGauge (b := b) (c := c) u i) ^ θ i =
      u ^ (θ i * (c i : ℤ)) := by
    rw [det_rightScaleGauge, ← zpow_natCast, ← zpow_mul, mul_comm]
  simp only [weightCharacter, hi, weight]
  simpa only [zpowersHom_apply, toAdd_prod, toAdd_ofAdd] using
    (map_prod (zpowersHom Lˣ u) (fun i ↦ Multiplicative.ofAdd (θ i * (c i : ℤ)))
      Finset.univ).symm

variable [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k] {θ : Q → ℤ}

local notation "F" => ChartDiagonalField k b c

private theorem eval_chartExtensionRestriction_scale {f : MvPolynomial (RepVar (b + c)) k}
    (hf : f ∈ semiInvariants k (b + c) θ) (u : Fˣ) (z : AIdx c b → F) :
    eval ((u : F) • z) (chartExtensionRestriction k b c f) =
      (u : F) ^ weight θ c * eval z (chartExtensionRestriction k b c f) := by
  let x := diagonalSource k b c
  let y (i : RepVar c) := algebraMap (MvPolynomial (ChartDiagonalVar b c) k) F (X (.inr i))
  have heval (w : AIdx c b → F) : eval w (chartExtensionRestriction k b c f) =
      aeval (arrowCoords (b + c) (b + c) F (extensionTarget x y w)) f := by
    rw [eval_chartExtensionRestriction, extensionTarget, LinearEquiv.apply_symm_apply]
  have hsemi := Spanning.map_mem_semiInvariants (K := F) hf
  have he := congrArg (eval (arrowCoords (b + c) (b + c) F (extensionTarget x y z)))
    ((mem_semiInvariants _ _).mp hsemi (rightScaleGauge (b := b) (c := c) u))
  rw [eval_polynomialGaugePullback, inverseGaugeCoords_rightScaleGauge, smul_eq_C_mul,
    map_mul, eval_C, weightCharacter_rightScaleGauge, Units.val_zpow_eq_zpow_val] at he
  rw [heval, heval]
  simpa only [eval_map, ← aeval_def] using he

set_option maxHeartbeats 600000 in
-- Comparing the scalar actions unfolds the fraction field of the diagonal polynomial ring.
/-- A nonzero restriction to the extension chart has degree at least the quotient weight. -/
theorem weight_le_chartExtensionRestriction_totalDegree
    {f : MvPolynomial (RepVar (b + c)) k}
    (hf : f ∈ semiInvariants k (b + c) θ) (hne : chartExtensionRestriction k b c f ≠ 0) :
    weight θ c ≤ ((chartExtensionRestriction k b c f).totalDegree : ℤ) := by
  refine MvPolynomial.weight_le_totalDegree_of_scale (k := k) (L := F)
    (w := weight θ c) hne ?_
  intro t z
  let u : Fˣ := Units.map (algebraMap k F).toMonoidHom t
  have hu : (u : F) = algebraMap k F (t : k) := rfl
  simpa only [Pi.smul_def, smul_eq_mul, hu] using eval_chartExtensionRestriction_scale hf u z

end Quiver.RepSpace
