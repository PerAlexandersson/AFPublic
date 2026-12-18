/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftAffine
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.TwistedFixed
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SemistableGauge
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftPull
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Removing the equivariance hypothesis on a cleared lift -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

open Classical in
private theorem cleared_change (A J V L R P : PMat) (d : Poly) (c : ℂ)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) (hV : IsClearedLift a A J V d)
    (hRL : R * L = 1) (hP : IsUnit P.det)
    (hA : A = L * A.map (polynomialGaugePullback b g) * P)
    (hJ : J = L * J.map (polynomialGaugePullback b g) * P)
    (hd : c • polynomialGaugePullback b g d = d) :
    IsClearedLift a A J (c • (L * V.map (polynomialGaugePullback b g) * R)) d := by
  let f := polynomialGaugePullback b g
  have hf : L * A.map f = A * P⁻¹ := by
    conv_rhs => rw [hA, Matrix.mul_nonsing_inv_cancel_right _ _ hP]
  refine ⟨hV.1.gauge g c L R P⁻¹ d hf hd, ?_⟩
  obtain ⟨W, hW⟩ := hV.2
  have hm : f d • J.map f + V.map f * A.map f = A.map f * W.map f := by
    simpa only [Matrix.map_add f (map_add f), Matrix.map_mul,
      Matrix.map_smul' f _ _ (map_mul f)]
      using congrArg (fun M : PMat ↦ M.map f) hW
  have hR : R * A = A.map f * P := by
    conv_lhs => rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
  refine ⟨c • (P⁻¹ * W.map f * P), ?_⟩
  have hJ' : d • J = c • (L * (f d • J.map f) * P) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_assoc, hd, ← hJ]
  calc
    _ = c • (L * (f d • J.map f + V.map f * A.map f) * P) := by
      rw [hJ', Matrix.smul_mul, Matrix.mul_assoc _ R, hR, Matrix.mul_add, Matrix.add_mul,
        smul_add]
      simp only [Matrix.mul_assoc, f]
    _ = _ := by
      rw [hm, ← Matrix.mul_assoc L, hf, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]

open Classical in
theorem IsClearedLift.translate (τ : AIdx a b ≃ VIdx a b) (U Y ξ : CoordRep ℂ Q a)
    {V : PMat} {n : ℕ}
    (hV : IsClearedLift a (rightSchofieldMatrix τ U) (sourceExtensionBlock τ ξ) V
      ((rightSchofieldMatrix τ Y).det ^ n))
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) :
    IsClearedLift a (rightSchofieldMatrix τ U) (sourceExtensionBlock τ ξ)
      (twistedAction a b n g V) ((rightSchofieldMatrix τ Y).det ^ n) := by
  obtain ⟨P, hP, hA, hJ, hd⟩ := lift_pull τ g
  apply cleared_change _ _ _ ((arrowFrameGauge a g).map C)
    ((arrowFrameGauge a g⁻¹).map C) P _ (χ_right a g ^ n) g hV _ hP (hA U) (hJ ξ)
  · rw [map_pow, ← smul_pow, ← hd Y]
  · rw [← Matrix.map_mul, ← arrowFrameGauge_mul, inv_mul_cancel, arrowFrameGauge_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)

open Classical in
/-- Every cleared splitting regular on the full semistable locus admits an
equivariant numerator for the very same denominator. -/
theorem IsClearedLift.exists_twisted (τ : AIdx a b ≃ VIdx a b) (U Y ξ : CoordRep ℂ Q a)
    {V : PMat} {n : ℕ}
    (hV : IsClearedLift a (rightSchofieldMatrix τ U) (sourceExtensionBlock τ ξ) V
      ((rightSchofieldMatrix τ Y).det ^ n)) :
    ∃ Z : PMat, IsTwistedLift τ n Z ∧ IsClearedLift a (rightSchofieldMatrix τ U)
      (sourceExtensionBlock τ ξ) Z ((rightSchofieldMatrix τ Y).det ^ n) := by
  obtain ⟨Z, hz, he⟩ := exists_twistedLift_sub_mem τ n V
  exact ⟨Z, hz, hV.of_sub_mem_span _ (hV.translate τ U Y ξ) he⟩

end Quiver.RepSpace
