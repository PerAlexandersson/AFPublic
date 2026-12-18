/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ArrowFrameGauge
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-! # Polynomial pullback of a lift presentation -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open Classical in
/-- The forward square gauge factors undo polynomial inverse pullback on
the Schofield matrix and on the source extension block. -/
theorem lift_pull (τ : AIdx a b ≃ VIdx a b)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) :
    let L := (arrowFrameGauge a g).map (C (σ := RepVar b))
    let f := polynomialGaugePullback b g
    ∃ P : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ),
      IsUnit P.det ∧
      (∀ U : CoordRep ℂ Q a, rightSchofieldMatrix τ U =
        L * (rightSchofieldMatrix τ U).map f * P) ∧
      (∀ ξ : CoordRep ℂ Q a, sourceExtensionBlock τ ξ =
        L * (sourceExtensionBlock τ ξ).map f * P) ∧
      ∀ Y : CoordRep ℂ Q a,
        (rightSchofieldMatrix τ Y).det = χ_right a g • f (rightSchofieldMatrix τ Y).det := by
  intro L f
  obtain ⟨P₀, hdet, hg, _, _⟩ := arrowFrameGauge_quadratic τ g
  let c := C (R := ℂ) (σ := RepVar b)
  let P := P₀.map c
  have hP : P.det = c P₀.det := (c.map_det P₀).symm
  have hχ : χ_right a g ≠ 0 := by
    unfold χ_right
    exact Units.ne_zero _
  have hP₀ : P₀.det ≠ 0 := by
    exact fun he ↦ hχ (by rw [← hdet, he, mul_zero])
  have hPu : IsUnit P.det := by
    rw [hP]
    exact (isUnit_iff_ne_zero.mpr hP₀).map c
  have hM (U : CoordRep ℂ Q a) : rightSchofieldMatrix τ U =
      L * (rightSchofieldMatrix τ U).map f * P := by
    refine Matrix.ext fun i j ↦ MvPolynomial.funext fun x ↦ ?_
    obtain ⟨W, rfl⟩ : ∃ W : CoordRep ℂ Q b, arrowCoords b b ℂ W = x :=
      (arrowCoords b b ℂ).surjective x
    let ε := eval (arrowCoords b b ℂ W)
    let ε' := eval (arrowCoords b b ℂ (g⁻¹ • W))
    have hC (D : Matrix (AIdx a b) (AIdx a b) ℂ) : (D.map c).map ε = D :=
      Matrix.ext fun _ _ ↦ eval_C _
    have hf (D : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) :
        (D.map f).map ε = D.map ε' := by
      refine Matrix.ext fun r s ↦ ?_
      change eval (arrowCoords b b ℂ W) (polynomialGaugePullback b g (D r s)) =
        eval (arrowCoords b b ℂ (g⁻¹ • W)) (D r s)
      rw [eval_polynomialGaugePullback, inverseGaugeCoords_apply]
    have hL : L.map ε = arrowFrameGauge a g := hC _
    have hgW := hg U (g⁻¹ • W)
    rw [smul_inv_smul g W] at hgW
    change ((rightSchofieldMatrix τ U).map ε) i j =
      ((L * (rightSchofieldMatrix τ U).map f * P).map ε) i j
    rw [Matrix.map_mul, Matrix.map_mul, hL, hf, show P.map ε = P₀ from hC P₀]
    have hpoint : (rightSchofieldMatrix τ U).map ε =
        arrowFrameGauge a g * (rightSchofieldMatrix τ U).map ε' * P₀ := by
      rw [show (rightSchofieldMatrix τ U).map ε = _ from eval_rightSchofieldMatrix τ U W,
        show (rightSchofieldMatrix τ U).map ε' = _ from
          eval_rightSchofieldMatrix τ U (g⁻¹ • W)]
      exact hgW
    exact congrArg (fun D : Matrix (AIdx a b) (AIdx a b) ℂ ↦ D i j) hpoint
  refine ⟨P, hPu, hM, ?_, ?_⟩
  · intro ξ
    let D := (diffMatrix ξ (0 : CoordRep ℂ Q b)).submatrix id τ
    have hd : D = arrowFrameGauge a g * D * P₀ := by
      simpa only [smul_zero] using hg ξ 0
    have hf : (D.map c).map f = D.map c := by
      refine Matrix.ext fun i j ↦ ?_
      exact f.commutes (D i j)
    change D.map c = L * (D.map c).map f * P
    rw [hf]
    simpa only [Matrix.map_mul] using
      congrArg (fun M : Matrix (AIdx a b) (AIdx a b) ℂ ↦ M.map c) hd
  · intro Y
    have hL : L.det = c (arrowFrameGauge a g).det := (c.map_det _).symm
    have hF : ((rightSchofieldMatrix τ Y).map f).det = f (rightSchofieldMatrix τ Y).det :=
      (f.map_det _).symm
    have h := congrArg Matrix.det (hM Y)
    rw [Matrix.det_mul, Matrix.det_mul, hL, hP, hF, mul_right_comm,
      ← map_mul c, hdet] at h
    simpa only [smul_eq_C_mul] using h

end Quiver.RepSpace
