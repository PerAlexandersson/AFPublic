/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ArrowFrameGauge
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftTwist
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! # The twisted action on a cleared lift -/

public section

noncomputable section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "PMat" => Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)
local notation "Gauge" => GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)

/-- The twist compensates for clearing the denominator on the chart. -/
@[expose] def twistMap (a : Q → ℕ) {b : Q → ℕ} (n : ℕ)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) :
    Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ) →ₗ[ℂ]
      Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ) where
  toFun V := χ_right a g ^ n • ((arrowFrameGauge a g).map (C (σ := RepVar b)) *
    V.map (polynomialGaugePullback b g) * (arrowFrameGauge a g⁻¹).map (C (σ := RepVar b)))
  map_add' V T := by rw [Matrix.map_add, Matrix.mul_add, Matrix.add_mul, smul_add]; exact map_add _
  map_smul' c V := by
    have hc : (c • V).map (polynomialGaugePullback b g) =
        c • V.map (polynomialGaugePullback b g) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, map_smul]
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply]

theorem eval_twistMap (n : ℕ) (g : Gauge) (V : PMat) (W : CoordRep ℂ Q b) :
    (twistMap a n g V).map (eval (arrowCoords b b ℂ W)) =
      χ_right a g ^ n • (arrowFrameGauge a g *
        V.map (eval (arrowCoords b b ℂ (g⁻¹ • W))) * arrowFrameGauge a g⁻¹) := by
  let ε := eval (arrowCoords b b ℂ W)
  have hc (M : Matrix (AIdx a b) (AIdx a b) ℂ) : (M.map (C (σ := RepVar b))).map ε = M :=
    Matrix.ext fun _ _ ↦ eval_C _
  have hv : (V.map (polynomialGaugePullback b g)).map ε =
      V.map (eval (arrowCoords b b ℂ (g⁻¹ • W))) := by
    ext i j
    simp only [Matrix.map_apply, ε, eval_polynomialGaugePullback, inverseGaugeCoords_apply]
  have hs (c : ℂ) (M : PMat) : (c • M).map ε = c • M.map ε := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, ε, ← aeval_eq_eval, map_smul]
  change (χ_right a g ^ n • (_ : PMat)).map ε = _
  rw [hs, Matrix.map_mul, Matrix.map_mul, hc, hc, hv]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
theorem liftMatrix_ext {V T : PMat}
    (h : ∀ W : CoordRep ℂ Q b, V.map (eval (arrowCoords b b ℂ W)) =
      T.map (eval (arrowCoords b b ℂ W))) : V = T := by
  refine Matrix.ext fun i j ↦ MvPolynomial.funext fun x ↦ ?_
  obtain ⟨W, rfl⟩ : ∃ W : CoordRep ℂ Q b, arrowCoords b b ℂ W = x :=
    (arrowCoords b b ℂ).surjective _
  exact congrArg (fun M ↦ M i j) (h W)

theorem eulerCharacter_mul (a : Q → ℕ) (g h : Gauge) :
    χ_right a (g * h) = χ_right a g * χ_right a h := by
  simp only [χ_right_eq_prod_zpow, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib,
    Units.val_mul]

/-- The linear representation on cleared numerators. -/
@[expose] def twistedAction (a b : Q → ℕ) (n : ℕ) :
    Representation ℂ (GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ))
      (Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) where
  toFun := twistMap a n
  map_one' := by
    classical
    refine LinearMap.ext fun V ↦ ?_
    apply liftMatrix_ext
    intro W
    rw [eval_twistMap]
    simp [χ_right_eq_prod_zpow]
  map_mul' g h := by
    refine LinearMap.ext fun V ↦ ?_
    apply liftMatrix_ext
    intro W
    rw [mul_apply_eq_comp, eval_twistMap, eval_twistMap, eval_twistMap, eulerCharacter_mul,
      mul_pow, mul_inv_rev, mul_smul, arrowFrameGauge_mul, arrowFrameGauge_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [smul_smul, Matrix.mul_assoc]

theorem isTwistedLift_of_fixed (τ : AIdx a b ≃ VIdx a b) {n : ℕ} {V : PMat}
    (h : ∀ g, twistedAction a b n g V = V) : IsTwistedLift τ n V := by
  classical
  intro g
  obtain ⟨P, hd, he, hL, hP⟩ := arrowFrameGauge_quadratic τ g
  refine ⟨_, P, hd, he, hL, hP, fun W ↦ ?_⟩
  have hc := eval_twistMap n g V (g • W)
  rw [show twistMap a n g V = V from h g, inv_smul_smul] at hc
  rw [hc, Matrix.smul_mul, Matrix.mul_assoc _ (arrowFrameGauge a g⁻¹),
    ← arrowFrameGauge_mul, inv_mul_cancel, arrowFrameGauge_one, Matrix.mul_one]

end Quiver.RepSpace
