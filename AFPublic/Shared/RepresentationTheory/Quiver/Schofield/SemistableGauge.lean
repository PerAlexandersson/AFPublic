/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftBoundary
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ArrowFrameGauge
import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction

/-! # Gauge transport of local matrix lifts -/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem semistable_inverse_gauge {θ : Q → ℤ}
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) (W : CoordRep ℂ Q b)
    (hW : IsSemistable θ W) : IsSemistable θ (g⁻¹ • W) := by
  let t : homSpace (g⁻¹ • W) W := ⟨fun i ↦ (g i).toLinearMap, by
    rw [mem_homSpace]
    intro i j e
    refine LinearMap.ext fun x ↦ ?_
    change W i j e (g i x) = g j (g⁻¹ j (W i j e ((g⁻¹)⁻¹ i x)))
    rw [inv_inv]
    exact ((g j).apply_symm_apply _).symm⟩
  exact hW.of_injective t fun i ↦ (g i).injective

/-- Local divisibility is preserved by a gauge pullback with a compatible
left presentation map and a scalar change of the divisor. -/
theorem LocallyDivisibleLift.gauge {A V : PMat} {d : Poly}
    (hV : LocallyDivisibleLift a A V d)
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) (c : ℂ)
    (L R P : PMat) (d' : Poly)
    (hf : L * A.map (polynomialGaugePullback b g) = A * P)
    (hd : c • polynomialGaugePullback b g d = d') :
    LocallyDivisibleLift a A (c • (L * V.map (polynomialGaugePullback b g) * R)) d' := by
  let f := polynomialGaugePullback b g
  change L * A.map f = A * P at hf
  change c • f d = d' at hd
  intro W hW
  obtain ⟨u, hu, S, T, he⟩ := hV (g⁻¹ • W) (semistable_inverse_gauge g W hW)
  have hmap : f u • V.map f = A.map f * S.map f + f d • T.map f := by
    simpa only [Matrix.map_add f (map_add f), Matrix.map_mul,
      Matrix.map_smul' f _ _ (map_mul f)] using congrArg (fun M : PMat ↦ M.map f) he
  refine ⟨f u, ?_, c • (P * S.map f * R), L * T.map f * R, ?_⟩
  · simpa only [f, aeval_eq_eval, eval_polynomialGaugePullback, inverseGaugeCoords_apply] using hu
  · change f u • (c • (L * V.map f * R)) = _
    calc
      _ = c • (L * (f u • V.map f) * R) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
      _ = c • ((A * P) * S.map f * R + f d • (L * T.map f * R)) := by
        rw [hmap, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc L, hf, Matrix.mul_smul,
          Matrix.smul_mul]
      _ = _ := by
        rw [smul_add, Matrix.mul_smul, ← smul_assoc, hd]
        simp only [Matrix.mul_assoc]

end Quiver.RepSpace
