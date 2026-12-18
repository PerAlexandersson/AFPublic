/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
public import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.Tactic

/-! # Diagonal changes of bases in the actual inverse gauge convention -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace

variable {K Q : Type*} [Field K] [Quiver Q] {d : Q → ℕ}

/-- Independently scale each coordinate at every vertex. -/
def coordinateDiagonalGauge (u : ∀ v, Fin (d v) → Kˣ) :
    GaugeGroup K Q (fun v ↦ Fin (d v) → K) :=
  fun v ↦
    { toFun := fun x j ↦ (u v j : K) * x j
      invFun := fun x j ↦ (u v j : K)⁻¹ * x j
      left_inv := by intro x; funext j; simp
      right_inv := by intro x; funext j; simp
      map_add' := by intro x y; funext j; simp [mul_add]
      map_smul' := by intro c x; funext j; simp [smul_eq_mul, mul_left_comm] }

/-- The inverse gauge scales an arrow entry by its tail unit divided by its head unit. -/
theorem inverseGaugeCoords_coordinateDiagonalGauge (u : ∀ v, Fin (d v) → Kˣ)
    (x : RepVar d → K) (a : RepVar d) :
    inverseGaugeCoords d (coordinateDiagonalGauge u) x a =
      ((u a.1.2.1 a.2.1 : K)⁻¹ * u a.1.1 a.2.2) * x a := by
  rcases a with ⟨⟨v, w, a⟩, r, s⟩
  simp [inverseGaugeCoords, coordinateDiagonalGauge, arrowCoords,
    LinearMap.toMatrix'_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Pi.single_apply, mul_assoc, mul_comm, mul_left_comm]

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Polynomial inverse gauge is exactly coordinate rescaling for these diagonal bases. -/
theorem polynomialGaugePullback_coordinateDiagonalGauge (u : ∀ v, Fin (d v) → Kˣ) :
    polynomialGaugePullback d (coordinateDiagonalGauge u) =
      MvPolynomial.rescale (fun a : RepVar d ↦
        (u a.1.2.1 a.2.1 : K)⁻¹ * u a.1.1 a.2.2) := by
  apply MvPolynomial.algHom_ext
  intro a
  simp [polynomialGaugePullback, inverseGaugeCoords_coordinateDiagonalGauge,
    Pi.single_apply, apply_ite]

/-- A nonzero value at a fixed point forces a semi-invariant's restricted character to be one. -/
theorem weightCharacter_eq_one_of_fixed_nonzero {θ : Q → ℤ}
    {f : MvPolynomial (RepVar d) K} (hf : f ∈ semiInvariants K d θ)
    (g : GaugeGroup K Q (fun v ↦ Fin (d v) → K)) (x : RepVar d → K)
    (hfix : inverseGaugeCoords d g x = x) (hne : MvPolynomial.eval x f ≠ 0) :
    (weightCharacter θ g : K) = 1 := by
  have he := congrArg (MvPolynomial.eval x) (hf g)
  rw [eval_polynomialGaugePullback, hfix] at he
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at he
  exact mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm)

end Quiver.RepSpace
