/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
import Mathlib.Tactic

/-! # Extension of semi-invariant identities to larger fields -/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

universe u u' v w

variable {k : Type u} [Field k] {K : Type u'} [Field K] [Algebra k K]
variable {Q : Type v} [Fintype Q] {a : Q → ℕ}

omit [Fintype Q] in
/-- Evaluation of one generic determinant at extension-field invertible matrices. -/
theorem eval₂_genericGaugeDet (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K)
    (i : Q) :
    MvPolynomial.eval₂Hom (algebraMap k K)
      (fun x : GaugeVar a ↦ (U x.1).val x.2.1 x.2.2)
      (genericGaugeDet (k := k) a i) = (U i).val.det := by
  classical
  rw [genericGaugeDet, RingHom.map_det]
  congr 1
  ext r s
  simp [genericGaugeMatrix]

/-- The denominator of the base-field gauge ring stays nonzero at every invertible
extension-field matrix family. -/
theorem eval₂_genericGaugeDenom_ne_zero
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K) :
    MvPolynomial.eval₂Hom (algebraMap k K)
      (fun x : GaugeVar a ↦ (U x.1).val x.2.1 x.2.2)
      (genericGaugeDenom (k := k) a) ≠ 0 := by
  classical
  rw [genericGaugeDenom, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [eval₂_genericGaugeDet]
    exact Matrix.GeneralLinearGroup.det_ne_zero (U i.val)

/-- Specialize the gauge coordinate ring at an invertible matrix family over a larger field. -/
def extensionGaugeEval (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K) :
    GaugeRing k a →+* K :=
  IsLocalization.Away.lift (genericGaugeDenom (k := k) a)
    (eval₂_genericGaugeDenom_ne_zero (k := k) U).isUnit

@[simp] theorem extensionGaugeEval_algebraMap
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K)
    (p : MvPolynomial (GaugeVar a) k) :
    extensionGaugeEval U (algebraMap _ (GaugeRing k a) p) =
      MvPolynomial.eval₂Hom (algebraMap k K)
        (fun x : GaugeVar a ↦ (U x.1).val x.2.1 x.2.2) p := by
  exact IsLocalization.Away.lift_eq _ _ _

/-- Specialization of the universal gauge recovers the prescribed matrices. -/
@[simp] theorem extensionGaugeEval_genericGaugeUnit
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K) (i : Q) :
    Matrix.GeneralLinearGroup.map (extensionGaugeEval (k := k) U)
      (genericGaugeUnit (k := k) a i) = U i := by
  apply Units.ext
  ext r s
  simp [Matrix.GeneralLinearGroup.map, genericGaugeMatrix]

/-- Specialization extends the prescribed coefficient-field embedding. -/
theorem extensionGaugeEval_comp_C
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K) :
    (extensionGaugeEval U).comp
      ((algebraMap (MvPolynomial (GaugeVar a) k) (GaugeRing k a)).comp MvPolynomial.C) =
        algebraMap k K := by
  ext c
  simp

variable [Quiver.{w} Q]

omit [Quiver Q] in
/-- The universal character specializes to the determinant character over the extension. -/
theorem extensionGaugeEval_genericWeightUnit
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) K) (θ : Q → ℤ) :
    extensionGaugeEval (k := k) U (genericWeightUnit (k := k) a θ : GaugeRing k a) =
      (weightCharacter θ (linearGaugeOfMatrices U) : K) := by
  have he : Units.map (extensionGaugeEval (k := k) U) (genericWeightUnit (k := k) a θ) =
      weightCharacter θ (linearGaugeOfMatrices U) := by
    simp only [genericWeightUnit, weightCharacter, map_prod, map_zpow,
      det_linearGaugeOfMatrices]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Matrix.GeneralLinearGroup.map_det, extensionGaugeEval_genericGaugeUnit]
  exact congrArg Units.val he

variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Semi-invariants defined using all base-field gauges remain semi-invariants over
any extension of an infinite field. The proof specializes the universal gauge identity,
so it checks all new gauges, not only those coming from the base field. -/
theorem map_mem_semiInvariants [Infinite k] {θ : Q → ℤ}
    {p : MvPolynomial (RepVar a) k} (hp : p ∈ semiInvariants k a θ) :
    MvPolynomial.map (algebraMap k K) p ∈ semiInvariants K a θ := by
  let : Infinite K := Infinite.of_injective (algebraMap k K) (algebraMap k K).injective
  intro g
  let U := matricesOfLinearGauge g
  have he := congrArg (MvPolynomial.map (extensionGaugeEval (k := k) U))
    (matrixGaugePullback_generic_semiInvariant hp)
  rw [map_matrixGaugePullback] at he
  simp only [MvPolynomial.map_map, extensionGaugeEval_comp_C, map_mul,
    MvPolynomial.map_C, extensionGaugeEval_genericWeightUnit] at he
  have hU : (fun i ↦ Matrix.GeneralLinearGroup.map (extensionGaugeEval (k := k) U)
      (genericGaugeUnit (k := k) a i)) = U :=
    funext fun i ↦ extensionGaugeEval_genericGaugeUnit U i
  rw [hU, matrixGaugePullback_eq_polynomialGaugePullback] at he
  simpa only [U, linearGaugeOfMatrices_matricesOfLinearGauge,
    MvPolynomial.smul_eq_C_mul] using he

end Quiver.RepSpace.Spanning
