/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.StationaryCoordinates
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRaySchofieldLocalization
public import Mathlib.Basic.Complex.Basic

/-!
# Fixing the source in rational Schofield coordinates

For `local-lemma-4`, the stationary line and its base point specialize
through the same complex source evaluation.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : Type} [Quiver.{0} Q] {a b : Q → ℕ}

/-- Evaluate source variables at the given complex representation and
keep the target variables over the complex numbers. -/
@[expose] noncomputable def rationalSourceEval (b : Q → ℕ) (U : CoordRep ℂ Q a) :
    MvPolynomial (RepVar a ⊕ RepVar b) ℚ →ₐ[ℚ] MvPolynomial (RepVar b) ℂ :=
  aeval (Sum.elim (fun i ↦ C (arrowCoords a a ℂ U i)) X)

private theorem rationalSourceEval_comp_int (b : Q → ℕ) (U : CoordRep ℂ Q a) :
    (rationalSourceEval b U).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      rightSpecialization (b := b) U := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change rationalSourceEval b U (map (Int.castRingHom ℚ) (C c)) = rightSpecialization U (C c)
    simp only [map_C, rationalSourceEval, aeval_C, rightSpecialization, eval₂Hom_C]
    exact map_intCast (algebraMap ℚ (MvPolynomial (RepVar b) ℂ)) c
  · intro i
    change rationalSourceEval b U (map (Int.castRingHom ℚ) (X i)) = rightSpecialization U (X i)
    rw [map_X, rationalSourceEval, aeval_X, rightSpecialization, eval₂Hom_X']

open Classical in
/-- The rational universal determinant specializes to the right Schofield determinant. -/
theorem rationalSourceEval_det [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q a) :
    rationalSourceEval b U (rationalDiffMatrix τ).det = (rightSchofieldMatrix τ U).det := by
  have he : (rationalDiffMatrix τ).map (rationalSourceEval b U) = rightSchofieldMatrix τ U := by
    apply Matrix.ext
    intro i j
    exact RingHom.congr_fun (rationalSourceEval_comp_int b U) (diffMatrixPoly a b i (τ j))
  calc
    _ = ((rationalDiffMatrix τ).map (rationalSourceEval b U)).det :=
      (rationalSourceEval b U).map_det _
    _ = _ := congrArg Matrix.det he

private theorem aeval_rationalSourceEval {S : Type} [CommRing S] [Algebra ℂ S] [Algebra ℚ S]
    (U : CoordRep ℂ Q a) (y : RepVar b → S) (q : MvPolynomial (RepVar a ⊕ RepVar b) ℚ) :
    aeval (R := ℂ) y (rationalSourceEval b U q) =
      aeval (Sum.elim (algebraMap ℂ S ∘ arrowCoords a a ℂ U) y) q := by
  change (aeval (R := ℂ) y).toRingHom (rationalSourceEval b U q) = _
  rw [rationalSourceEval, aeval_eq_eval₂Hom, map_eval₂Hom, aeval_eq_eval₂Hom]
  apply eval₂Hom_congr
  · exact Subsingleton.elim _ _
  · funext i
    cases i <;> simp
  · rfl

variable {k : Type} [Field k] [CharZero k] [Algebra ℂ k] {A : CoordRep k Q a}

/-- A line moving only the target evaluates after fixing the complex source. -/
theorem pairLine_target_specialization (U : CoordRep ℂ Q a) (B Y : CoordRep k Q b)
    (ha : arrowCoords a a k A = algebraMap ℂ k ∘ arrowCoords a a ℂ U)
    (q : MvPolynomial (RepVar a ⊕ RepVar b) ℚ) :
    pairLine A B (0, Y) q =
      aeval (R := ℂ) (fun j ↦
        Polynomial.C (arrowCoords b b k B j) +
          Polynomial.X * Polynomial.C (arrowCoords b b k Y j)) (rationalSourceEval b U q) := by
  let y (j : RepVar b) :=
    Polynomial.C (arrowCoords b b k B j) + Polynomial.X * Polynomial.C (arrowCoords b b k Y j)
  have he : (fun i ↦ Polynomial.C (coords A B i) +
      Polynomial.X * Polynomial.C (coords (0 : CoordRep k Q a) Y i)) =
      Sum.elim (algebraMap ℂ (Polynomial k) ∘ arrowCoords a a ℂ U) y := by
    funext i
    rcases i with i | i
    · change Polynomial.C (arrowCoords a a k A i) +
        Polynomial.X * Polynomial.C (arrowCoords a a k (0 : CoordRep k Q a) i) =
        algebraMap ℂ (Polynomial k) (arrowCoords a a ℂ U i)
      have hzero : arrowCoords a a k (0 : CoordRep k Q a) i = 0 :=
        congrFun (map_zero (arrowCoords a a k)) i
      calc
        _ = Polynomial.C (arrowCoords a a k A i) := by
          rw [hzero, Polynomial.C_0, mul_zero, add_zero]
        _ = Polynomial.C (algebraMap ℂ k (arrowCoords a a ℂ U i)) :=
          congrArg Polynomial.C (congrFun ha i)
        _ = _ := (Polynomial.algebraMap_apply (R := ℂ) (A := k) (arrowCoords a a ℂ U i)).symm
    · rfl
  change pairLine A B (0, Y) q = aeval (R := ℂ) y (rationalSourceEval b U q)
  rw [aeval_rationalSourceEval, pairLine, he]

/-- Evaluation at the base point also factors through the complex source specialization. -/
theorem aeval_target_specialization (U : CoordRep ℂ Q a) (B : CoordRep k Q b)
    (ha : arrowCoords a a k A = algebraMap ℂ k ∘ arrowCoords a a ℂ U)
    (q : MvPolynomial (RepVar a ⊕ RepVar b) ℚ) :
    aeval (coords A B) q = aeval (arrowCoords b b k B) (rationalSourceEval b U q) := by
  rw [aeval_rationalSourceEval, coords, ha]

end StretchedLRFiniteness.Skeleton
