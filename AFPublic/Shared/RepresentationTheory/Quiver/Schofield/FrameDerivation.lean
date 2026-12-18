/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
public import Mathlib.RingTheory.Derivation.Basic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GraphDerivation
import Mathlib.Tactic.Abel

/-!
# Derivations of inverse gauge coordinates

Differentiating a change of vertex frames contributes the Hom differential
to the velocity of the arrow maps.
-/

public section

namespace Quiver.RepSpace

variable {Q k L : Type} [Quiver.{0} Q] [Field k] [Field L] [Algebra k L] {a : Q → ℕ}

/-- In the moving frame, the arrow velocity acquires the Hom differential of the
vertex-frame velocity. -/
theorem derivation_inverseGaugeCoords (D : Derivation k L L)
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (a i)) L) (A : CoordRep L Q a)
    (V : ArrowMaps L Q (fun i => Fin (a i) → L) (fun i => Fin (a i) → L))
    (H : VertexMaps L Q (fun i => Fin (a i) → L) (fun i => Fin (a i) → L))
    (hU : ∀ i, (U i).val.map D = LinearMap.toMatrix' (H i) * (U i).val)
    (hA : ∀ i, D (arrowCoords a a L A i) = arrowCoords a a L V i) (i : RepVar a) :
    D (inverseGaugeCoords a (linearGaugeOfMatrices U) (arrowCoords a a L A) i) =
      inverseGaugeCoords a (linearGaugeOfMatrices U)
        (arrowCoords a a L (V + homDifferential A A H)) i := by
  let W := V + homDifferential A A H
  change _ = inverseGaugeCoords a (linearGaugeOfMatrices U) (arrowCoords a a L W) i
  have hinv (j : Q) :
      ((U j)⁻¹).val.map D = -(((U j)⁻¹).val * LinearMap.toMatrix' (H j)) := by
    have hone : (1 : Matrix (Fin (a j)) (Fin (a j)) L).map D = 0 := by
      ext r s
      by_cases hrs : r = s <;> simp [hrs]
    have h := congrArg (fun M : Matrix (Fin (a j)) (Fin (a j)) L => M.map D) (U j).inv_val
    change (((U j)⁻¹).val * (U j).val).map D = _ at h
    rw [D.map_matrix_mul, hU j, hone, ← Matrix.mul_assoc] at h
    have hzero := congrArg (fun M => M * ((U j)⁻¹).val) h
    have hu : (U j).val * ((U j)⁻¹).val = 1 := (U j).mul_inv
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hu, Matrix.mul_one] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  rcases i with ⟨⟨s, t, e⟩, r, c⟩
  have hentry (B : ArrowMaps L Q (fun i => Fin (a i) → L) (fun i => Fin (a i) → L)) :
      (Matrix.of fun r c => arrowCoords a a L B ⟨⟨s, t, e⟩, r, c⟩) =
        LinearMap.toMatrix' (B s t e) := rfl
  have hvel : (LinearMap.toMatrix' (A s t e)).map D = LinearMap.toMatrix' (V s t e) := by
    ext r c
    exact hA ⟨⟨s, t, e⟩, r, c⟩
  have hsum : LinearMap.toMatrix' (W s t e) =
      LinearMap.toMatrix' (V s t e) +
        (LinearMap.toMatrix' (A s t e) * LinearMap.toMatrix' (H s) -
          LinearMap.toMatrix' (H t) * LinearMap.toMatrix' (A s t e)) := by
    change LinearMap.toMatrix' (V s t e + ((A s t e).comp (H s) - (H t).comp (A s t e))) = _
    simp only [map_add, map_sub, LinearMap.toMatrix'_comp]
  have hmat : (((U t)⁻¹).val * LinearMap.toMatrix' (A s t e) * (U s).val).map D =
      ((U t)⁻¹).val * LinearMap.toMatrix' (W s t e) * (U s).val := by
    simp only [D.map_matrix_mul, hinv, hvel, hU, hsum]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  simp only [inverseGaugeCoords_linearGaugeOfMatrices, hentry]
  exact congrArg (fun M : Matrix (Fin (a t)) (Fin (a s)) L => M r c) hmat

end Quiver.RepSpace
