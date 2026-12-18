/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeFactor
public import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Tactic

/-!
# Universal path matrices and exact concatenation

## Main declarations

* `matrixPathValue_comp`
* `matrixPathValue_map`
* `universalPathMatrix_comp`
* `universalPathMatrix_gauge`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open MvPolynomial

universe u v w

variable {R : Type u} [CommRing R] {Q : Type v} [Quiver.{w} Q] (d : Q → ℕ)

/-- Evaluate a path in rectangular arrow matrices over any commutative ring. -/
def matrixPathValue (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    {i : Q} : {j : Q} → Path i j → Matrix (Fin (d j)) (Fin (d i)) R
  | _, .nil => 1
  | _, .cons p e => A _ _ e * matrixPathValue A p

/-- Path concatenation is the correctly ordered product of rectangular matrices. -/
theorem matrixPathValue_comp
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    {i j l : Q} (p : Path i j) (q : Path j l) :
    matrixPathValue d A (p.comp q) = matrixPathValue d A q * matrixPathValue d A p := by
  induction q with
  | nil => simp only [Path.comp_nil, matrixPathValue, Matrix.one_mul]
  | @cons b c q e hq =>
    simp only [Path.comp_cons, matrixPathValue, hq, Matrix.mul_assoc]

/-- Substituting coefficients commutes with path evaluation. -/
theorem matrixPathValue_map {T : Type*} [CommRing T] (f : R →+* T)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    {i j : Q} (p : Path i j) :
    (matrixPathValue d A p).map f =
      matrixPathValue d (fun i j e ↦ (A i j e).map f) p := by
  induction p with
  | nil => exact Matrix.map_one _ (map_zero f) (map_one f)
  | @cons b c p e hp => simp only [matrixPathValue, Matrix.map_mul, hp]

/-- Inverse change of vertex bases on a family of rectangular matrices. -/
def matrixGaugeFamily (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) R)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R) :
    ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R :=
  fun i j e ↦ ((U j)⁻¹).val * A i j e * (U i).val

/-- The internal vertex gauges cancel along every directed path. -/
theorem matrixPathValue_gauge (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) R)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    {i j : Q} (p : Path i j) :
    matrixPathValue d (matrixGaugeFamily d U A) p =
      ((U j)⁻¹).val * matrixPathValue d A p * (U i).val := by
  induction p with
  | nil =>
    simp only [matrixPathValue, Matrix.mul_one]
    exact (congrArg Units.val (inv_mul_cancel (U i))).symm
  | @cons b c p e hp =>
    simp only [matrixPathValue, matrixGaugeFamily, hp]
    have hb : (U b).val * ((U b)⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel (U b))
    calc
      _ = ((U c)⁻¹).val * A b c e * ((U b).val * ((U b)⁻¹).val) *
          matrixPathValue d A p * (U i).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The matrix of a path in the universal representation on the ORIGINAL quiver. -/
def universalPathMatrix {i j : Q} (p : Path i j) :
    Matrix (Fin (d j)) (Fin (d i)) (MvPolynomial (RepVar d) R) :=
  matrixPathValue d (fun i j e ↦ representationMatrix (A := R) (α := d) ⟨i, j, e⟩) p

/-- Concatenation of universal paths introduces no scalar or factorial. -/
theorem universalPathMatrix_comp {i j l : Q} (p : Path i j) (q : Path j l) :
    universalPathMatrix (R := R) d (p.comp q) =
      universalPathMatrix d q * universalPathMatrix d p :=
  matrixPathValue_comp d _ p q

/-- Evaluation of the path polynomial recovers the actual evaluated matrix product. -/
theorem universalPathMatrix_eval
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (d j)) (Fin (d i)) R)
    {i j : Q} (p : Path i j) :
    (universalPathMatrix (R := R) d p).map
      (eval₂Hom (RingHom.id R) (fun x : RepVar d ↦ A _ _ x.1.2.2 x.2.1 x.2.2)) =
        matrixPathValue d A p := by
  rw [universalPathMatrix, matrixPathValue_map]
  have he : (fun i j e ↦ (representationMatrix (A := R) (α := d) ⟨i, j, e⟩).map
      (eval₂Hom (RingHom.id R) (fun x : RepVar d ↦ A _ _ x.1.2.2 x.2.1 x.2.2))) = A := by
    funext i j e r c
    exact eval₂Hom_X' (RingHom.id R) (fun x : RepVar d ↦ A _ _ x.1.2.2 x.2.1 x.2.2)
      (⟨⟨i, j, e⟩, r, c⟩ : RepVar d)
  rw [he]

/-- Universal path matrices satisfy AF's actual inverse polynomial gauge identity. -/
theorem universalPathMatrix_gauge
    (U : ∀ i, Matrix.GeneralLinearGroup (Fin (d i)) R) {i j : Q} (p : Path i j) :
    (universalPathMatrix (R := R) d p).map (matrixGaugePullback U) =
      ((U j)⁻¹).val.map C * universalPathMatrix d p * (U i).val.map C := by
  let V := fun i ↦ Matrix.GeneralLinearGroup.map (C : R →+* MvPolynomial (RepVar d) R) (U i)
  have he : (fun i j e ↦ (representationMatrix (A := R) (α := d) ⟨i, j, e⟩).map
      (matrixGaugePullback U).toRingHom) = matrixGaugeFamily d V
        (fun i j e ↦ representationMatrix (A := R) (α := d) ⟨i, j, e⟩) := by
    funext i j e
    exact map_representationMatrix U ⟨i, j, e⟩
  change (matrixPathValue d _ p).map (matrixGaugePullback U).toRingHom = _
  rw [matrixPathValue_map]
  change matrixPathValue d _ p = _
  rw [he, matrixPathValue_gauge]
  rfl

end Quiver.RepSpace.Spanning
