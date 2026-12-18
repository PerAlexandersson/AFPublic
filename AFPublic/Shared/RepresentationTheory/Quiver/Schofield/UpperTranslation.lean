/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Chart
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Abel

/-! # Upper-block translations of the graph chart -/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type*} [Quiver Q] {a b : Q → ℕ} {k R : Type*} [CommRing k] [CommRing R]

/-- Change the upper arrow blocks by the vertex-wise upper shear. -/
@[expose] def ChartPt.shiftUpper (x : ChartPt a b R)
    (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) R) : ChartPt a b R :=
  { x with X := fun i j h ↦ x.X i j h + (U j * x.B i j h - x.A i j h * U i) }

private theorem shiftUpper_neg (p : ChartPt a b R)
    (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) R) :
    (p.shiftUpper U).shiftUpper (fun i ↦ -U i) = p := by
  refine ChartPt.ext rfl rfl rfl ?_
  funext i j h
  simp only [ChartPt.shiftUpper, Matrix.neg_mul, Matrix.mul_neg]
  abel

private theorem map_shiftUpper (f : k →+* R) (p : ChartPt a b k)
    (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) :
    (p.shiftUpper U).map f = (p.map f).shiftUpper (fun i ↦ (U i).map f) := by
  refine ChartPt.ext rfl rfl rfl ?_
  funext i j h
  simp only [ChartPt.map, ChartPt.shiftUpper, Matrix.map_sub f (map_sub f),
    Matrix.map_add f (map_add f), Matrix.map_mul]

local notation "P" => MvPolynomial (ChartVar a b) k

private noncomputable def upperShift (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) :
    P →ₐ[k] P :=
  aeval (chartPtEquiv.symm ((chartPtEquiv (X : ChartVar a b → P)).shiftUpper
    (fun i ↦ (U i).map C)))

private theorem aeval_upperShift [Algebra k R]
    (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) (x : ChartVar a b → R) (f : P) :
    aeval x (upperShift U f) =
      aeval (chartPtEquiv.symm ((chartPtEquiv x).shiftUpper
        (fun i ↦ (U i).map (algebraMap k R)))) f := by
  let p := chartPtEquiv (X : ChartVar a b → P)
  let V := fun i ↦ (U i).map (C : k →+* P)
  have hp : p.map (aeval x) = chartPtEquiv x := by
    apply ChartPt.ext
    · funext i r s
      exact aeval_X x _
    · funext i j h r s
      exact aeval_X x _
    · funext i j h r s
      exact aeval_X x _
    · funext i j h r s
      exact aeval_X x _
  have hV (i) : (V i).map (aeval x) = (U i).map (algebraMap k R) := by
    refine Matrix.ext fun r s ↦ ?_
    exact aeval_C x _
  have he := map_shiftUpper (aeval x).toRingHom p V
  change (p.shiftUpper V).map (aeval x) = (p.map (aeval x)).shiftUpper
    (fun i ↦ (V i).map (aeval x)) at he
  simp_rw [hp, hV] at he
  have hm (q : ChartPt a b P) : (fun i ↦ aeval x (chartPtEquiv.symm q i)) =
      chartPtEquiv.symm (q.map (aeval x)) := by
    funext i
    rcases i with i | (i | (i | i)) <;> rfl
  change aeval x (aeval (chartPtEquiv.symm (p.shiftUpper V)) f) = _
  rw [comp_aeval_apply, hm, he]

private theorem upperShift_comp_neg (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) :
    (upperShift U).comp (upperShift (fun i ↦ -U i)) = AlgHom.id k P := by
  apply MvPolynomial.algHom_ext
  intro j
  let p := chartPtEquiv (X : ChartVar a b → P)
  let V := fun i ↦ (U i).map (C : k →+* P)
  change aeval (chartPtEquiv.symm (p.shiftUpper V)) (upperShift (fun i ↦ -U i) (X j)) = X j
  rw [aeval_upperShift, Equiv.apply_symm_apply]
  have hV (i) : (-U i).map (algebraMap k P) = -V i :=
    Matrix.map_neg (algebraMap k P) (map_neg _) _
  simp_rw [hV]
  rw [shiftUpper_neg, Equiv.symm_apply_apply, aeval_X]

/-- Polynomial substitution induced by the upper shear, with inverse given by its negative. -/
noncomputable def upperShiftEquiv (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) : P ≃ₐ[k] P :=
  AlgEquiv.ofAlgHom (upperShift U) (upperShift (fun i ↦ -U i)) (upperShift_comp_neg U)
    (by simpa only [neg_neg] using upperShift_comp_neg (fun i ↦ -U i))

/-- Evaluation of the translated polynomial equals evaluation at the translated chart point. -/
theorem aeval_upperShiftEquiv [Algebra k R]
    (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) (x : ChartVar a b → R) (f : P) :
    aeval x (upperShiftEquiv U f) =
      aeval (chartPtEquiv.symm ((chartPtEquiv x).shiftUpper
        (fun i ↦ (U i).map (algebraMap k R)))) f :=
  aeval_upperShift U x f

/-- The shift fixes each graph coordinate. -/
theorem upperShiftEquiv_X_inl (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k) (e : VIdx a b) :
    upperShiftEquiv U (X (Sum.inl e)) = X (Sum.inl e) := by
  change upperShift U (X (Sum.inl e)) = X (Sum.inl e)
  rw [upperShift, aeval_X]
  rfl

local notation "d" => (Sum.elim (fun i ↦ Sum.inr (Sum.inl i))
  (fun i ↦ Sum.inr (Sum.inr (Sum.inl i))) : RepVar a ⊕ RepVar b → ChartVar a b)

/-- Every polynomial in the two diagonal blocks is invariant under the upper shift. -/
theorem upperShiftEquiv_rename_diagonal (U : ∀ i, Matrix (Fin (a i)) (Fin (b i)) k)
    (f : MvPolynomial (RepVar a ⊕ RepVar b) k) :
    upperShiftEquiv U (rename d f) = rename d f := by
  have he : (upperShiftEquiv U).toAlgHom.comp (rename d) = rename d := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, rename_X]
    change upperShift U (X (d j)) = X (d j)
    rw [upperShift, aeval_X]
    cases j <;> rfl
  exact AlgHom.congr_fun he f

end Quiver.RepSpace
