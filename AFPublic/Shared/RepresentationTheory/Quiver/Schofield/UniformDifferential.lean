/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import Mathlib.Tactic

/-! # Uniform graph-chart differential -/

public section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type*} [Quiver Q] {a b : Q → ℕ} {R : Type*} [CommRing R]

/-- Conjugation removes every graph coordinate from the missing lower-left block. -/
theorem conj_chartLinear (p w : ChartPt a b R) (i j : Q) (h : i ⟶ j) :
    fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (-p.C j) 1 *
      chartLinear p w i j h *
        fromBlocks 1 0 (p.C i) (1 : Matrix (Fin (b i)) (Fin (b i)) R) =
      fromBlocks (w.A i j h - p.X i j h * w.C i) (w.X i j h)
        (w.C j * p.A i j h - p.B i j h * w.C i)
        (w.B i j h + w.C j * p.X i j h) := by
  simp only [chartLinear, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_assoc]
  congr 1 <;> abel

/-- A fixed diagonal Hom differential controls the full chart at arbitrary graph
and extension coordinates. This works over any commutative ring. -/
theorem chartLinear_surjective_of_matrixDifferential_surjective (p : ChartPt a b R)
    (h : Function.Surjective (matrixDifferential a b R p.A p.B)) :
    Function.Surjective (fun w : ChartVar a b → R =>
      flattenBlocks (chartLinear p (chartPtEquiv w))) := by
  intro y
  let Y := unflattenBlocks y
  let T := fun i j (h : i ⟶ j) =>
    fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (-p.C j) 1 * Y i j h *
      fromBlocks 1 0 (p.C i) (1 : Matrix (Fin (b i)) (Fin (b i)) R)
  obtain ⟨c, hc⟩ := h (fun t => -T t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inl t.2.2))
  let C := fun i => Matrix.of fun r s => c ⟨i, r, s⟩
  let w : ChartPt a b R := ⟨C,
    (fun i j h => (T i j h).toBlocks₁₁ + p.X i j h * C i),
    (fun i j h => (T i j h).toBlocks₂₂ - C j * p.X i j h),
    (fun i j h => (T i j h).toBlocks₁₂)⟩
  have he (i j : Q) (hh : i ⟶ j) :
      fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (-p.C j) 1 *
        chartLinear p w i j hh *
          fromBlocks 1 0 (p.C i) (1 : Matrix (Fin (b i)) (Fin (b i)) R) = T i j hh := by
    rw [conj_chartLinear]
    apply Matrix.ext_iff_blocks.mpr
    dsimp only [w]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, add_sub_cancel_right,
      sub_add_cancel]
    refine ⟨trivial, trivial, ?_, trivial⟩
    refine Matrix.ext fun r s ↦ ?_
    have ht := congrFun hc ⟨⟨i, j, hh⟩, r, s⟩
    simp only [matrixDifferential, LinearMap.coe_mk, AddHom.coe_mk] at ht
    simp only [Matrix.sub_apply, Matrix.mul_apply, C, Matrix.of_apply]
    change (∑ l, c ⟨j, r, l⟩ * p.A i j hh l s) -
      (∑ l, p.B i j hh r l * c ⟨i, l, s⟩) =
        T i j hh (.inr r) (.inl s)
    linear_combination -ht
  have hlin (i j : Q) (hh : i ⟶ j) : chartLinear p w i j hh = Y i j hh := by
    have ht := he i j hh
    dsimp only [T] at ht
    have hmul := congrArg (fun N =>
      fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (p.C j) 1 * N *
        fromBlocks 1 0 (-p.C i) (1 : Matrix (Fin (b i)) (Fin (b i)) R)) ht
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc
      (fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (p.C j) 1),
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, zero_add,
      add_zero, neg_add_cancel, add_neg_cancel, Matrix.fromBlocks_one,
      Matrix.mul_one] using hmul
  refine ⟨chartPtEquiv.symm w, ?_⟩
  simp only [Equiv.apply_symm_apply]
  rw [show chartLinear p w = Y by funext i j hh; exact hlin i j hh]
  exact flattenBlocks_unflattenBlocks y

end Quiver.RepSpace
