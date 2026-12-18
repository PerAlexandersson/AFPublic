/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.LinearAlgebra.Matrix.AdaptedBases
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Quotient.Basic
import AFPublic.Shared.LinearAlgebra.Matrix.BottomRowFactor
import AFPublic.Shared.LinearAlgebra.Matrix.ConnectingBasis
import Mathlib.Tactic

/-! # Leading coefficient of the determinant along a line -/

public section

namespace LinearMap

open Module Polynomial

variable {k V W ι : Type} [Field k] [Infinite k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

private theorem det_line_eq (b : Basis ι k V) (c : Basis ι k W)
    (f g : V →ₗ[k] W) (p : k[X]) (u : k)
    (hp : ∀ t : k, p.eval t = u * (toMatrix b c (f + t • g)).det) :
    p = C u * ((toMatrix b c f).map C + (X : k[X]) • (toMatrix b c g).map C).det := by
  refine Polynomial.funext fun t ↦ ?_
  rw [hp, eval_mul, eval_C]
  congr 1
  change _ = (evalRingHom t) (Matrix.det _)
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, coe_evalRingHom, Matrix.map_apply, X_mul_C,
    eval_C, eval_mul, eval_X, add_right_inj]
  exact mul_comm _ _

omit [Infinite k] in
private theorem lower_vanish (E : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) k)
    (d : ℕ) (hd : d < n) :
    ((Matrix.fromBlocks (1 : Matrix ι ι k) 0 0 0).map C +
      (X : k[X]) • E.map C).det.coeff d = 0 := by
  have he : (Matrix.fromBlocks (1 : Matrix ι ι k) 0 0 0).map C + (X : k[X]) • E.map C =
      Matrix.fromBlocks ((1 : Matrix ι ι k).map C + (X : k[X]) • E.toBlocks₁₁.map C)
        ((X : k[X]) • E.toBlocks₁₂.map C)
        ((X : k[X]) • E.toBlocks₂₁.map C)
        ((X : k[X]) • E.toBlocks₂₂.map C) := by
    ext (i | i) (j | j) <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.one_apply, Matrix.toBlocks₂₂]
  rw [he]
  exact Matrix.coeff_det_fromBlocks_X_mul_of_lt _ _ _ _ (by simpa using hd)

/-- The basis-dependent unit is common to all deformation directions. -/
theorem exists_unit_kernel_coefficient
    (b : Basis ι k V) (c : Basis ι k W)
    (D : V →ₗ[k] W) (h : Basis (Fin n) k (ker D)) (e : Basis (Fin n) k (W ⧸ range D)) :
    ∃ u : kˣ, ∀ (T : V →ₗ[k] W) (p : k[X]),
      (∀ t : k, p.eval t = (toMatrix b c (D + t • T)).det) →
      (∀ i < n, p.coeff i = 0) ∧
        p.coeff n = u.val * (toMatrix h e
          ((range D).mkQ.comp (T.comp (ker D).subtype))).det := by
  let _ := Module.Finite.of_basis b
  let _ := Module.Finite.of_basis c
  obtain ⟨b', c', hd, hb, hc⟩ := exists_adapted_bases D h e
  obtain ⟨u, hu⟩ := exists_unit_det_toMatrix b c b' c'
  refine ⟨u, fun T p hp ↦ ?_⟩
  have he : (toMatrix b' c' T).toBlocks₂₂ =
      toMatrix h e ((range D).mkQ.comp (T.comp (ker D).subtype)) := by
    ext i j
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, toMatrix_apply, toMatrix_apply, hb, hc]
    rfl
  rw [det_line_eq b' c' D T p u.val (fun t ↦ (hp t).trans (hu _)), hd]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [coeff_C_mul, lower_vanish _ _ hi, mul_zero]
  have hu' := Matrix.coeff_det_block_deformation (1 : Matrix _ _ k) (toMatrix b' c' T)
  rw [Fintype.card_fin, Matrix.det_one, one_mul, he] at hu'
  rw [coeff_C_mul, hu']

end LinearMap
