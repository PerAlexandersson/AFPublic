/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Coordinate projections of kernels

A maximal minor of a kernel basis picks coordinates on which the kernel projects surjectively.
-/

public section

namespace LinearMap

open Matrix

/-- The kernel of a surjective linear map between finite coordinate spaces projects
surjectively onto a set of coordinates of size equal to the kernel dimension. -/
theorem exists_kernel_projection {F α β : Type} [Field F] [Fintype α] [Fintype β]
    (T : (α → F) →ₗ[F] (β → F)) (ht : Function.Surjective T) :
    ∃ (n : ℕ) (j : Fin n → α), Fintype.card β + n = Fintype.card α ∧
      ∀ u : Fin n → F, ∃ v : α → F, T v = 0 ∧ ∀ i, v (j i) = u i := by
  classical
  let n := Module.finrank F T.ker
  let b := Module.finBasis F T.ker
  let R : Matrix (Fin n) α F := Matrix.of fun i j => (b i : α → F) j
  have hrows : LinearIndependent F R.row := by
    change LinearIndependent F (T.ker.subtype ∘ b)
    exact b.linearIndependent.map_injOn T.ker.subtype Subtype.val_injective.injOn
  obtain ⟨j, hj⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrows
  have hdet : ((R.submatrix _root_.id j)ᵀ).det ≠ 0 := by
    rwa [Matrix.det_transpose]
  have hunit : IsUnit ((R.submatrix _root_.id j)ᵀ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨n, j, ?_, fun u => ?_⟩
  · have hrange : T.range = ⊤ := range_eq_top.mpr ht
    have hrank : Module.finrank F T.range = Fintype.card β := by
      rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hcard := T.finrank_range_add_finrank_ker
    rwa [hrank, Module.finrank_fintype_fun_eq_card] at hcard
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit u
  let w : T.ker := ∑ i, c i • b i
  refine ⟨w, LinearMap.mem_ker.mp w.property, fun i => ?_⟩
  change T.ker.subtype (∑ l, c l • b l) (j i) = u i
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, R, Matrix.of_apply, mul_comm] using congrFun hc i

end LinearMap
