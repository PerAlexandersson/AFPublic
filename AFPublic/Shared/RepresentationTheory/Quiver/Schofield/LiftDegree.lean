/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayDegreeBound

/-! # Degree bounds for matrix lifts -/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {Q : Type} [Quiver.{0} Q] {a b : Q → ℕ}

/-- Matrices with every entry of total degree at most `D`. -/
@[expose] def liftDegree (a b : Q → ℕ) (D : ℕ) :
    Submodule ℂ (Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) where
  carrier := {V | ∀ i j, V i j ∈ restrictTotalDegree (RepVar b) ℂ D}
  zero_mem' := fun _ _ ↦ (restrictTotalDegree (RepVar b) ℂ D).zero_mem
  add_mem' hU hV := fun i j ↦ (restrictTotalDegree (RepVar b) ℂ D).add_mem (hU i j) (hV i j)
  smul_mem' c _ hV := fun i j ↦ (restrictTotalDegree (RepVar b) ℂ D).smul_mem c (hV i j)

theorem mem_liftDegree {D : ℕ} {V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)} :
    V ∈ liftDegree a b D ↔ ∀ i j, V i j ∈ restrictTotalDegree (RepVar b) ℂ D := Iff.rfl

instance finiteDimensional_liftDegree [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (a b : Q → ℕ) (D : ℕ) :
    FiniteDimensional ℂ ↥(liftDegree a b D) := by
  let F : liftDegree a b D →ₗ[ℂ]
      (AIdx a b → AIdx a b → ↥(restrictTotalDegree (RepVar b) ℂ D)) :=
    { toFun := fun V i j ↦ ⟨V.val i j, mem_liftDegree.mp V.property i j⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  refine FiniteDimensional.of_injective F fun U V h ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

/-- Every polynomial matrix lies in a degree-bounded submodule. -/
theorem exists_liftDegree [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) :
    ∃ D, V ∈ liftDegree a b D := by
  let : Fintype (AIdx a b) := Fintype.ofFinite _
  let f : AIdx a b × AIdx a b → ℕ := fun ij ↦ (V ij.1 ij.2).totalDegree
  refine ⟨Finset.univ.sup f, mem_liftDegree.mpr fun i j ↦ ?_⟩
  exact (mem_restrictTotalDegree _ _ _).mpr
    (Finset.le_sup (f := f) (Finset.mem_univ (i, j)))

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

private theorem totalDegree_polynomialGaugePullback_le
    (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ)) (p : MvPolynomial (RepVar b) ℂ) :
    (polynomialGaugePullback b g p).totalDegree ≤ p.totalDegree := by
  classical
  rw [polynomialGaugePullback]
  refine totalDegree_aeval_le_of_degree_one _ (fun i ↦ ?_) p
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

/-- The lift degree is preserved under polynomial gauge pullback, followed
by multiplication by constant matrices and a scalar. -/
theorem liftDegree_map (g : GaugeGroup ℂ Q (fun i ↦ Fin (b i) → ℂ))
    (c : ℂ) (L R : Matrix (AIdx a b) (AIdx a b) ℂ) {D : ℕ}
    {V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)}
    (hV : V ∈ liftDegree a b D) :
    c • (L.map (C (σ := RepVar b)) * V.map (polynomialGaugePullback b g) *
      R.map (C (σ := RepVar b))) ∈ liftDegree a b D := by
  let S := restrictTotalDegree (RepVar b) ℂ D
  rw [mem_liftDegree]
  intro i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply]
  apply S.smul_mem
  apply S.sum_mem
  intro s _
  rw [mul_comm _ (C (R s j)), ← MvPolynomial.smul_eq_C_mul]
  apply S.smul_mem
  apply S.sum_mem
  intro r _
  rw [← MvPolynomial.smul_eq_C_mul]
  apply S.smul_mem
  exact (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_polynomialGaugePullback_le g (V r s)).trans
      ((mem_restrictTotalDegree _ _ _).mp (mem_liftDegree.mp hV r s)))

end Quiver.RepSpace
