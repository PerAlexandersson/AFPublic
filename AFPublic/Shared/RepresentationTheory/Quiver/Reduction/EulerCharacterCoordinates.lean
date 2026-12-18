/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.IntegralPathBasis
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.Reciprocity
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.EulerBookkeeping
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.TargetZeroProjection

/-! # Integral inverse Euler coordinates for the effective character perturbation -/

public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- The coordinate of the inverse left Euler image in the actual path-count basis. -/
def eulerSourceCoordinate (v : Q) : (Q → ℤ) →+ ℤ where
  toFun χ := ∑ i, χ i * pathDimensionZ Q i v
  map_zero' := by simp
  map_add' χ ψ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Each original sincere source coordinate is one of the positive functionals retained
by the finite perturbation theorem. -/
theorem eulerSourceCoordinate_left {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (a : Q → ℕ) (v : Q) : eulerSourceCoordinate v (coordLeftEulerWeight a) = a v := by
  classical
  let _ (i j : Q) : Finite (_root_.Quiver.Path i j) := finite_paths_of_height hQ i j
  have h := congrFun (pathDimensionZ_expansion (fun i ↦ (a i : ℤ))) v
  change (∑ i, coordLeftEulerWeight a i * pathDimensionZ Q i v) = a v
  simp_rw [coordLeftEulerWeight_eq_eulerForm]
  exact h.symm

/-- Nonnegative inverse coordinates give an actual natural source with exactly the
prescribed left Euler character, rather than only proportional characters. -/
theorem coordLeftEulerWeight_of_sourceCoordinates {height : Q → ℕ} (hQ : IsAcyclicBy height)
    (χ : Q → ℤ) (hχ : ∀ v, 0 ≤ eulerSourceCoordinate v χ) :
    coordLeftEulerWeight (fun v ↦ (eulerSourceCoordinate v χ).toNat) = χ := by
  classical
  let _ (i j : Q) : Finite (_root_.Quiver.Path i j) := finite_paths_of_height hQ i j
  have hd : (fun v ↦ ((eulerSourceCoordinate v χ).toNat : ℤ)) =
      fun v ↦ eulerSourceCoordinate v χ := by
    funext v
    exact Int.toNat_of_nonneg (hχ v)
  funext j
  rw [coordLeftEulerWeight_eq_eulerForm, hd]
  change eulerForm Q (fun v ↦ ∑ i, χ i * pathDimensionZ Q i v) (Pi.single j 1) = χ j
  rw [eulerForm_sum_left]
  simp_rw [eulerForm_mul_left, eulerForm_pathDimensionZ_left]
  simp [Pi.single_apply]

/-- Positive inverse coordinates construct a sincere natural Euler source. -/
theorem exists_sincere_euler_source_of_positive_coordinates {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (χ : Q → ℤ) (hχ : ∀ v, 0 < eulerSourceCoordinate v χ) :
    ∃ a : Q → ℕ, (∀ v, 0 < a v) ∧ coordLeftEulerWeight a = χ := by
  refine ⟨fun v ↦ (eulerSourceCoordinate v χ).toNat, fun v ↦ ?_, ?_⟩
  · have hpos := hχ v
    have heq := Int.toNat_of_nonneg hpos.le
    lia
  · exact coordLeftEulerWeight_of_sourceCoordinates hQ χ (fun v ↦ (hχ v).le)

end Quiver.RepSpace.Reduction
