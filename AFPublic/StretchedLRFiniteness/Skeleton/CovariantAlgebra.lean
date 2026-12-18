/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.OppositeGeneration
import Mathlib.Data.Matrix.Basic

/-! # Algebra of covariant matrix values -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial
open scoped Matrix

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

private abbrev PolynomialMatrix (b : Q.Vertex → ℕ) :=
  Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) ℂ)

open Classical in
private def evalCovariantMatrix (W : CoordRep ℂ Q.Vertex b) :
    PolynomialMatrix b →ₐ[ℂ] Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ) :=
  (totalVertexMatrix ℂ b).symm.toAlgHom.comp (aeval (arrowCoords b b ℂ W)).mapMatrix

private theorem covariantValue_iff {B : CoordRep ℂ Q.Vertex b} {n : ℕ}
    {T : Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)} :
    CovariantValue a B n T ↔ ∃ P : PolynomialMatrix b, evalCovariantMatrix B P = T ∧
      ∀ (W : CoordRep ℂ Q.Vertex b) (g : GaugeGroup ℂ Q.Vertex (fun i ↦ Fin (b i) → ℂ))
        (x : ∀ i : Q.Vertex, Fin (b i) → ℂ),
        evalCovariantMatrix (g • W) P (fun i ↦ g i (x i)) =
          fun i ↦ (χ_right a g ^ n) • g i (evalCovariantMatrix W P x i) := by
  classical
  constructor
  · rintro ⟨P, hP, hCov⟩
    refine ⟨P, ?_, hCov⟩
    change (totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ B))) = T
    rw [hP, AlgEquiv.symm_apply_apply]
  · rintro ⟨P, hP, hCov⟩
    refine ⟨P, ?_, hCov⟩
    change (totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ B))) = T at hP
    rw [← hP, AlgEquiv.apply_symm_apply]

open Classical in
/-- The endomorphism values at the target in a fixed twist form a submodule. -/
@[expose] public def covariantValues (a : Q.Vertex → ℕ) (B : CoordRep ℂ Q.Vertex b) (n : ℕ) :
    Submodule ℂ (Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)) where
  carrier := {T | CovariantValue a B n T}
  zero_mem' := by
    refine covariantValue_iff.mpr ⟨0, map_zero _, ?_⟩
    intro W g x
    funext i
    simp
  add_mem' := by
    intro T U hT hU
    obtain ⟨P, hP, hCovP⟩ := covariantValue_iff.mp hT
    obtain ⟨R, hR, hCovR⟩ := covariantValue_iff.mp hU
    refine covariantValue_iff.mpr ⟨P + R, by rw [map_add, hP, hR], ?_⟩
    intro W g x
    funext i
    simp only [map_add, LinearMap.add_apply, hCovP W g x, hCovR W g x, Pi.add_apply, smul_add]
  smul_mem' := by
    intro c T hT
    obtain ⟨P, hP, hCovP⟩ := covariantValue_iff.mp hT
    refine covariantValue_iff.mpr ⟨c • P, by rw [map_smul, hP], ?_⟩
    intro W g x
    funext i
    simp only [map_smul, LinearMap.smul_apply, hCovP W g x, Pi.smul_apply, smul_smul]
    rw [mul_comm c]

open Classical in
/-- Multiplication adds the twists of the two endomorphism values. -/
public theorem CovariantValue.mul {B : CoordRep ℂ Q.Vertex b} {n m : ℕ}
    {T U : Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)}
    (h : CovariantValue a B n T) (g : CovariantValue a B m U) :
    CovariantValue a B (n + m) (T * U) := by
  obtain ⟨P, hP, hCovP⟩ := covariantValue_iff.mp h
  obtain ⟨R, hR, hCovR⟩ := covariantValue_iff.mp g
  refine covariantValue_iff.mpr ⟨P * R, by rw [map_mul, hP, hR], ?_⟩
  intro W g x
  let y := evalCovariantMatrix W R x
  have hr : evalCovariantMatrix (g • W) R (fun i ↦ g i (x i)) =
      (χ_right a g ^ m) • (fun i ↦ g i (y i)) := hCovR W g x
  simp only [map_mul, mul_apply_eq_comp, hr, map_smul, hCovP W g y]
  funext i
  simp only [Pi.smul_apply, smul_smul, pow_add]
  rw [mul_comm (χ_right a g ^ m)]

open Classical in
/-- The constant identity matrix gives the unit in twist zero. -/
public theorem CovariantValue.one (a : Q.Vertex → ℕ) (B : CoordRep ℂ Q.Vertex b) :
    CovariantValue a B 0 1 := by
  refine covariantValue_iff.mpr ⟨1, map_one _, ?_⟩
  intro W g x
  simp

open Classical in
private theorem eval_arrowBlockMatrix (W : CoordRep ℂ Q.Vertex b) (i j : Q.Vertex)
    (X₀ : Matrix (Fin (b j)) (Fin (b i)) (MvPolynomial (RepVar b) ℂ)) :
    evalCovariantMatrix W (arrowBlockMatrix (MvPolynomial (RepVar b) ℂ) b i j X₀) =
      arrowBlockEnd ℂ b i j (X₀.map (eval (arrowCoords b b ℂ W))) := by
  change (totalVertexMatrix ℂ b).symm
    ((arrowBlockMatrix (MvPolynomial (RepVar b) ℂ) b i j X₀).map
      (eval (arrowCoords b b ℂ W))) = _
  rw [map_arrowBlockMatrix]
  exact AlgEquiv.symm_apply_apply _ _

open Classical in
private theorem gauge_single (g : GaugeGroup ℂ Q.Vertex (fun i ↦ Fin (b i) → ℂ))
    (i : Q.Vertex) (v : Fin (b i) → ℂ) :
    Pi.single i (g i v) = fun j ↦ g j (Pi.single (M := fun l ↦ Fin (b l) → ℂ) i v j) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

open Classical in
/-- Each vertex projector occurs in twist zero. -/
public theorem CovariantValue.vertex (a : Q.Vertex → ℕ) (B : CoordRep ℂ Q.Vertex b)
    (i : Q.Vertex) : CovariantValue a B 0 ((LinearMap.single ℂ _ i).comp (LinearMap.proj i)) := by
  let P := arrowBlockMatrix (MvPolynomial (RepVar b) ℂ) b i i 1
  have he (W : CoordRep ℂ Q.Vertex b) : evalCovariantMatrix W P =
      (LinearMap.single ℂ _ i).comp (LinearMap.proj i) := by
    change evalCovariantMatrix W (arrowBlockMatrix _ b i i 1) = _
    rw [eval_arrowBlockMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
    apply LinearMap.ext
    intro x
    change (Pi.single i ((1 : Matrix (Fin (b i)) (Fin (b i)) ℂ) *ᵥ x i) :
      ∀ l : Q.Vertex, Fin (b l) → ℂ) = Pi.single i (x i)
    rw [Matrix.one_mulVec]
  refine covariantValue_iff.mpr ⟨P, he B, ?_⟩
  intro W g x
  rw [he, he]
  simpa only [pow_zero, one_smul, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply] using gauge_single g i (x i)

open Classical in
/-- Each embedded arrow value occurs in twist zero. -/
public theorem CovariantValue.arrow (a : Q.Vertex → ℕ) (B : CoordRep ℂ Q.Vertex b)
    (i j : Q.Vertex) (e : i ⟶ j) :
    CovariantValue a B 0
      ((LinearMap.single ℂ _ j).comp ((B i j e).comp (LinearMap.proj i))) := by
  let X₀ : Matrix (Fin (b j)) (Fin (b i)) (MvPolynomial (RepVar b) ℂ) :=
    Matrix.of fun r s ↦ X ⟨⟨i, j, e⟩, r, s⟩
  let P := arrowBlockMatrix (MvPolynomial (RepVar b) ℂ) b i j X₀
  have he (W : CoordRep ℂ Q.Vertex b) : evalCovariantMatrix W P =
      (LinearMap.single ℂ _ j).comp ((W i j e).comp (LinearMap.proj i)) := by
    have hX : X₀.map (eval (arrowCoords b b ℂ W)) = LinearMap.toMatrix' (W i j e) := by
      ext r s
      change eval (arrowCoords b b ℂ W) (X ⟨⟨i, j, e⟩, r, s⟩) = _
      rw [eval_X]
      rfl
    change evalCovariantMatrix W (arrowBlockMatrix _ b i j X₀) = _
    rw [eval_arrowBlockMatrix, hX]
    apply LinearMap.ext
    intro x
    change (Pi.single j (LinearMap.toMatrix' (W i j e) *ᵥ x i) :
      ∀ l : Q.Vertex, Fin (b l) → ℂ) =
      Pi.single j (W i j e (x i))
    rw [LinearMap.toMatrix'_mulVec]
  refine covariantValue_iff.mpr ⟨P, he B, ?_⟩
  intro W g x
  rw [he, he]
  change Pi.single j ((g • W) i j e (g i (x i))) =
    fun l ↦ (χ_right a g ^ 0) •
      g l (Pi.single (M := fun v ↦ Fin (b v) → ℂ) j (W i j e (x i)) l)
  simp only [pow_zero, one_smul, gaugeSmul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact gauge_single g j (W i j e (x i))

end StretchedLRFiniteness.Skeleton
