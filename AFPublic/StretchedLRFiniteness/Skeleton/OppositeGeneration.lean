/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.TransferCover
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayMatrixClearing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.StableRayMatrixFiber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Matrix values at one stable point -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Quiver.RepSpace.Reduction MvPolynomial

variable {Q : FiniteAcyclicQuiver} {a b : Q.Vertex → ℕ}

open Classical in
/-- Values at the target of polynomial endomorphisms of twist `n`. -/
@[expose] def CovariantValue (a : Q.Vertex → ℕ) (B : CoordRep ℂ Q.Vertex b) (n : ℕ)
    (T : Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)) : Prop :=
  ∃ P : Matrix (VertexCopy b) (VertexCopy b) (MvPolynomial (RepVar b) ℂ),
    P.map (eval (arrowCoords b b ℂ B)) = totalVertexMatrix ℂ b T ∧
    ∀ (W : CoordRep ℂ Q.Vertex b) (g : GaugeGroup ℂ Q.Vertex (fun i => Fin (b i) → ℂ))
      (x : ∀ i : Q.Vertex, Fin (b i) → ℂ),
      (totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ (g • W))))
        (fun i => g i (x i)) =
      fun i => (χ_right a g ^ n) •
        g i ((totalVertexMatrix ℂ b).symm (P.map (eval (arrowCoords b b ℂ W))) x i)

/-- Every value occurs in some twist at each stable point of the chart. -/
theorem exists_covariantValue (τ : AIdx a b ≃ VIdx a b) (A : CoordRep ℂ Q.Vertex a)
    (B : CoordRep ℂ Q.Vertex b) (hB : IsDimensionStable (leftEulerWeight a) B)
    (hs : schofieldDet τ A B ≠ 0) (T : Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)) :
    ∃ n, CovariantValue a B n T := by
  obtain ⟨M, hM, hg⟩ := exists_principalEval_covariant_matrix τ A B hB hs T
  exact exists_polynomial_covariant_matrix τ A B hs T M hM hg

/-- A normalized copy of the chart section raises the twist by one. -/
theorem CovariantValue.succ (τ : AIdx a b ≃ VIdx a b) {A : CoordRep ℂ Q.Vertex a}
    {B : CoordRep ℂ Q.Vertex b} (hs : schofieldDet τ A B ≠ 0)
    {T : Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)} {n : ℕ} (h : CovariantValue a B n T) :
    CovariantValue a B (n + 1) T := by
  classical
  obtain ⟨P, hp, hg⟩ := h
  let c := schofieldDet τ A B
  let s := C c⁻¹ * schofieldPolyRight τ A
  let ev (W : CoordRep ℂ Q.Vertex b) := eval (arrowCoords b b ℂ W)
  have he (W : CoordRep ℂ Q.Vertex b) :
      (s • P).map (ev W) = (c⁻¹ * schofieldDet τ A W) • P.map (ev W) := by
    ext i j
    change ev W (s * P i j) = (c⁻¹ * schofieldDet τ A W) * ev W (P i j)
    rw [map_mul, show ev W s = _ from (map_mul (ev W) _ _), eval_C, eval_schofieldPolyRight]
  refine ⟨s • P, ?_, ?_⟩
  · rw [he, inv_mul_cancel₀ hs, one_smul]
    exact hp
  · intro W g x
    rw [he, he, schofieldDet_smul_right, map_smul, map_smul]
    funext i
    change (c⁻¹ * (χ_right a g * schofieldDet τ A W)) •
      ((totalVertexMatrix ℂ b).symm (P.map (ev (g • W))) (fun j => g j (x j)) i) =
      χ_right a g ^ (n + 1) • g i ((c⁻¹ * schofieldDet τ A W) •
        ((totalVertexMatrix ℂ b).symm (P.map (ev W)) x i))
    rw [hg W g x, map_smul]
    simp only [smul_smul]
    congr 1
    ring

/-- Once a twist and all subsequent ones give no new values, all
endomorphisms already occur at that twist. -/
theorem covariantValue_of_stabilization (τ : AIdx a b ≃ VIdx a b)
    {A : CoordRep ℂ Q.Vertex a} {B : CoordRep ℂ Q.Vertex b}
    (hB : IsDimensionStable (leftEulerWeight a) B) (hs : schofieldDet τ A B ≠ 0)
    {N : ℕ} (h : ∀ n ≥ N, ∀ T, CovariantValue a B (n + 1) T → CovariantValue a B n T)
    (T : Module.End ℂ (∀ i : Q.Vertex, Fin (b i) → ℂ)) : CovariantValue a B N T := by
  obtain ⟨n, hn⟩ := exists_covariantValue τ A B hB hs T
  rcases le_total n N with hle | hle
  · clear h
    induction hle with
    | refl => exact hn
    | step _ ih => exact ih.succ τ hs
  · induction hle with
    | refl => exact hn
    | step hj ih => exact ih (h _ hj T hn)

end StretchedLRFiniteness.Skeleton
