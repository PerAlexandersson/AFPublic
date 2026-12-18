/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathInjectiveMatrix
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Nonzero path determinants give surjective injective maps

## Main declarations

* `exists_nonsingular_path_specialization`
* `pathInjectiveGamma_hom_surjective`
* `pathInjectiveGamma_surjective_of_det_ne_zero`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open Reduction Matrix MvPolynomial

variable {k Q S I J : Type} [Field k] [Quiver.{0} Q] (a : Q → ℕ)
  (D : PathStrandData a S I J) [Fintype S] [DecidableEq S]

/-- A nonzero path determinant has a nonsingular actual matrix specialization over an
infinite field. This uses polynomial evaluation, without an algebraic-geometric input. -/
theorem exists_nonsingular_path_specialization [Infinite k] (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :
    ∃ A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) k,
      Matrix.det (evaluatedPathMatrix a D c A) ≠ 0 := by
  have hx : ∃ x : RepVar a → k, eval x (Matrix.det (specializedPathMatrix a D c)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    refine MvPolynomial.funext fun x ↦ ?_
    simpa only [map_zero] using h x
  obtain ⟨x, hx⟩ := hx
  let A (i j : Q) (e : i ⟶ j) : Matrix (Fin (a j)) (Fin (a i)) k :=
    fun r t ↦ x ⟨⟨i, j, e⟩, r, t⟩
  refine ⟨A, ?_⟩
  have he : Matrix.det (evaluatedPathMatrix a D c A) =
      eval x (Matrix.det (specializedPathMatrix a D c)) := by
    change Matrix.det ((specializedPathMatrix a D c).map (eval x)) = _
    exact ((eval x).map_det _).symm
  exact he ▸ hx

variable [DecidableEq I] [Finite I] [Finite J]

/-- Nonsingularity of the evaluated path matrix makes the actual Hom map surjective. -/
theorem pathInjectiveGamma_hom_surjective (c : S → k)
    (A : ∀ i j : Q, (i ⟶ j) → Matrix (Fin (a j)) (Fin (a i)) k)
    (hdet : Matrix.det (evaluatedPathMatrix a D c A) ≠ 0) :
    Function.Surjective (postcomposeHom (fun x y e ↦ (A x y e).mulVecLin)
      (pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c)) := by
  let ρ : CoordRep k Q a := fun x y e ↦ (A x y e).mulVecLin
  let eS := pathInjectiveHomCoordinates (k := k) a D.sourceVertex
    (PathStrandData.sourceCoordinateEquiv a D) ρ
  let eT := pathInjectiveHomCoordinates (k := k) a D.targetVertex
    (PathStrandData.targetCoordinateEquiv a D) ρ
  have hM : Function.Surjective (evaluatedPathMatrix a D c A).transpose.mulVec := by
    apply Matrix.mulVec_surjective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  intro f
  obtain ⟨z, hz⟩ := hM (eS f)
  refine ⟨eT.symm z, eS.injective ?_⟩
  have hc := pathInjectiveGamma_coordinates a D c A (eT.symm z)
  change eS _ = (evaluatedPathMatrix a D c A).transpose *ᵥ eT (eT.symm z) at hc
  rw [eT.apply_symm_apply] at hc
  exact hc.trans hz

/-- The nonzero path determinant gives a genuinely surjective fixed injective map.
Sincerity is used only in the hereditary Euler detection theorem. -/
theorem pathInjectiveGamma_surjective_of_det_ne_zero [Infinite k]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] {height : Q → ℕ}
    (hQ : IsAcyclicBy height) (ha : ∀ i, 0 < a i) (c : S → k)
    (hn : Matrix.det (specializedPathMatrix a D c) ≠ 0) :
    ∀ i, Function.Surjective
      ((pathInjectiveGamma D.sourceVertex D.targetVertex D.source D.target D.path c).val i) := by
  classical
  let _ : ∀ x b, Finite (Path x (D.sourceVertex b)) :=
    fun x b ↦ finite_paths_of_height hQ x (D.sourceVertex b)
  let _ : ∀ x b, Finite (Path x (D.targetVertex b)) :=
    fun x b ↦ finite_paths_of_height hQ x (D.targetVertex b)
  obtain ⟨A, hA⟩ := exists_nonsingular_path_specialization a D c hn
  apply injectiveMap_surjective_of_sincere_hom_surjective hQ ha
    (fun x y e ↦ (A x y e).mulVecLin)
  · intro b B
    exact pathInjectiveSum_ext_subsingleton D.targetVertex B
  · intro b B
    exact pathInjectiveSum_ext_subsingleton D.sourceVertex B
  · exact pathInjectiveGamma_hom_surjective a D c A hA

end Quiver.RepSpace.Spanning
