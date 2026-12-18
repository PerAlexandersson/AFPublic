/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.ScalarPathComplex
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathCochainKernel
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.PathGaugeMatrices

/-!
# The actual scalar-extended gamma is the weighted path cochain map

## Main declarations

* `scalarPathGammaCoordinates`
* `scalarPathGammaCochains`

Worksheet A7, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the path-dual injective and determinant-comparison steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct
open Reduction

variable {k Q I J S : Type} [Field k] [Quiver.{0} Q]
variable {R : Type*} [CommRing R] [Algebra k R]
variable (v : I → Q) (w : J → Q) [DecidableEq I] [Finite I] [Finite J]
  [∀ x b, Finite (Path x (v b))] [∀ x b, Finite (Path x (w b))]

/-- Scalar extension of one fixed reverse path map has the same path-concatenation formula. -/
theorem scalarPathSummandCoordinates (b : I) (a : J) (p : Path (v b) (w a))
    (x : Q) (z : R ⊗[k] (∀ a, Path x (w a) → k)) :
    scalarPathCoordinates v x (((pathInjectiveSummandMap v w b a p).val x).baseChange R z) =
      Pi.single b (fun q ↦ scalarPathCoordinates w x z a (q.comp p)) := by
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    rw [LinearMap.baseChange_tmul]
    funext t q
    rw [scalarPathCoordinates_tmul]
    by_cases h : t = b
    · subst t
      rw [Pi.single_eq_same, scalarPathCoordinates_tmul]
      change r * algebraMap k R
        ((Pi.single (M := fun t ↦ Path x (v t) → k) b
          (fun q ↦ z a (q.comp p))) b q) = _
      rw [Pi.single_eq_same]
    · change r * algebraMap k R
        ((Pi.single (M := fun t ↦ Path x (v t) → k) b
          (fun q ↦ z a (q.comp p))) t q) = _
      simp [Pi.single_eq_of_ne h]
  | add z t hz ht =>
    rw [map_add, map_add, hz, ht, map_add]
    exact (Pi.single_add (f := fun t ↦ Path x (v t) → R) b
      (fun q : Path x (v b) ↦ scalarPathCoordinates w x z a (q.comp p))
      (fun q : Path x (v b) ↦ scalarPathCoordinates w x t a (q.comp p))).symm

variable [Fintype S]

/-- Scalar extension of the actual fixed gamma is the weighted sum of its path operators. -/
theorem scalarPathGammaCoordinates (source : S → I) (target : S → J)
    (p : ∀ s, Path (v (source s)) (w (target s))) (c : S → k)
    (x : Q) (z : R ⊗[k] (∀ a, Path x (w a) → k)) :
    scalarPathCoordinates v x
      (((pathInjectiveGamma v w source target p c).val x).baseChange R z) =
      ∑ s, algebraMap k R (c s) • Pi.single (source s)
        (fun q ↦ scalarPathCoordinates w x z (target s) (q.comp (p s))) := by
  let Φ := LinearMap.baseChangeHom k R (∀ a, Path x (w a) → k) (∀ b, Path x (v b) → k)
  have he : (pathInjectiveGamma v w source target p c).val x =
      ∑ s, c s • (pathInjectiveSummandMap v w (source s) (target s) (p s)).val x := by
    ext z
    simp [pathInjectiveGamma]
  change scalarPathCoordinates v x (Φ _ z) = _
  rw [he, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul]
  change scalarPathCoordinates v x
    (c s • (((pathInjectiveSummandMap v w (source s) (target s) (p s)).val x).baseChange R z)) = _
  have hs : scalarPathCoordinates v x
      (c s • (((pathInjectiveSummandMap v w (source s) (target s) (p s)).val x).baseChange R z)) =
      c s • scalarPathCoordinates v x
        (((pathInjectiveSummandMap v w (source s) (target s) (p s)).val x).baseChange R z) :=
    (scalarPathCoordinates v x).map_smul_of_tower _ _
  rw [hs, scalarPathSummandCoordinates]
  exact (IsScalarTower.algebraMap_smul R (c s) _).symm

/-- The actual scalar Hom map is the weighted path cochain map, for arbitrary cochains. -/
theorem scalarPathGammaCochains (a : Q → ℕ) (source : S → I) (target : S → J)
    (p : ∀ s, Path (v (source s)) (w (target s))) (c : S → k)
    (f : ScalarHomC0 (k := k) (R := R) a (fun x ↦ ∀ b, Path x (w b) → k)) :
    scalarPathC0Equiv a v (scalarHomPost0 (pathInjectiveGamma v w source target p c).val f) =
      ∑ s, algebraMap k R (c s) • Pi.single (source s)
        (pathVertexCochainMap (p s) (scalarPathC0Equiv a w f (target s))) := by
  funext b x q
  apply (Pi.basisFun R (Fin (a x))).ext
  intro t
  rw [Pi.basisFun_apply, scalarPathC0Equiv_single]
  change scalarPathCoordinates v x
    (((pathInjectiveGamma v w source target p c).val x).baseChange R (f x t)) b q = _
  rw [scalarPathGammaCoordinates]
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : b = source s
  · subst b
    simp only [Pi.single_eq_same, smul_eq_mul]
    change algebraMap k R (c s) * scalarPathCoordinates w x (f x t)
      (target s) (q.comp (p s)) = algebraMap k R (c s) *
        scalarPathC0Equiv a w f (target s) x (q.comp (p s)) (Pi.single t 1)
    rw [scalarPathC0Equiv_single]
  · simp [Pi.single_eq_of_ne h]

end Quiver.RepSpace.Spanning
