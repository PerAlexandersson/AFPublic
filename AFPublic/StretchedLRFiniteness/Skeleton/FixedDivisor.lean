/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.Defs
public import AFPublic.Shared.RepresentationTheory.Quiver.SelfExtensionVelocity
public import AFPublic.Shared.RingTheory.Derivation.ChartBound
import AFPublic.Shared.LinearAlgebra.ProjectiveKernel
import AFPublic.Shared.RingTheory.Derivation.ProjectiveVariation
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.FactorSplitRank
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RingTheory.MvPolynomial.EvaluationBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Deformations in the fiber of the projective determinant map

In `local-theorem-1` we measure infinitesimal variations of the source
up to vertex base change. We work directly at the generic point.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace Derivation Module

variable {Q : FiniteAcyclicQuiver} {s t : Q.Vertex → ℕ} {k : Type} [Field k] [Algebra ℂ k]

/-- A family of complex derivations fixing the projective determinant
and giving independent classes modulo infinitesimal base change. -/
structure FixedDivisor (x : RepVar s → k) (P : MvPolynomial (RepVar s ⊕ RepVar t) ℂ)
    {R : Type} (D : R → Derivation ℤ k k) : Prop where
  relative : ∀ i, D i ∈ Derivation.relative ℂ k
  independent : LinearIndependent k (fun i ↦
    extensionVelocity ((arrowCoords s s k).symm x) (fun j ↦ D i (x j)))
  fixed : ∀ i, ∃ c : k, ∀ y : RepVar t → k, (∀ j, D i (y j) = 0) →
    D i (aeval (Sum.elim x y) P) = c * aeval (Sum.elim x y) P

/-- At most one less than the number of sections is lost by fixing
their projective values. -/
theorem exists_fixed_divisor {n : ℕ} (hs : s ≠ 0)
    (x : RepVar s → k) (hx : AlgebraicIndependent ℂ x)
    (P : MvPolynomial (RepVar s ⊕ RepVar t) ℂ)
    (f : Fin n → MvPolynomial (RepVar s) ℂ) (g : Fin n → MvPolynomial (RepVar t) ℂ)
    (hf : ∃ i, f i ≠ 0) (he : P = ∑ i, rename Sum.inl (f i) * rename Sum.inr (g i)) :
    ∃ (R : Type) (_ : Fintype R) (D : R → Derivation ℤ k k),
      FixedDivisor x P D ∧ (srcDeg s).toNat ≤ n - 1 + Fintype.card R := by
  let A := (arrowCoords s s k).symm x
  let q := (extensionVelocity A).comp (chartEval (relative ℂ k) x)
  have hq : Function.Surjective q :=
    (extensionVelocity_surjective A).comp (chartEval_surjective hx)
  let v : Fin n → k := fun i ↦ aeval x (f i)
  have hv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := hf
    exact fun h ↦ hi ((algebraicIndependent_iff.mp hx) _ (congrFun h i))
  obtain ⟨R, _, u, hu, hc, hr⟩ :=
    q.exists_projective_kernel hq (chartEval (relative ℂ k) v) v hv
  rw [Fintype.card_fin] at hr
  refine ⟨R, inferInstance, fun i ↦ (u i).val, ⟨fun i ↦ (u i).property, hu, ?_⟩,
    (euler_le_selfExt A hs).trans hr⟩
  intro i
  obtain ⟨c, h⟩ := hc i
  refine ⟨c, fun y hy ↦ ?_⟩
  rw [he]
  exact sum_products_variation x f g _ (u i).property c (fun j ↦ congrFun h j) y hy

/-- The projective determinant fibers on both sides have enough independent
self-extension directions to account for the two degree defects. -/
theorem fixed_divisor_directions (p : Pair) (hp : p.IsReduced) (hk : 4 ≤ p.coeff)
    (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (x : RepVar p.source → k) (y : RepVar p.target → k)
    (hx : AlgebraicIndependent ℂ x) (hy : AlgebraicIndependent ℂ y) :
    (∃ (R : Type) (_ : Fintype R) (D : R → Derivation ℤ k k),
      FixedDivisor x (determinantPolynomial τ) D ∧
        p.sourceDegree ≤ p.coeff - 1 + Fintype.card R) ∧
    ∃ (R : Type) (_ : Fintype R) (D : R → Derivation ℤ k k),
      FixedDivisor y (rename Sum.swap (determinantPolynomial τ)) D ∧
        p.targetDegree ≤ p.coeff - 1 + Fintype.card R := by
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  obtain ⟨hl, hr, _, _⟩ := factorDeterminantalSpanningInput_of_globalSpanning hDW p hp τ
  obtain ⟨U, V, he⟩ := exists_evaluation_bases (determinantPolynomial τ)
    ((sourceEvaluationSpan_determinantPolynomial τ).trans hl)
    ((targetEvaluationSpan_determinantPolynomial τ).trans hr)
  let f : Fin p.coeff → MvPolynomial (RepVar p.source) ℂ := fun i ↦ (U i).val
  let g : Fin p.coeff → MvPolynomial (RepVar p.target) ℂ := fun i ↦ (V i).val
  let i : Fin p.coeff := ⟨0, by lia⟩
  have hf : f i ≠ 0 := fun h ↦ U.ne_zero i (Subtype.ext h)
  have hg : g i ≠ 0 := fun h ↦ V.ne_zero i (Subtype.ext h)
  refine ⟨exists_fixed_divisor hp.2.2.2.1.1 x hx _ f g ⟨i, hf⟩ he,
    exists_fixed_divisor hp.2.2.2.2.1.1 y hy _ g f ⟨i, hg⟩ ?_⟩
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, rename_rename, rename_rename, mul_comm]
  rfl

end StretchedLRFiniteness.Skeleton
