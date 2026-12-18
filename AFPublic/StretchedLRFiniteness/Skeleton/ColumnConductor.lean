/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MovingCorank
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SingularColumn
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import AFPublic.Shared.RingTheory.MvPolynomial.LocalSmooth
import AFPublic.Shared.RingTheory.MvPolynomial.LocalNode
import AFPublic.Shared.RingTheory.QuotientCotangent
import AFPublic.Shared.RingTheory.DivisorSubring
import Mathlib.Tactic

/-!
# Integral column velocities on a determinant divisor

For `local-lemma-4`, integrality of a scaled velocity gives the local
condition for recovering a polynomial splitting. The same scalar
adjustment must work at all the indicated primes.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction IsLocalRing StretchedLRFiniteness.Skeleton

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ

open Classical in
/-- Each cofactor belongs to the conductor at every tested prime
(`local-lemma-4`). This statement involves no choice of velocity. -/
theorem cofactor_conductor (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) (φ : Poly →+* F) :
    let A := rightSchofieldMatrix τ U
    Irreducible A.det → (∀ r, φ r = 0 ↔ A.det ∣ r) →
    (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    ∀ P : Ideal Poly, P.IsPrime → P.height ≤ 2 → A.det ∈ P →
      (∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
        P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))) →
      ∀ R : Subring F, (∀ x, x ∈ R ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y) →
      ∀ x, ((∀ i j, A.adjugate i j ∈ P) → x ∈ P) → ∀ z, IsIntegral R z → z * φ x ∈ R := by
  intro A hf hker hφ P hp hh ha ho S hS x hx z hz
  obtain ⟨R, π, hπ, hk, he, hR, hloc, hfrac⟩ := φ.exists_divisorSubring hker hφ ha
  have hrs : S = R := Subring.ext fun y ↦ (hS y).trans (hR y).symm
  subst S
  by_cases hs : ∀ i, pderiv i A.det ∈ P
  · have hx' := hx (cofactor_mem_of_singular_prime τ hu hf hh ho ha hs)
    obtain ⟨k, _, _, _, X, Y, Z, u, hX, hsplit⟩ :=
      split_quadratic_of_singular_prime τ hu hf hh ho ha hs
    let g := algebraMap Poly (Localization.AtPrime P)
    have hm : π (g x) ∈ maximalIdeal R := by
      change g x ∈ (maximalIdeal R).comap π
      rw [comap_maximal_of_surjective π hπ,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
      exact Ideal.mem_map_of_mem g hx'
    obtain ⟨q, _, hq⟩ := local_node_conductor hh hf.ne_zero ha hs X Y Z u hX hsplit π hπ hk hz hm
    rw [← he x]
    exact hq ▸ q.property
  · obtain ⟨i, hi⟩ := not_forall.mp hs
    obtain ⟨q, hq⟩ := local_smooth_integral hh hf.ne_zero ha i hi π hπ hk hz
    rw [← hq, ← he x]
    exact R.mul_mem q.property (π _).property

open Classical in
/-- A primitive column and its adjusted velocity over the integral
closures suffice. All conductor conditions follow from the determinant. -/
theorem TrivialColumn.of_integral (τ : AIdx a b ≃ VIdx a b) (U ξ : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) (φ : Poly →+* F) :
    let A := rightSchofieldMatrix τ U
    let J := sourceExtensionBlock τ ξ
    let B := (A.map φ).adjugate
    let D := Matrix.adjugateJet (A.map φ) (J.map φ)
    Irreducible A.det → (∃ c : ℂ, (A.adjugate * J).trace = c • A.det) →
    (∀ r, φ r = 0 ↔ A.det ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    (∀ w v l m : AIdx a b → F, w ≠ 0 → l ≠ 0 → B = Matrix.vecMulVec w l →
      D = Matrix.vecMulVec v l + Matrix.vecMulVec w m →
      ∃ t : F, ∀ P : Ideal Poly, P.IsPrime → P.height ≤ 2 → A.det ∈ P →
        (∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
          P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))) →
        ∀ R : Subring F, (∀ x, x ∈ R ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y) →
        ∃ c : F, c ≠ 0 ∧ (∀ i, IsIntegral R ((c • w) i)) ∧
          (∀ i, IsIntegral R ((c • (v + t • w)) i)) ∧
          ∃ r : AIdx a b → F, (∀ i, IsIntegral R (r i)) ∧ ∑ i, r i * (c • w) i = 1) →
    TrivialColumn a φ A J := by
  intro A J B D hf ht hker hφ h
  apply TrivialColumn.of_scaled τ U ξ hu φ hf ht
  intro w v l m hw hl hB hD
  obtain ⟨t, hreg⟩ := h w v l m hw hl hB hD
  refine ⟨t, ?_⟩
  intro P hp hh ha ho
  obtain ⟨R, π, hπ, hk, he, hR, hloc, hfrac⟩ := φ.exists_divisorSubring hker hφ ha
  obtain ⟨c, hc, hw', hv', r, hr, hsum⟩ := hreg P hp hh ha ho R hR
  let S := (integralClosure R F).toSubring
  refine ⟨S, c, hc, ?_, hw', hv', (fun i ↦ ⟨r i, hr i⟩), hsum⟩
  intro x hx z hz
  change IsIntegral R z at hz
  apply (hR _).mp
  exact cofactor_conductor τ U hu φ hf hker hφ P hp hh ha ho R hR x hx z hz

end Quiver.RepSpace
