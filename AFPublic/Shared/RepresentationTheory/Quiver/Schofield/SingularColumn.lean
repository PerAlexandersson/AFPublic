/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ColumnSplitting
public import AFPublic.Shared.LinearAlgebra.Matrix.DerivationJet
import AFPublic.Shared.RingTheory.MvPolynomial.SingularDerivation
import AFPublic.Shared.RingTheory.MvPolynomial.CoefficientDerivation
import AFPublic.Shared.RingTheory.Derivation.ChartBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Stationarity of the adjugate along the singular primes

For the node argument of `local-lemma-4`, choose the source coordinates
algebraically independent over the rationals. A velocity of this source
then acts by an absolute derivation on the target polynomial ring.
When the projective trace vanishes, this derivation preserves every
singular prime of ambient height two.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- At a transcendental source every extension block is an absolute
derivative of the presentation, fixing the target coordinates. -/
theorem exists_source_coefficient_derivation [∀ i j : Q, Finite (i ⟶ j)]
    (τ : AIdx a b ≃ VIdx a b) (U ξ : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) :
    ∃ δ : Derivation ℤ Poly Poly, (rightSchofieldMatrix τ U).map δ = sourceExtensionBlock τ ξ ∧
      (∀ i, δ (X i) = 0) ∧ ∃ d : Derivation ℤ ℂ ℂ, ∀ c, δ (C c) = C (d c) := by
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  obtain ⟨D, hd⟩ := Derivation.chartEval_surjective hu (arrowCoords a a ℂ ξ)
  have he (i) : D.val (arrowCoords a a ℂ U i) = arrowCoords a a ℂ ξ i := congrFun hd i
  obtain ⟨δ, hc, hx⟩ := exists_coefficient_derivation (σ := RepVar b) D.val
  refine ⟨δ, ?_, hx, D.val, hc⟩
  classical
  refine Matrix.ext fun i j ↦ ?_
  have hzero : arrowCoords b b ℂ (0 : CoordRep ℂ Q b) = 0 := map_zero _
  simp [rightSchofieldMatrix, rightSpecialization, sourceExtensionBlock, diffMatrix_eq_aeval,
    diffMatrixPoly, LinearMap.toMatrix'_apply, matrixDifferential, Pi.single_apply, coords,
    apply_ite, hc, hx, he, hzero]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A source velocity lifts to a derivation fixing the target coordinates. -/
theorem exists_source_derivation [∀ i j : Q, Finite (i ⟶ j)]
    (τ : AIdx a b ≃ VIdx a b) (U ξ : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) :
    ∃ δ : Derivation ℤ Poly Poly, (rightSchofieldMatrix τ U).map δ = sourceExtensionBlock τ ξ ∧
      ∀ i, δ (X i) = 0 := by
  obtain ⟨δ, h, hx, _⟩ := exists_source_coefficient_derivation τ U ξ hu
  exact ⟨δ, h, hx⟩

open Classical in
/-- If the adjugate vanishes along a height-two prime, its first
variation with fixed projective determinant vanishes there as well. -/
theorem adjugate_derivation_mem_singular {A J : PMat}
    (δ : Derivation ℤ Poly Poly) (hJ : A.map δ = J)
    (hf : Irreducible A.det) (ht : ∃ c : ℂ, (A.adjugate * J).trace = c • A.det)
    {P : Ideal Poly} (hp : P.IsPrime) (hh : P.height ≤ 2) (ha : A.det ∈ P)
    (hb : ∀ i j, A.adjugate i j ∈ P) (i j : AIdx a b) :
    δ (A.adjugate i j) ∈ P := by
  have hd : A.det ∣ δ A.det := by
    obtain ⟨c, hc⟩ := ht
    erw [Matrix.derivation_det δ A, hJ, hc, smul_eq_C_mul]
    exact dvd_mul_left _ _
  apply mem_singular_prime_of_tangent hf δ hd hp hh ha _ _ (hb i j)
  intro E
  erw [Matrix.derivation_det E A, Matrix.trace]
  apply Ideal.sum_mem
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun j _ ↦ P.mul_mem_right _ (hb i j)

open Classical in
/-- The derivative over the function field lies entrywise in the
image of the singular prime. No choice of a smooth family is needed. -/
theorem columnJet_mem_singular (τ : AIdx a b ≃ VIdx a b) (U ξ : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U))
    {F : Type} [Field F] (φ : Poly →+* F) :
    let A := rightSchofieldMatrix τ U
    let J := sourceExtensionBlock τ ξ
    Irreducible A.det → (∃ c : ℂ, (A.adjugate * J).trace = c • A.det) →
    ∀ P : Ideal Poly, P.IsPrime → P.height ≤ 2 → A.det ∈ P →
    (∀ i j, A.adjugate i j ∈ P) →
    ∀ i j, ∃ y ∈ P, φ y = Matrix.adjugateJet (A.map φ) (J.map φ) i j := by
  intro A J hf ht P hp hh ha hb i j
  obtain ⟨δ, hJ, _⟩ := exists_source_derivation τ U ξ hu
  refine ⟨_, adjugate_derivation_mem_singular δ hJ hf ht hp hh ha hb i j, ?_⟩
  have he := Matrix.map_derivation_adjugate δ A φ
  erw [show A.map δ = J from hJ] at he
  exact congrFun (congrFun he i) j

variable {F : Type} [Field F]

/-- Elements whose products with the chosen overring are regular at
the original prime form a module over that overring. -/
private def localConductor (φ : Poly →+* F) (P : Ideal Poly) (hp : P.IsPrime)
    (S : Subring F) : Submodule S F where
  carrier := {y | ∀ z ∈ S, ∃ u ∉ P, ∃ x, φ u * (z * y) = φ x}
  zero_mem' := fun _ _ ↦ ⟨1, hp.one_notMem, 0, by simp⟩
  add_mem' := by
    intro x y hx hy z hz
    obtain ⟨u, hu, r, hr⟩ := hx z hz
    obtain ⟨v, hv, s, hs⟩ := hy z hz
    refine ⟨u * v, fun h ↦ (hp.mem_or_mem h).elim hu hv, v * r + u * s, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hr, ← hs]
    ring
  smul_mem' := by
    intro c y hy z hz
    change ∃ u ∉ P, ∃ x, φ u * (z * (c.val * y)) = φ x
    rw [← mul_assoc z]
    exact hy _ (S.mul_mem hz c.property)

open Classical in
/-- It suffices to find one adjustment of the column velocity with
regular scaled coordinates. The overring must send the maximal ideal
into the local ring whenever all cofactors vanish. At the other primes
it must already be contained in the local ring. -/
theorem TrivialColumn.of_scaled (τ : AIdx a b ≃ VIdx a b) (U ξ : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) (φ : Poly →+* F) :
    let A := rightSchofieldMatrix τ U
    let J := sourceExtensionBlock τ ξ
    let B := (A.map φ).adjugate
    let D := Matrix.adjugateJet (A.map φ) (J.map φ)
    Irreducible A.det → (∃ c : ℂ, (A.adjugate * J).trace = c • A.det) →
    (∀ w v l m : AIdx a b → F, w ≠ 0 → l ≠ 0 → B = Matrix.vecMulVec w l →
      D = Matrix.vecMulVec v l + Matrix.vecMulVec w m →
      ∃ t : F, ∀ P : Ideal Poly, P.IsPrime → P.height ≤ 2 → A.det ∈ P →
        (∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
          P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))) →
        ∃ (S : Subring F) (c : F), c ≠ 0 ∧
          (∀ x, ((∀ i j, A.adjugate i j ∈ P) → x ∈ P) →
            ∀ z ∈ S, ∃ u ∉ P, ∃ y, φ u * (z * φ x) = φ y) ∧
          (∀ i, (c • w) i ∈ S) ∧ (∀ i, (c • (v + t • w)) i ∈ S) ∧
          ∃ r : AIdx a b → S, ∑ i, (r i : F) * (c • w) i = 1) →
    TrivialColumn a φ A J := by
  intro A J B D hf ht h
  obtain ⟨δ, hJ, _⟩ := exists_source_derivation τ U ξ hu
  have he : A.adjugate.map φ = B := φ.map_adjugate _
  have he' : (A.adjugate.map δ).map φ = D := by
    erw [Matrix.map_derivation_adjugate δ A φ, show A.map δ = J from hJ]
  unfold TrivialColumn
  dsimp only
  intro w v l m hw hl hB hD
  obtain ⟨t, hreg⟩ := h w v l m hw hl hB hD
  refine ⟨t, ?_⟩
  intro P hp hh ha hO
  obtain ⟨S, c, hc, hS, hwS, hvS, hprim⟩ := hreg P hp hh ha hO
  refine ⟨S, localConductor φ P hp S, c, hc, ?_, ?_, ?_, hwS, hvS, hprim⟩
  · intro y hy
    simpa only [one_mul] using hy 1 S.one_mem
  · intro i j
    change B i j ∈ localConductor φ P hp S
    rw [← he]
    exact hS _ fun hb ↦ hb i j
  · intro i j
    change D i j ∈ localConductor φ P hp S
    rw [← he']
    exact hS _ fun hb ↦ adjugate_derivation_mem_singular δ hJ hf ht hp hh ha hb i j

end Quiver.RepSpace
