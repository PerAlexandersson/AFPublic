/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftSlice
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.LiftTwist
import AFPublic.Shared.LinearAlgebra.Matrix.ScalarBoundary
import AFPublic.Shared.LinearAlgebra.Matrix.SingleAdjugate
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.AffineExtension
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Lifting a regular splitting from the Euler-semistable locus -/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {n : ℕ}

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

open Classical in
/-- At each Euler-semistable target the class of the numerator has
a local lift after division by the denominator. -/
@[expose] def LocallyDivisibleLift (a : Q → ℕ) {b : Q → ℕ}
    (A V : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ))
    (d : MvPolynomial (RepVar b) ℂ) : Prop :=
  ∀ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W →
    ∃ u : MvPolynomial (RepVar b) ℂ, aeval (arrowCoords b b ℂ W) u ≠ 0 ∧
      ∃ S T, u • V = A * S + d • T

open Classical in
/-- A twisted equivariant numerator divisible locally modulo the presentation
is divisible globally modulo the presentation. -/
theorem polynomial_lift_of_semistable (τ : AIdx a b ≃ VIdx a b) (U Y : CoordRep ℂ Q a)
    (hn : 0 < n) (hf : (rightSchofieldMatrix τ U).det ≠ 0)
    (hd : (rightSchofieldMatrix τ Y).det ≠ 0)
    (hc : IsRelPrime (rightSchofieldMatrix τ U).det (rightSchofieldMatrix τ Y).det)
    (V : PMat) (hv : IsTwistedLift τ n V)
    (hloc : LocallyDivisibleLift a (rightSchofieldMatrix τ U) V
      ((rightSchofieldMatrix τ Y).det ^ n)) :
    ∃ S T : PMat, V = rightSchofieldMatrix τ U * S + (rightSchofieldMatrix τ Y).det ^ n • T := by
  apply (Matrix.single_adjugate_mem_pair_iff _ _ hf hc.pow_right V).mp
  intro i j
  by_contra h
  obtain ⟨W, ⟨l, hl⟩, hW⟩ := (hv.numerator U).exists_support τ U Y hn hd hc h
  obtain ⟨u, hu, S, T, he⟩ := hloc W hW
  exact hu (hl u (Matrix.single_adjugate_mem_pair_of_smul_eq _ _ _ he l.1 l.2))

open Classical in
/-- The first-order source deformation is a coboundary whenever its
splitting on one determinant chart extends over all semistable targets. -/
theorem source_coboundary_of_semistable_lift {height : Q → ℕ}
    (hQ : ∀ i j : Q, (i ⟶ j) → height i < height j) (hb : ∀ i, 0 < b i)
    (τ : AIdx a b ≃ VIdx a b) (U Y ξ : CoordRep ℂ Q a)
    (hn : 0 < n) (hf : (rightSchofieldMatrix τ U).det ≠ 0)
    (hd : (rightSchofieldMatrix τ Y).det ≠ 0)
    (hc : IsRelPrime (rightSchofieldMatrix τ U).det (rightSchofieldMatrix τ Y).det)
    (V : PMat) (hv : IsTwistedLift τ n V)
    (hloc : LocallyDivisibleLift a (rightSchofieldMatrix τ U) V
      ((rightSchofieldMatrix τ Y).det ^ n))
    (hs : ∃ W : PMat, (rightSchofieldMatrix τ Y).det ^ n • sourceExtensionBlock τ ξ +
      V * rightSchofieldMatrix τ U = rightSchofieldMatrix τ U * W) :
    ξ ∈ LinearMap.range (homDifferential U U) := by
  have hp := polynomial_lift_of_semistable τ U Y hn hf hd hc V hv hloc
  obtain ⟨P, R, he⟩ := Matrix.boundary_of_scalar_lift _ _ _ _ _ hf hc.pow_right hs hp
  exact Spanning.sourceExtensionBlock_reflects_boundary hQ hb τ U U ξ P R he

end Quiver.RepSpace
