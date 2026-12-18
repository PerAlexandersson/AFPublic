/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.SourceNormalization
import AFPublic.StretchedLRFiniteness.Skeleton.ColumnConductor
import AFPublic.Shared.LinearAlgebra.Matrix.DivisorAdjugate
import AFPublic.Shared.RingTheory.DivisorSubring
import AFPublic.Shared.RingTheory.DivisorDimension
import AFPublic.Shared.RingTheory.FiniteConductor
import AFPublic.Shared.RingTheory.PrimitiveUnit
import Mathlib.Tactic

/-!
# Local generators of a determinant column

For `local-theorem-1` we measure the scalar obstruction on the
normalizations at the primes visible from the semistable locus.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ

/-- A local ring at one of the tested primes of the divisor. -/
structure ColumnPlace (a : Q → ℕ) {b : Q → ℕ} (φ : MvPolynomial (RepVar b) ℂ →+* F)
    (f : MvPolynomial (RepVar b) ℂ) where
  P : Ideal (MvPolynomial (RepVar b) ℂ)
  prime : P.IsPrime
  height : P.height ≤ 2
  mem : f ∈ P
  visible : ∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
    P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))
  R : Subring F
  local_eq : ∀ x, x ∈ R ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y

namespace ColumnPlace

variable {φ : MvPolynomial (RepVar b) ℂ →+* F} {f : MvPolynomial (RepVar b) ℂ}
  {I : Type} [Fintype I]

/-- Every local ring contains the image of the coefficients. -/
theorem constants [Algebra ℂ F] (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c)
    (p : ColumnPlace a φ f) (c : ℂ) : algebraMap ℂ F c ∈ p.R := by
  apply (p.local_eq _).mpr
  refine ⟨1, fun h ↦ p.prime.ne_top ((Ideal.eq_top_iff_one p.P).mpr h), C c, ?_⟩
  rw [map_one, one_mul, hC]

/-- A common rational vector rescaled to a primitive generator on
each normalization. The rescaling does not depend on a velocity. -/
@[expose] def Primitive (w : I → F) (c : ColumnPlace a φ f → F) : Prop :=
  ∀ p : ColumnPlace a φ f, c p ≠ 0 ∧ (∀ i, IsIntegral p.R (c p * w i)) ∧
    ∃ r : I → F, (∀ i, IsIntegral p.R (r i)) ∧ ∑ i, r i * (c p * w i) = 1

open Classical in
/-- A nonzero cofactor clears the normalization at every place. Thus it is
finite over the local ring and principal by the dimension bound. -/
theorem exists_primitive (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) (φ : Poly →+* F) :
    let A := rightSchofieldMatrix τ U
    Irreducible A.det → (∀ r, φ r = 0 ↔ A.det ∣ r) →
    (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
    ∀ w : I → F, w ≠ 0 → ∃ c : ColumnPlace a φ A.det → F, Primitive w c := by
  intro A hf hker hφ w hw
  have hex (p : ColumnPlace a φ A.det) :
      ∃ c : F, c ≠ 0 ∧ (∀ i, IsIntegral p.R (c * w i)) ∧
        ∃ r : I → F, (∀ i, IsIntegral p.R (r i)) ∧ ∑ i, r i * (c * w i) = 1 := by
    have hp := p.prime
    obtain ⟨R, π, hπ, _, hg, hR, hloc, hfrac⟩ := φ.exists_divisorSubring hker hφ p.mem
    rw [show p.R = R from Subring.ext fun x ↦ (p.local_eq x).trans (hR x).symm]
    let L := Localization.AtPrime p.P
    let g := algebraMap Poly L
    have : IsNoetherianRing R := isNoetherianRing_of_surjective L R π hπ
    have hdim : ringKrullDim L ≤ 2 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.P L]
      have h := WithBot.coe_le_coe.mpr p.height
      simpa only [← one_add_one_eq_two, WithBot.coe_add, WithBot.coe_one] using h
    have hne : g A.det ≠ 0 := (map_ne_zero_iff g
      (IsLocalization.injective L p.P.primeCompl_le_nonZeroDivisors)).mpr hf.ne_zero
    have hz : π (g A.det) = 0 := Subtype.ext ((hg _).trans ((hker _).mpr (dvd_refl _)))
    have hn : A.adjugate.map φ ≠ 0 := by
      rw [show A.adjugate.map φ = (A.map φ).adjugate from φ.map_adjugate _]
      exact Matrix.map_adjugate_ne_zero_of_irreducible A hf φ hker
    obtain ⟨i, j, hij⟩ : ∃ i j, φ (A.adjugate i j) ≠ 0 := by
      by_contra! h
      exact hn (Matrix.ext h)
    have hunit : π (g (A.adjugate i j)) ≠ 0 :=
      fun h ↦ hij ((hg _).symm.trans (congrArg Subtype.val h))
    have : Module.Finite R (integralClosure R F) := by
      apply finite_integralClosure_of_conductor hunit
      intro z h
      have hm := cofactor_conductor τ U hu φ hf hker hφ p.P hp p.height p.mem p.visible
        R hR _ (fun h ↦ h i j) z h
      exact ⟨⟨_, hm⟩, congrArg (z * ·) (hg _).symm⟩
    have : IsPrincipalIdealRing (integralClosure R F) :=
      principal_integralClosure_of_local (π.ringKrullDim_le_one_of_divisor hπ hdim hne hz)
    exact exists_primitive_integral w hw
  exact Classical.axiomOfChoice hex

/-- Two local primitive generators give the same logarithmic derivative
modulo integral elements whenever the derivation preserves the normalization. -/
theorem Primitive.log_sub {w : I → F} {c d : ColumnPlace a φ f → F}
    (hc : Primitive w c) (hd : Primitive w d) (δ : Derivation ℤ F F)
    (p : ColumnPlace a φ f) (hδ : ∀ x : F, IsIntegral p.R x → IsIntegral p.R (δ x)) :
    IsIntegral p.R (δ (c p) / c p - δ (d p) / d p) := by
  obtain ⟨hc₀, hci, hr⟩ := hc p
  obtain ⟨hd₀, hdi, hs⟩ := hd p
  exact δ.primitive_log_sub hδ w hc₀ hd₀ hci hdi hr hs

end ColumnPlace

end StretchedLRFiniteness.Skeleton
