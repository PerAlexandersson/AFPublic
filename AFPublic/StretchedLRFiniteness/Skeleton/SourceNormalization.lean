/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.MovingCorank
public import AFPublic.Shared.RingTheory.NormalizedVelocity
import AFPublic.Shared.RingTheory.DivisorSubring
import AFPublic.Shared.RingTheory.DivisorDimension
import AFPublic.Shared.RingTheory.LocalDivisorDerivative
import AFPublic.Shared.RingTheory.MvPolynomial.LocalSmooth
import AFPublic.Shared.RingTheory.MvPolynomial.LocalNode
import AFPublic.Shared.RingTheory.MvPolynomial.SingularDerivation
import AFPublic.Shared.LinearAlgebra.Matrix.DerivationJet
import Mathlib.Tactic

/-!
# Source derivations preserve each local normalization

For `local-lemma-4`, the absolute derivation need only preserve the
divisor equation up to a multiple. At its singular primes every
absolute derivative of the equation belongs to the prime.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction IsLocalRing

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ} {F : Type} [Field F]

local notation "Poly" => MvPolynomial (RepVar b) ℂ

open Classical in
/-- Each normalization is principal and stable under every induced
derivation of the divisor field. -/
theorem normalized_source_derivation (τ : AIdx a b ≃ VIdx a b) (U : CoordRep ℂ Q a)
    (hu : AlgebraicIndependent ℚ (arrowCoords a a ℂ U)) (φ : Poly →+* F)
    (D : Derivation ℤ Poly Poly) (δ : Derivation ℤ F F)
    (he : ∀ a, δ (φ a) = φ (D a)) :
    let A := rightSchofieldMatrix τ U
    Irreducible A.det → (∀ r, φ r = 0 ↔ A.det ∣ r) →
    (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) → A.det ∣ D A.det →
    ∀ P : Ideal Poly, P.IsPrime → P.height ≤ 2 → A.det ∈ P →
      (∃ W : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) W ∧
        P ≤ RingHom.ker (eval (arrowCoords b b ℂ W))) →
      ∀ R : Subring F, (∀ x, x ∈ R ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y) →
      IsFractionRing R F ∧ IsPrincipalIdealRing (integralClosure R F) ∧
        ∀ z : F, IsIntegral R z → IsIntegral R (δ z) := by
  intro A hf hker hφ hd P hp hh ha ho R hR
  obtain ⟨S, π, hπ, hk, hg, hS, hloc, hfrac⟩ := φ.exists_divisorSubring hker hφ ha
  have hrs : R = S := Subring.ext fun x ↦ (hR x).trans (hS x).symm
  subst R
  let L := Localization.AtPrime P
  let g := algebraMap Poly L
  have : IsNoetherianRing S := isNoetherianRing_of_surjective L S π hπ
  have hdim : ringKrullDim L ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P L]
    have h := WithBot.coe_le_coe.mpr hh
    simpa only [← one_add_one_eq_two, WithBot.coe_add, WithBot.coe_one] using h
  have hne : g A.det ≠ 0 := (map_ne_zero_iff g
    (IsLocalization.injective L P.primeCompl_le_nonZeroDivisors)).mpr hf.ne_zero
  have hz : π (g A.det) = 0 := Subtype.ext ((hg _).trans ((hker _).mpr (dvd_refl _)))
  obtain ⟨hδ, hstable⟩ := D.local_divisor δ φ he S hS π hπ hg
  refine ⟨hfrac, normalized_velocity S (π.ringKrullDim_le_one_of_divisor hπ hdim hne hz) δ hδ ?_⟩
  by_cases hs : ∀ i, pderiv i A.det ∈ P
  · obtain ⟨k, _, _, _, X, Y, Z, u, hX, hsplit⟩ :=
      split_quadratic_of_singular_prime τ hu hf hh ho ha hs
    refine Or.inr ⟨fun _ h _ hm ↦
      local_node_conductor hh hf.ne_zero ha hs X Y Z u hX hsplit π hπ hk h hm, ?_⟩
    apply hstable
    apply mem_singular_prime_of_tangent hf D hd hp hh ha
    intro E
    have hb := cofactor_mem_of_singular_prime τ hu hf hh ho ha hs
    erw [Matrix.derivation_det E A, Matrix.trace]
    apply Ideal.sum_mem
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ ↦ P.mul_mem_right _ (hb i j)
  · obtain ⟨i, hi⟩ := not_forall.mp hs
    refine Or.inl fun z h ↦ ?_
    obtain ⟨q, hq⟩ := local_smooth_integral hh hf.ne_zero ha i hi π hπ hk h
    exact hq ▸ q.property

end StretchedLRFiniteness.Skeleton
