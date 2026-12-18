/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.LogInjection
public import AFPublic.StretchedLRFiniteness.Skeleton.KaehlerRecovery
public import AFPublic.StretchedLRFiniteness.Skeleton.ReciprocalFinitePair
import all AFPublic.StretchedLRFiniteness.Skeleton.KaehlerRecovery
import all AFPublic.StretchedLRFiniteness.Skeleton.FramedLift
import AFPublic.StretchedLRFiniteness.Skeleton.IntegralSource
import AFPublic.StretchedLRFiniteness.Skeleton.InteriorFour
import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThree
import Mathlib.Tactic

/-!
# The scalar rank comparison for both orientations

The remaining estimate for `local-theorem-1` is independent of
self-extension spaces. We bound the rank of logarithmic derivatives
of local column generators by regular forms on the flag field.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver Quiver.RepSpace Quiver.RepSpace.Reduction Derivation

variable {N k I : Type} [Field N] [Field k] [Algebra k N]

open Classical in
/-- Fix the divisor and let derivations act on the coefficients alone.
We compare the resulting scalar classes with forms on one flag field. -/
def LogRankBound (p : Pair) (k : Type) [Field k] [Algebra k N] (z : I → N) : Prop :=
  ∀ (τ : AIdx p.source p.target ≃ VIdx p.source p.target)
    (U : CoordRep ℂ p.quiver.Vertex p.source),
    AlgebraicIndependent ℚ (arrowCoords p.source p.source ℂ U) →
    IsStable (eulerWeightRight p.target) U →
    let A := rightSchofieldMatrix τ U
    Irreducible A.det →
    ∀ (F : Type) [Field F] [Algebra ℂ F] (φ : MvPolynomial (RepVar p.target) ℂ →+* F)
      (hC : ∀ c : ℂ, φ (C c) = algebraMap ℂ F c),
      (∀ r, φ r = 0 ↔ A.det ∣ r) → (∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a) →
      let B := (A.map φ).adjugate
      ∀ (j : AIdx p.source p.target) (c : ColumnPlace p.source φ A.det → F),
        (fun i ↦ B i j) ≠ 0 → ColumnPlace.Primitive (fun i ↦ B i j) c →
        ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
          (δ : E →ₗ[ℂ] Derivation ℤ F F),
          (∀ v, (∀ i, δ v (φ (X i)) = 0) ∧ ∃ d : Derivation ℤ ℂ ℂ,
            ∀ x, δ v (algebraMap ℂ F x) = algebraMap ℂ F (d x)) →
          let κ := (logClass ℂ ColumnPlace.R (ColumnPlace.constants hC) c).comp δ
          HasFlagDifferentials k z (Module.finrank ℂ (LinearMap.range κ)) 0

/-- Only the image of the scalar class map needs to be bounded. -/
theorem LogRankBound.differentials {p : Pair} {z : I → N}
    (h : LogRankBound p k z) (hp : p.IsReduced) (hLR : HasLRSubpairRealizations p) :
    HasFlagDifferentials k z p.sourceDegree (p.coeff - 1) := by
  classical
  obtain ⟨τ, U, hu, hs, hf, _⟩ := exists_integral_source hp hLR hp.1.2.1
  let A := rightSchofieldMatrix τ U
  let J : Ideal (MvPolynomial (RepVar p.target) ℂ) := Ideal.span {A.det}
  let _ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  let F := PrimeFunctionField J
  let φ := primeGenericPointHom J
  let _ : Algebra ℂ F := (φ.comp C).toAlgebra
  have hC (c : ℂ) : φ (C c) = algebraMap ℂ F c := rfl
  have hker (r) : φ r = 0 ↔ A.det ∣ r :=
    (primeGenericPoint_eq_zero_iff J r).trans Ideal.mem_span_singleton
  obtain ⟨j, c, dp, δ, hj, hc, hδ, _, hdeg⟩ :=
    exists_log_injection hp τ U hu φ hC hf hker (exists_fraction J)
  obtain ⟨n, ω, hn, hi, hω⟩ :=
    h τ U hu hs hf F φ hC hker (exists_fraction J) j c hj hc _ δ hδ
  rw [zero_add] at hn
  exact ⟨n, ω, hdeg.trans (Nat.add_le_add_left hn _), hi, hω⟩

/-- The outstanding scalar rank estimates at the two terminal flag fields. -/
def LogRecovery : Prop :=
  ∀ (Q : FiniteAcyclicQuiver) (a b c : Q.Vertex → ℕ),
    let p : Pair := ⟨Q, a + b, b + c⟩
    TerminalPresentation p → p.IsReduced → 4 ≤ p.coeff → HasLRSubpairRealizations p →
    InteriorRank p a b c →
    ∀ (N k : Type) [Field N] [Algebra ℂ N] [Field k] [CharZero k] [Algebra k N]
      [Algebra ℂ k] [IsScalarTower ℂ k N]
      [Algebra.EssFiniteType k N] [Fact (algebraicClosure k N = ⊥)]
      (z : ChartVar a b → N) (w : ChartVar b c → N),
      FlagDirections (relative k N) z w →
      ∀ (x : RepVar p.source → k) (y : RepVar p.target → k),
      AlgebraicIndependent ℂ (Sum.elim x y) →
      algebraMap k N ∘ x = chartMap z → algebraMap k N ∘ y = chartMap w →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (Sum.elim x y))) k →
      LogRankBound p k z ∧ LogRankBound (reciprocalPair p) k w

/-- The scalar rank estimates give the degree comparisons on the two flag fields. -/
theorem LogRecovery.kaehler (h : LogRecovery) : KaehlerRecovery := by
  intro Q a b c p hterm hp hk hLR hr N k _ _ _ _ _ _ _ _ _ z w hd x y hi hx hy ha
  obtain ⟨hz, hw⟩ := h Q a b c hterm hp hk hLR hr N k z w hd x y hi hx hy ha
  refine ⟨hz.differentials hp hLR, ?_⟩
  simpa only [reciprocalPair_sourceDegree, reciprocalPair_coeff] using
    hw.differentials (reciprocalPair_reduced p hp) hLR.reciprocal

end StretchedLRFiniteness.Skeleton
