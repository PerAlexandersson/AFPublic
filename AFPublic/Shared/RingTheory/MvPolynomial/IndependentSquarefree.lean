/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RingTheory.MvPolynomial.ComplexEmbedding
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

/-! # Squarefree fibers at independent coordinates -/

public section

namespace MvPolynomial

variable {k K σ τ : Type} [Field k] [Field K]

/-- Simple factors involving the first variables suffice for a squarefree
fiber over the second function field. -/
theorem squarefree_genericRight_of_simple {P : MvPolynomial (σ ⊕ τ) k}
    (hn : P ≠ 0) (hs : ∀ q, Irreducible q → ¬ IsUnit (genericRight q) → ¬ q * q ∣ P) :
    Squarefree (genericRight P) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hn rfl).elim
  | unit P hu => exact (hu.map genericRight).squarefree
  | mul P q hp hq ih =>
    rw [map_mul, squarefree_mul_iff]
    have h := ih hp (fun f hf hu hd => hs f hf hu (hd.trans (dvd_mul_left P q)))
    by_cases hu : IsUnit (genericRight q)
    · exact ⟨hu.isRelPrime_left, hu.squarefree, h⟩
    refine ⟨isRelPrime_genericRight (hq.isRelPrime_iff_not_dvd.mpr ?_),
      (irreducible_genericRight hq hu).squarefree, h⟩
    exact fun hd => hs q hq hu (mul_dvd_mul_left q hd)

/-- In characteristic zero, extension of coefficients preserves and
reflects squarefreeness of multivariate polynomials. -/
theorem squarefree_map_iff_of_charZero [CharZero k] (φ : k →+* K)
    (P : MvPolynomial σ k) : Squarefree (map φ P) ↔ Squarefree P := by
  refine ⟨fun hs f h ↦ ?_, ?_⟩
  · have hu := hs (map φ f) (by rw [← map_mul]; exact map_dvd _ h)
    obtain ⟨u, hunit, he⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have heq : φ (f.coeff 0) = u := by rw [← coeff_map, he, coeff_zero_C]
    have hf : f = C (f.coeff 0) :=
      map_injective _ φ.injective (by rw [he, map_C, heq])
    exact hf.symm ▸ (isUnit_iff_ne_zero.mpr (fun hz =>
      hunit.ne_zero (by rw [← heq, hz, map_zero]))).map C
  · induction P using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun hs => (hs.ne_zero rfl).elim
    | unit P hu => exact fun _ => (hu.map (map φ)).squarefree
    | mul P q _ hq ih =>
      rw [squarefree_mul_iff, map_mul, squarefree_mul_iff]
      rintro ⟨hr, _, hs⟩
      refine ⟨isRelPrime_map_of_field φ hq.ne_zero hr, ?_, ih hs⟩
      obtain ⟨s, hn⟩ := exists_not_dvd_pderiv hq
      have hc := isRelPrime_map_of_field φ hq.ne_zero (hq.isRelPrime_iff_not_dvd.mpr hn)
      intro f hf
      apply hc ((dvd_mul_right f f).trans hf)
      rw [← pderiv_map]
      obtain ⟨g, hg⟩ := hf
      rw [hg, pderiv_mul, pderiv_mul]
      exact dvd_add (dvd_mul_of_dvd_left
        (dvd_add (dvd_mul_left f _) (dvd_mul_right f _)) _)
          (dvd_mul_of_dvd_left (dvd_mul_left f _) _)

private theorem map_generic_integer (P : MvPolynomial (σ ⊕ τ) ℤ)
    (j : MvPolynomial τ ℚ →+* k) (hj : Function.Injective j) :
    let φ := IsFractionRing.lift (K := FractionRing (MvPolynomial τ ℚ)) (g := j) hj
    map φ (genericRight (map (Int.castRingHom ℚ) P)) =
      eval₂Hom (Int.castRingHom (MvPolynomial σ k))
        (Sum.elim X (fun i => C (j (X i)))) P := by
  intro φ
  rw [genericRight_eq_eval₂, eval₂Hom_map_hom, map_eval₂Hom]
  refine eval₂Hom_congr (Subsingleton.elim _ _) ?_ rfl
  · funext i
    rcases i with i | i
    · simp
    · simp only [Sum.elim_inr, map_C]
      exact congrArg C (IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial τ ℚ))
        (g := j) hj (X i))

/-- An integral polynomial specialized at independent coordinates over
the rationals inherits squarefreeness from the generic fiber. -/
theorem squarefree_specializeRight_of_independent [CharZero k]
    (P : MvPolynomial (σ ⊕ τ) ℤ) (y : τ → k)
    (hy : Function.Injective (aeval (R := ℚ) y))
    (hs : Squarefree (genericRight (map (Int.castRingHom k) P))) :
    Squarefree (specializeRight y (map (Int.castRingHom k) P)) := by
  let K := FractionRing (MvPolynomial τ k)
  let j := (algebraMap (MvPolynomial τ k) K).comp (map (algebraMap ℚ k))
  have hj : Function.Injective j := (IsFractionRing.injective _ K).comp
    (map_injective _ (algebraMap ℚ k).injective)
  have he := map_generic_integer P j hj
  rw [genericRight_eq_eval₂, eval₂Hom_map_hom] at hs
  have hh : Squarefree (genericRight (map (Int.castRingHom ℚ) P)) := by
    apply (squarefree_map_iff_of_charZero (IsFractionRing.lift
      (K := FractionRing (MvPolynomial τ ℚ)) (g := j) hj) _).mp
    rw [he]
    rw [show (algebraMap k (MvPolynomial σ K)).comp (Int.castRingHom k) =
      Int.castRingHom _ from Subsingleton.elim _ _] at hs
    simpa [j, K] using hs
  have hh' := (squarefree_map_iff_of_charZero (IsFractionRing.lift
    (K := FractionRing (MvPolynomial τ ℚ)) (g := (aeval (R := ℚ) y).toRingHom) hy) _).mpr hh
  rw [map_generic_integer P (aeval (R := ℚ) y).toRingHom hy] at hh'
  rw [specializeRight, eval₂Hom_map_hom]
  rw [show (C : k →+* MvPolynomial σ k).comp (Int.castRingHom k) =
    Int.castRingHom _ from Subsingleton.elim _ _]
  simpa using hh'

end MvPolynomial
