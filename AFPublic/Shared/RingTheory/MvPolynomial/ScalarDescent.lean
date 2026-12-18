/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Descent of polynomial divisibility through a field extension

## Main declarations

* `MvPolynomial.coefficientLinearMap`: apply a linear map to every coefficient.
* `MvPolynomial.map_dvd_map_iff_of_field`: a field extension reflects divisibility.

Source: companion `local-extension-blocks-and-residues`, the primitive generic-source
argument. A linear retraction suffices; no multiplicative retraction is asserted.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

variable {k L σ : Type*} [Field k] [Field L] [Algebra k L]

/-- Apply a linear coefficient functional without changing any exponent. -/
def coefficientLinearMap (ℓ : L →ₗ[k] k) : MvPolynomial σ L →ₗ[k] MvPolynomial σ k :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap ℓ).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)

/-- The coefficient functional is applied termwise. -/
theorem coeff_coefficientLinearMap (ℓ : L →ₗ[k] k) (p : MvPolynomial σ L)
    (d : σ →₀ ℕ) : (coefficientLinearMap ℓ p).coeff d = ℓ (p.coeff d) := rfl

/-- Multiplication by a polynomial defined over the base field commutes with the
coefficient functional. The other factor may have arbitrary extension-field coefficients. -/
theorem coefficientLinearMap_map_mul (ℓ : L →ₗ[k] k)
    (p : MvPolynomial σ k) (q : MvPolynomial σ L) :
    coefficientLinearMap ℓ (map (algebraMap k L) p * q) = p * coefficientLinearMap ℓ q := by
  classical
  ext d
  simp only [coeff_coefficientLinearMap, coeff_mul, map_sum, coeff_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- A coefficient retraction fixes every base-defined polynomial. -/
theorem coefficientLinearMap_map (ℓ : L →ₗ[k] k)
    (hℓ : ∀ c : k, ℓ (algebraMap k L c) = c) (p : MvPolynomial σ k) :
    coefficientLinearMap ℓ (map (algebraMap k L) p) = p := by
  ext d
  simp only [coeff_coefficientLinearMap, coeff_map, hℓ]

/-- Field extension reflects divisibility of base-defined multivariate polynomials. -/
theorem map_dvd_map_iff_of_field (p q : MvPolynomial σ k) :
    map (algebraMap k L) p ∣ map (algebraMap k L) q ↔ p ∣ q := by
  constructor
  · rintro ⟨r, hr⟩
    let ι : k →ₗ[k] L := Algebra.linearMap k L
    obtain ⟨ℓ, hℓ⟩ := ι.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap k L).injective)
    have hℓ' (c : k) : ℓ (algebraMap k L c) = c := LinearMap.congr_fun hℓ c
    refine ⟨coefficientLinearMap ℓ r, ?_⟩
    have he := congrArg (coefficientLinearMap (σ := σ) ℓ) hr
    rwa [coefficientLinearMap_map ℓ hℓ', coefficientLinearMap_map_mul] at he
  · exact map_dvd (map (algebraMap k L))

end MvPolynomial
