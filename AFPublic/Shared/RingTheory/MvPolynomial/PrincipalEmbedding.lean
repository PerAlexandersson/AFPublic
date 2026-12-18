/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import AFPublic.Shared.FieldTheory.FractionImage
import AFPublic.Shared.RingTheory.MvPolynomial.PrincipalEvaluation

/-! # Embedding the field of a hypersurface using an independent complement -/

public section

namespace MvPolynomial

/-- A point on an irreducible hypersurface with all but one coordinate independent
induces an embedding of the function field presented by that equation. -/
theorem exists_hypersurface_embedding {C F K σ : Type} [Field C] [Field F] [Field K]
    [Algebra C F] [Algebra C K] {p : MvPolynomial σ C} (hp : Irreducible p)
    (φ : MvPolynomial σ C →+* F) (hC : ∀ c, φ (MvPolynomial.C c) = algebraMap C F c)
    (hker : ∀ r, φ r = 0 ↔ p ∣ r) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (x : σ → K) (hx : aeval x p = 0) (i : σ)
    (hi : AlgebraicIndependent C (fun j : {j : σ // j ≠ i} ↦ x j)) :
    ∃ f : F →ₐ[C] K, ∀ j, f (φ (X j)) = x j := by
  have he (r : MvPolynomial σ C) : φ r = 0 ↔ aeval x r = 0 := by
    rw [hker]
    refine ⟨?_, dvd_of_aeval_eq_zero_of_independent_complement x i hi hp hx⟩
    rintro ⟨t, rfl⟩
    rw [map_mul, hx, zero_mul]
  obtain ⟨f, hf⟩ := φ.exists_fraction_embedding (aeval x).toRingHom he hφ
  have hc (c : C) : f (algebraMap C F c) = algebraMap C K c := by
    rw [← hC, hf]
    exact aeval_C x c
  exact ⟨{ f with commutes' := hc }, fun j ↦ (hf (X j)).trans (aeval_X x j)⟩

end MvPolynomial
