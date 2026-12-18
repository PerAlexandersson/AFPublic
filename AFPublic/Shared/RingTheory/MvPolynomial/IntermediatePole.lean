/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.EulerDescent
public import AFPublic.Shared.FieldTheory.PolynomialIntersection
public import AFPublic.Shared.RingTheory.MvPolynomial.ImplicitGradient
import AFPublic.Shared.RingTheory.MvPolynomial.GradientCofactors
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
# Detecting intermediate fields by poles at the Jacobian

We use a polynomial map of Euler weight one. Its outputs generate
the base field in the fraction field of the chart. The derivatives
of regular elements in an intermediate field stay in that field.
If they are all regular, Euler descent gives the base field.
-/

public section

namespace MvPolynomial

open IntermediateField

variable {k σ ι : Type} [Field k] [CharZero k]
  [Fintype σ] [Fintype ι] [DecidableEq ι]

local notation "R" => MvPolynomial σ k
local notation "L" => FractionRing R
local notation "η" => algebraMap R L

local notation "F(" P ")" => IntermediateField.adjoin k (Set.range (η ∘ P))

/-- The subalgebra of chart polynomials belonging to a given subfield. -/
@[expose] noncomputable def chartIntersection (E : IntermediateField k L) : Subalgebra k R :=
  E.toSubalgebra.comap (IsScalarTower.toAlgHom k R L)

theorem eq_base_of_gradient_closed (P : ι → R) (w : σ → ℕ) (e : ι ≃ σ)
    (hJ : polynomialJacobianMinor P e ≠ 0) (hP : ∀ i, arrowEuler w (P i) = P i)
    [Algebra.IsAlgebraic F(P) L] (E : IntermediateField k L) (hle : F(P) ≤ E)
    (hc : ∀ f ∈ chartIntersection E, ∃ g : ι → R, (∀ i, g i ∈ chartIntersection E) ∧
      ∀ j, pderiv j f = ∑ i, g i * pderiv j (P i)) : E = F(P) := by
  have hs (i) : P i ∈ chartIntersection E :=
    hle (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have he := le_range_of_gradient_closed w P e hJ hP (chartIntersection E) hs hc
  apply eq_adjoin_of_polynomial_intersection _ (Set.range_comp_subset_range _ _) E hle
  intro r hr
  obtain ⟨q, rfl⟩ := he (show r ∈ chartIntersection E from hr)
  clear hr
  change η (aeval P q) ∈ F(P)
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← IsScalarTower.algebraMap_apply k R L]
    exact (F(P)).algebraMap_mem a
  | add q r hq hr =>
    rw [map_add, map_add]
    exact (F(P)).add_mem hq hr
  | mul_X q i hq =>
    rw [map_mul, map_mul, aeval_X]
    exact (F(P)).mul_mem hq (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

/-- Every strictly larger intermediate field contains an element with
a Jacobian denominator whose numerator is not divisible by the Jacobian.
When the Jacobian is irreducible, this gives a simple pole. -/
theorem exists_jacobian_pole (P : ι → R) (w : σ → ℕ) (e : ι ≃ σ)
    (hJ : polynomialJacobianMinor P e ≠ 0) (hP : ∀ i, arrowEuler w (P i) = P i)
    (hi : AlgebraicIndependent k P) [Algebra.IsAlgebraic F(P) L]
    (E : IntermediateField k L) (hlt : F(P) < E) :
    ∃ u : R, ¬ polynomialJacobianMinor P e ∣ u ∧
      η u / η (polynomialJacobianMinor P e) ∈ E := by
  let J := polynomialJacobianMinor P e
  have hn : η J ≠ 0 := (map_ne_zero_iff η (IsFractionRing.injective R L)).mpr hJ
  by_contra h
  apply hlt.ne'
  apply eq_base_of_gradient_closed P w e hJ hP E hlt.le
  intro f hf
  obtain ⟨d, g, hd, hd', hg, he⟩ := exists_implicit_gradient P e hi f
  have hs : Algebra.adjoin k (Set.range fun i : Option ι ↦ i.elim f P) ≤
      chartIntersection E := by
    apply Algebra.adjoin_le
    rintro _ ⟨_ | i, rfl⟩
    · exact hf
    · exact hlt.le (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hdn : η d ≠ 0 := (map_ne_zero_iff η (IsFractionRing.injective R L)).mpr hd
  have hm (i) : η (g i) / η d ∈ E := E.div_mem (hs (hg i)) (hs hd')
  rcases exists_gradient_or_jacobian_obstruction P e hJ f d g hd he with
    ⟨r, hr, hgrad⟩ | ⟨i, u, hu, heq⟩
  · refine ⟨r, fun i ↦ ?_, hgrad⟩
    have hh := hm i
    rwa [← hr, map_mul, mul_div_cancel_left₀ _ hdn] at hh
  · apply False.elim
    apply h
    refine ⟨u, hu, ?_⟩
    have hv : η u / η J = η (g i) / η d := by
      rw [div_eq_div_iff hn hdn, mul_comm, ← map_mul, heq, map_mul, mul_comm]
    exact hv.symm ▸ hm i

end MvPolynomial
