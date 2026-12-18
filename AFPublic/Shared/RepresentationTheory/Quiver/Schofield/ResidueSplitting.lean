/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.SplittingDepth
import AFPublic.Shared.LinearAlgebra.Matrix.AdjugateSplitting
import AFPublic.Shared.LinearAlgebra.Matrix.FractionLift
import AFPublic.Shared.LinearAlgebra.Matrix.SingleAdjugate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Splittings from functions on the determinant divisor

For `local-theorem-1` we can test the entries of a single rational
matrix on the divisor. We do not need a simultaneous choice of
local representatives in the ambient space.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial Reduction

variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a b : Q → ℕ}

open Classical in
/-- The two matrix equations are congruences modulo the determinant.
The last condition tests regularity of each entry of `K/s` separately. -/
@[expose] def ResidueSplitting (a : Q → ℕ) {b : Q → ℕ}
    (A J : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)) : Prop :=
  ∃ (s : MvPolynomial (RepVar b) ℂ)
    (K : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)),
    IsRelPrime A.det s ∧ (∃ V, A * K = A.det • V) ∧
    (∃ W, s • (A.adjugate * J) + K * A = A.det • W) ∧
    ∀ P : Ideal (MvPolynomial (RepVar b) ℂ), P.IsPrime → P.height ≤ 2 →
      A.det ∈ P → s ∈ P →
      (∃ B : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) B ∧
        P ≤ RingHom.ker (eval (arrowCoords b b ℂ B))) →
      ∀ i j, ∃ u ∉ P, u * K i j ∈ Ideal.span {A.det, s}

open Classical in
/-- Multiply the entrywise denominators and use the adjugate to
recover regularity in the cokernel of the presentation. -/
theorem ResidueSplitting.divisorial
    {A J : Matrix (AIdx a b) (AIdx a b) (MvPolynomial (RepVar b) ℂ)}
    (h : ResidueSplitting a A J) (hf : A.det ≠ 0) : DivisorialSplitting a A J := by
  obtain ⟨s, K, hs, hl, hr, hreg⟩ := h
  obtain ⟨V, W, hV, hW⟩ := Matrix.exists_adjugate_splitting A J K s hf hl hr
  refine ⟨s, V, W, hs, hW, ?_⟩
  intro P hp ht hA hP hB
  have hh (i : AIdx a b × AIdx a b) := hreg P hp ht hA hP hB i.1 i.2
  choose v hv hv' using hh
  let u := ∏ i, v i
  have hu : ∀ i j, (A.adjugate * (u • V)) i j ∈ Ideal.span {A.det, s} := by
    intro i j
    rw [Matrix.mul_smul, hV, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mem_of_dvd _ (mul_dvd_mul_right
      (Finset.dvd_prod_of_mem v (Finset.mem_univ (i, j))) _) (hv' (i, j))
  refine ⟨u, (Matrix.single_adjugate_mem_pair_iff A s hf hs (u • V)).mp hu, ?_⟩
  exact fun hmem ↦ (hp.prod_mem_iff.mp hmem).elim fun i hi ↦ hv i hi.2

local notation "Poly" => MvPolynomial (RepVar b) ℂ
local notation "PMat" => Matrix (AIdx a b) (AIdx a b) Poly

open Classical in
/-- Clear a common denominator over the function field of the divisor.
Local regularity is tested before choosing this denominator. -/
theorem ResidueSplitting.of_field {A J : PMat} (hf : Irreducible A.det)
    {F : Type} [Field F] (φ : Poly →+* F)
    (hker : ∀ r, φ r = 0 ↔ A.det ∣ r)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (M : Matrix (AIdx a b) (AIdx a b) F)
    (hl : A.map φ * M = 0) (hr : A.adjugate.map φ * J.map φ + M * A.map φ = 0)
    (hreg : ∀ P : Ideal Poly, P.IsPrime → P.height ≤ 2 → A.det ∈ P →
      (∃ B : CoordRep ℂ Q b, IsSemistable (coordLeftEulerWeight a) B ∧
        P ≤ RingHom.ker (eval (arrowCoords b b ℂ B))) →
      ∀ i j, ∃ u ∉ P, ∃ x, φ u * M i j = φ x) : ResidueSplitting a A J := by
  obtain ⟨s, K, hs, hK⟩ := Matrix.exists_fraction_lift φ hφ M
  refine ⟨s, K, hf.isRelPrime_iff_not_dvd.mpr (mt (hker s).mpr hs), ?_, ?_, ?_⟩
  · apply Matrix.exists_smul_of_map_zero φ _ hker
    rw [Matrix.map_mul, hK, Matrix.mul_smul, hl, smul_zero]
  · apply Matrix.exists_smul_of_map_zero φ _ hker
    have hc (Z : PMat) : (s • Z).map φ = φ s • Z.map φ := by
      ext i j
      exact map_mul φ _ _
    rw [Matrix.map_add φ φ.map_add, hc, Matrix.map_mul, Matrix.map_mul, hK,
      Matrix.smul_mul, ← smul_add, hr, smul_zero]
  · intro P hp ht hA _ hB i j
    obtain ⟨u, hu, x, hx⟩ := hreg P hp ht hA hB i j
    have he : φ (u * K i j - s * x) = 0 := by
      have hk : φ (K i j) = φ s * M i j := congrFun (congrFun hK i) j
      rw [map_sub, map_mul, map_mul, hk, ← hx, mul_left_comm, sub_self]
    obtain ⟨t, h⟩ := (hker _).mp he
    refine ⟨u, hu, Ideal.mem_span_pair.mpr ⟨t, x, ?_⟩⟩
    linear_combination -h

end Quiver.RepSpace
