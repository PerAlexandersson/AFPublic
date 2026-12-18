/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.IndependentQuotients
import AFPublic.Shared.RingTheory.MvPolynomial.ScalarDescent
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.FiniteType.Tensor.Product
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! # Reduced independent hypersurfaces and exact two-equation membership -/

public section

noncomputable section

namespace MvPolynomial

variable {σ τ k L : Type*} [Field k]

/-- Independent squarefree equations define a reduced intersection. -/
theorem independent_squarefree_isRadical [IsAlgClosed k] [Finite σ]
    (f : MvPolynomial σ k) (g : MvPolynomial τ k) (hf : Squarefree f) (hg : Squarefree g) :
    (Ideal.span {rename Sum.inl f, rename Sum.inr g}).IsRadical := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span {f}
  let J : Ideal (MvPolynomial τ k) := Ideal.span {g}
  have hI : I.IsRadical := isRadical_iff_span_singleton.mp hf.isRadical
  have hJ : J.IsRadical := isRadical_iff_span_singleton.mp hg.isRadical
  let : IsReduced (MvPolynomial σ k ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  let : IsReduced (MvPolynomial τ k ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp hJ
  have hred : IsReduced (MvPolynomial (σ ⊕ τ) k ⧸ independentIdeal I J) :=
    isReduced_of_injective (independentQuotientEquiv I J)
      (independentQuotientEquiv I J).injective
  have hrad := (Ideal.isRadical_iff_quotient_reduced (independentIdeal I J)).mpr hred
  simpa only [independentIdeal, I, J, Ideal.map_span, Set.image_singleton,
    Ideal.span_insert] using hrad

/-- Over the common algebraically closed coefficient field, an element survives the
actual two-equation ideal iff it is nonzero at some common zero. -/
theorem not_mem_two_equations_iff_point [IsAlgClosed k] [Finite σ] [Finite τ]
    (f : MvPolynomial σ k) (g : MvPolynomial τ k) (hf : Squarefree f) (hg : Squarefree g)
    (P : MvPolynomial (σ ⊕ τ) k) :
    P ∉ Ideal.span {rename Sum.inl f, rename Sum.inr g} ↔
      ∃ (x : σ → k) (y : τ → k), eval x f = 0 ∧ eval y g = 0 ∧
        eval (Sum.elim x y) P ≠ 0 := by
  let I : Ideal (MvPolynomial (σ ⊕ τ) k) :=
    Ideal.span {rename Sum.inl f, rename Sum.inr g}
  have hI : I.IsRadical := independent_squarefree_isRadical f g hf hg
  constructor
  · intro hn
    have hv : P ∉ vanishingIdeal k (zeroLocus k I) := by
      rwa [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
    rw [mem_vanishingIdeal_iff] at hv
    push Not at hv
    obtain ⟨z, hz, hP⟩ := hv
    have hfz := hz (rename Sum.inl f) (Ideal.subset_span (by simp))
    have hgz := hz (rename Sum.inr g) (Ideal.subset_span (by simp))
    refine ⟨fun a ↦ z (.inl a), fun b ↦ z (.inr b), ?_, ?_, ?_⟩
    · simpa only [aeval_def, Algebra.algebraMap_self, eval, coe_eval₂Hom,
      eval₂_rename, Function.comp_def] using hfz
    · simpa only [aeval_def, Algebra.algebraMap_self, eval, coe_eval₂Hom,
      eval₂_rename, Function.comp_def] using hgz
    · have he : Sum.elim (fun a ↦ z (.inl a)) (fun b ↦ z (.inr b)) = z := by
        ext (_ | _) <;> rfl
      simpa only [he, aeval_def, Algebra.algebraMap_self, eval, coe_eval₂Hom] using hP
  · rintro ⟨x, y, hx, hy, hP⟩ hmem
    apply hP
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
    rw [← hab, map_add, map_mul, map_mul, eval_rename, eval_rename]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hx, hy, mul_zero, add_zero]

/-- Descent of membership in a two-generated polynomial ideal by a coefficient
linear retraction. This does not assume a multiplicative field retraction. -/
theorem map_mem_pair_iff_of_field [Field L] [Algebra k L]
    (f g P : MvPolynomial σ k) :
    map (algebraMap k L) P ∈ Ideal.span {map (algebraMap k L) f, map (algebraMap k L) g} ↔
      P ∈ Ideal.span {f, g} := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
    let ι : k →ₗ[k] L := Algebra.linearMap k L
    obtain ⟨ℓ, hℓ⟩ := ι.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap k L).injective)
    have hℓ' c : ℓ (algebraMap k L c) = c := LinearMap.congr_fun hℓ c
    apply Ideal.mem_span_pair.mpr
    refine ⟨coefficientLinearMap ℓ a, coefficientLinearMap ℓ b, ?_⟩
    have he := congrArg (coefficientLinearMap (σ := σ) ℓ) hab
    rw [map_add, mul_comm a, mul_comm b, coefficientLinearMap_map_mul,
      coefficientLinearMap_map_mul, coefficientLinearMap_map ℓ hℓ'] at he
    simpa only [mul_comm] using he
  · intro h
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
    exact Ideal.mem_span_pair.mpr ⟨map (algebraMap k L) a, map (algebraMap k L) b, by
      rw [← map_mul, ← map_mul, ← map_add, hab]⟩

end MvPolynomial
