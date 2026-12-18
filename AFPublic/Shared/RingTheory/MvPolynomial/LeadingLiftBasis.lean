/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # Leading lifts and the dimension count supply the complete basis -/

public section

noncomputable section

namespace MonomialOrder

open Module

variable {σ k I : Type*} [Field k]

theorem linearIndependent_of_injective_degree (m : MonomialOrder σ)
    (f : I → MvPolynomial σ k) (hf : ∀ i, f i ≠ 0)
    (hinj : Function.Injective (fun i ↦ m.degree (f i))) : LinearIndependent k f := by
  classical
  refine linearIndependent_iff'.mpr fun s c he i hi ↦ ?_
  by_contra hci
  let t := s.filter (fun j ↦ c j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image t (fun j ↦ m.toSyn (m.degree (f j))) ht
  have hjs := (Finset.mem_filter.mp hj).1
  have hcj := (Finset.mem_filter.mp hj).2
  have hzero (l : I) (hls : l ∈ s) (hlj : l ≠ j) :
      c l • (f l).coeff (m.degree (f j)) = 0 := by
    by_cases hcl : c l = 0
    · simp [hcl]
    have hlt : m.toSyn (m.degree (f l)) < m.toSyn (m.degree (f j)) :=
      lt_of_le_of_ne (hmax l (Finset.mem_filter.mpr ⟨hls, hcl⟩)) fun hh ↦
        hlj (hinj (m.toSyn.injective hh))
    rw [m.coeff_eq_zero_of_lt hlt, smul_zero]
  have hh := congrArg (fun p : MvPolynomial σ k ↦ p.coeff (m.degree (f j))) he
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_zero] at hh
  rw [Finset.sum_eq_single j (fun l hl hlj ↦ hzero l hl hlj)
    (fun h ↦ (h hjs).elim)] at hh
  exact (mul_ne_zero hcj (m.coeff_degree_ne_zero_iff.mpr (hf j))) hh

def leadingLiftBasis (m : MonomialOrder σ) [Fintype I]
    (U : Submodule k (MvPolynomial σ k)) [FiniteDimensional k U]
    (f : I → U) (hf : ∀ i, (f i).val ≠ 0)
    (hinj : Function.Injective (fun i ↦ m.degree (f i).val))
    (hcount : Fintype.card I = Module.finrank k U) : Basis I k U :=
  basisOfLinearIndependentOfCardEqFinrank' f
    (LinearIndependent.of_comp U.subtype (m.linearIndependent_of_injective_degree
      (fun i ↦ (f i).val) hf hinj)) hcount

@[simp] theorem leadingLiftBasis_apply (m : MonomialOrder σ) [Fintype I]
    (U : Submodule k (MvPolynomial σ k)) [FiniteDimensional k U]
    (f : I → U) (hf : ∀ i, (f i).val ≠ 0)
    (hinj : Function.Injective (fun i ↦ m.degree (f i).val))
    (hcount : Fintype.card I = Module.finrank k U) (i : I) :
    m.leadingLiftBasis U f hf hinj hcount i = f i := by
  simp only [leadingLiftBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem product_lift_degree (m : MonomialOrder σ) {J : Type*} [Fintype J]
    (g : J → MvPolynomial σ k) (hg : ∀ i, m.Monic (g i)) (a : J → ℕ) :
    m.Monic (∏ i, g i ^ a i) ∧
      m.degree (∏ i, g i ^ a i) = ∑ i, a i • m.degree (g i) := by
  refine ⟨Monic.prod (fun i _ ↦ (hg i).pow), ?_⟩
  rw [m.degree_prod (fun i _ ↦ pow_ne_zero _ (hg i).ne_zero)]
  exact Finset.sum_congr rfl fun i _ ↦ m.degree_pow (g i) (a i)

/-- The products of finitely many actual leading lifts form a basis, using only
their additive exponent injection and the degreewise dimension count. -/
def productLiftBasis (m : MonomialOrder σ) [Fintype I] {J : Type*} [Fintype J]
    (U : Submodule k (MvPolynomial σ k)) [FiniteDimensional k U]
    (g : J → MvPolynomial σ k) (hg : ∀ j, m.Monic (g j)) (a : I → J → ℕ)
    (hmem : ∀ i, ∏ j, g j ^ a i j ∈ U)
    (hinj : Function.Injective (fun i ↦ ∑ j, a i j • m.degree (g j)))
    (hcount : Fintype.card I = Module.finrank k U) : Basis I k U := by
  refine m.leadingLiftBasis U (fun i ↦ ⟨∏ j, g j ^ a i j, hmem i⟩)
    (fun i ↦ (m.product_lift_degree g hg (a i)).1.ne_zero) (fun i j hij ↦ hinj ?_) hcount
  change (∑ l, a i l • m.degree (g l)) = ∑ l, a j l • m.degree (g l)
  rw [← (m.product_lift_degree g hg (a i)).2, ← (m.product_lift_degree g hg (a j)).2]
  exact hij

@[simp] theorem productLiftBasis_apply (m : MonomialOrder σ) [Fintype I]
    {J : Type*} [Fintype J] (U : Submodule k (MvPolynomial σ k)) [FiniteDimensional k U]
    (g : J → MvPolynomial σ k) (hg : ∀ j, m.Monic (g j)) (a : I → J → ℕ)
    (hmem : ∀ i, ∏ j, g j ^ a i j ∈ U)
    (hinj : Function.Injective (fun i ↦ ∑ j, a i j • m.degree (g j)))
    (hcount : Fintype.card I = Module.finrank k U) (i : I) :
    ((m.productLiftBasis U g hg a hmem hinj hcount i : U) : MvPolynomial σ k) =
      ∏ j, g j ^ a i j := by
  simp only [productLiftBasis, leadingLiftBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

end MonomialOrder
