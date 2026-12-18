/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic

/-! # Dimensions of products of polynomial subspaces -/

open Module
open scoped MonomialOrder

namespace MvPolynomial

variable {σ K : Type*} [Field K]

private theorem exists_degree_max (m : MonomialOrder σ)
    (U : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U] (hU : U ≠ ⊥) :
    ∃ u ∈ U, u ≠ 0 ∧ ∀ p ∈ U, m.degree p ≼[m] m.degree u := by
  classical
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  let b := Module.finBasis K U
  have hpos : 0 < finrank K U := finrank_pos
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun i => m.toSyn (m.degree (b i : MvPolynomial σ K)))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩)
  refine ⟨b i, (b i).property, fun hz ↦ b.ne_zero i (Subtype.ext hz), fun p hp ↦ ?_⟩
  · have hrepr : p = ∑ j, b.repr ⟨p, hp⟩ j • (b j : MvPolynomial σ K) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        (congrArg Subtype.val (b.sum_repr ⟨p, hp⟩)).symm
    rw [hrepr]
    exact m.degree_sum_le.trans (Finset.sup_le fun j hj =>
      m.degree_smul_le.trans (hi j hj))

private theorem finite_mul (U V : Submodule K (MvPolynomial σ K))
    [FiniteDimensional K U] [FiniteDimensional K V] : FiniteDimensional K ↥(U * V) :=
  Module.Finite.of_fg
    ((Module.Finite.iff_fg.mp inferInstance).mul (Module.Finite.iff_fg.mp inferInstance))

private theorem finrank_right_le_mul (U V : Submodule K (MvPolynomial σ K))
    [FiniteDimensional K U] [FiniteDimensional K V] {u : MvPolynomial σ K}
    (hu : u ∈ U) (hu0 : u ≠ 0) : finrank K V ≤ finrank K ↥(U * V) := by
  have := finite_mul U V
  let f : V →ₗ[K] ↥(U * V) :=
    ((LinearMap.mulLeft K u).comp V.subtype).codRestrict (U * V)
      (fun v => Submodule.mul_mem_mul hu v.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw ↦
    Subtype.ext (mul_left_cancel₀ hu0 (congrArg Subtype.val hvw))

private theorem product_bound (m : MonomialOrder σ) (n : ℕ) :
    ∀ (U V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U]
      [FiniteDimensional K V], finrank K U = n → U ≠ ⊥ → V ≠ ⊥ →
      finrank K U + finrank K V ≤ finrank K ↥(U * V) + 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V _ _ hn hU hV
    have := finite_mul U V
    obtain ⟨u, hu, hu0, hmaxU⟩ := exists_degree_max m U hU
    obtain ⟨v, hv, hv0, hmaxV⟩ := exists_degree_max m V hV
    let d := m.degree u
    let e := m.degree v
    let f : U →ₗ[K] K := (lcoeff K d).comp U.subtype
    have hf : f ≠ 0 := fun hf ↦
      (m.leadingCoeff_ne_zero_iff.mpr hu0) (congrArg (fun g : U →ₗ[K] K => g ⟨u, hu⟩) hf)
    let W := (LinearMap.ker f).map U.subtype
    have hWU : W ≤ U := Submodule.map_subtype_le U _
    have hdim : finrank K W + 1 = finrank K U := by
      rw [Submodule.finrank_map_subtype_eq]
      exact Module.Dual.finrank_ker_add_one_of_ne_zero hf
    have : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWU
    by_cases hW : W = ⊥
    · have hzero : finrank K W = 0 := by simp [hW]
      have hle := finrank_right_le_mul U V hu hu0
      lia
    · have := finite_mul W V
      have hsmall : finrank K W < n := by lia
      have hbound := ih _ hsmall W V rfl hW hV
      have hcoeff : ∀ p ∈ W * V, p.coeff (d + e) = 0 := by
        intro p hp
        refine Submodule.mul_induction_on hp ?_ ?_
        · intro p hp q hq
          obtain ⟨w, hw, rfl⟩ := hp
          change ((w : MvPolynomial σ K) * q).coeff (m.degree u + m.degree v) = 0
          rw [m.coeff_mul_of_add_of_degree_le (hmaxU w w.property) (hmaxV q hq)]
          have hz : (w : MvPolynomial σ K).coeff d = 0 := hw
          rw [hz, zero_mul]
        · intro p q hp hq
          simp [hp, hq]
      have htop : u * v ∉ W * V := by
        intro hmem
        have hz := hcoeff _ hmem
        rw [m.coeff_mul_of_degree_add] at hz
        exact mul_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hu0)
          (m.leadingCoeff_ne_zero_iff.mpr hv0) hz
      have hlt : W * V < U * V := by
        exact lt_of_le_of_ne (mul_le_mul' hWU le_rfl) fun heq ↦
          htop (heq.symm ▸ Submodule.mul_mem_mul hu hv)
      have hdimprod := Submodule.finrank_lt_finrank_of_lt hlt
      lia

public section

/-- Nonzero finite-dimensional polynomial subspaces have products of dimension at least
the sum of their dimensions minus one. -/
theorem finrank_add_finrank_le_finrank_mul_add_one
    (U V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U] [FiniteDimensional K V]
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    finrank K U + finrank K V ≤ finrank K ↥(U * V) + 1 := by
  obtain ⟨_, _⟩ := exists_wellFoundedGT σ
  exact product_bound MonomialOrder.lex _ U V rfl hU hV

/-- Iterating the product bound gives linear growth for the dimensions of powers. -/
theorem mul_finrank_sub_one_add_one_le_finrank_pow
    (U : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U] (hU : U ≠ ⊥) (m : ℕ) :
    m * (finrank K U - 1) + 1 ≤ finrank K ↥(U ^ m) := by
  classical
  have hpos : 0 < finrank K U := by
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    exact finrank_pos
  have hfinite (n : ℕ) : FiniteDimensional K ↥(U ^ n) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).pow n)
  induction m with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    simp [finrank_span_singleton (one_ne_zero : (1 : MvPolynomial σ K) ≠ 0)]
  | succ m ih =>
    have := hfinite m
    have hne : U ^ m ≠ ⊥ := pow_ne_zero m hU
    have hbound := finrank_add_finrank_le_finrank_mul_add_one (U ^ m) U hne hU
    rw [← pow_succ] at hbound
    rw [Nat.succ_mul]
    lia

end

end MvPolynomial
