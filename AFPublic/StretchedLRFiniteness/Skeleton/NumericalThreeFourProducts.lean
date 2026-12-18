/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.ReducibleAssembly
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.SquarefreeProducts
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Four independent products in a squarefree unit space -/

public section

noncomputable section

namespace StretchedLRFiniteness.Skeleton

open Quiver.RepSpace

variable {Q : Type} [Quiver Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {a : Q → ℕ} {θ η : Q → ℤ}

/-- The four products are independent although the grouped relation factors may
be dependent. Only the original two factors in each space must be independent. -/
theorem four_products_linearIndependent
    (hsq : characterSquarefree a (θ + η))
    (p q s t : MvPolynomial (RepVar a) ℂ)
    (hp : p ∈ semiInvariants ℂ a θ) (hq : q ∈ semiInvariants ℂ a θ)
    (hs : s ∈ semiInvariants ℂ a η) (ht : t ∈ semiInvariants ℂ a η)
    (hpq : LinearIndependent ℂ ![p, q]) (hst : LinearIndependent ℂ ![s, t]) :
    LinearIndependent ℂ (fun ij : Fin 2 × Fin 2 => ![p, q] ij.1 * ![s, t] ij.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ij
  let r := c (0, 0) • s + c (0, 1) • t
  let u := -(c (1, 0) • s + c (1, 1) • t)
  have hrmem : r ∈ semiInvariants ℂ a η :=
    (semiInvariants ℂ a η).add_mem ((semiInvariants ℂ a η).smul_mem _ hs)
      ((semiInvariants ℂ a η).smul_mem _ ht)
  have humem : u ∈ semiInvariants ℂ a η :=
    (semiInvariants ℂ a η).neg_mem
      ((semiInvariants ℂ a η).add_mem ((semiInvariants ℂ a η).smul_mem _ hs)
        ((semiInvariants ℂ a η).smul_mem _ ht))
  have hrel : p * r = q * u := by
    rw [← Finset.univ_product_univ, Finset.sum_product] at hc
    simp only [Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    dsimp only [r, u]
    simp only [MvPolynomial.smul_eq_C_mul] at hc ⊢
    linear_combination hc
  have hr : r = 0 := by
    by_contra hn
    have hp0 : p ≠ 0 := by simpa using hpq.ne_zero 0
    have hqu : q * u ≠ 0 := hrel ▸ mul_ne_zero hp0 hn
    have hassoc := UniqueFactorizationMonoid.associated_of_mul_eq_mul_of_squarefree_cross
      hp0 hn hrel
      (hsq _ (mul_mem_semiInvariants hp humem)
        (mul_ne_zero hp0 (right_ne_zero_of_mul hqu)))
      (hsq _ (mul_mem_semiInvariants hq hrmem)
        (mul_ne_zero (left_ne_zero_of_mul hqu) hn))
    obtain ⟨z, hz⟩ := exists_scalar_mul_of_associated hassoc.1
    have he : (1 : ℂ) • p + (-(z : ℂ)) • q = 0 := by
      rw [hz, ← MvPolynomial.smul_eq_C_mul]
      simp
    exact one_ne_zero (LinearIndependent.pair_iff.mp hpq 1 (-(z : ℂ)) he).1
  have hu : u = 0 := by
    have hq0 : q ≠ 0 := by simpa using hpq.ne_zero 1
    rw [hr, mul_zero] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_left hq0
  have hzero := LinearIndependent.pair_iff.mp hst (c (0, 0)) (c (0, 1)) hr
  have hone := LinearIndependent.pair_iff.mp hst (c (1, 0)) (c (1, 1)) (neg_eq_zero.mp hu)
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Four independent products in the complete weight space give its dimension bound. -/
theorem four_le_finrank_of_squarefree_products
    (hsq : characterSquarefree a (θ + η))
    (p q s t : MvPolynomial (RepVar a) ℂ)
    (hp : p ∈ semiInvariants ℂ a θ) (hq : q ∈ semiInvariants ℂ a θ)
    (hs : s ∈ semiInvariants ℂ a η) (ht : t ∈ semiInvariants ℂ a η)
    (hpq : LinearIndependent ℂ ![p, q]) (hst : LinearIndependent ℂ ![s, t])
    [Module.Finite ℂ (semiInvariants ℂ a (θ + η))] :
    4 ≤ Module.finrank ℂ (semiInvariants ℂ a (θ + η)) := by
  let f : Fin 2 × Fin 2 → semiInvariants ℂ a (θ + η) := fun ij =>
    ⟨![p, q] ij.1 * ![s, t] ij.2, mul_mem_semiInvariants
      (by rcases ij with ⟨i, j⟩; fin_cases i <;> assumption)
      (by rcases ij with ⟨i, j⟩; fin_cases j <;> assumption)⟩
  have hi : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp (semiInvariants ℂ a (θ + η)).subtype
    exact four_products_linearIndependent hsq p q s t hp hq hs ht hpq hst
  simpa using hi.fintype_card_le_finrank

/-- The four-product obstruction in the ACTUAL circle coefficient of a reduced
pair. Extracting the two independent factor pairs from a joint factorization is separate. -/
theorem no_four_factor_sections_of_reduced_small_coefficient (p : Pair)
    (hp : p.IsReduced) (hk : p.coeff ≤ 3) (θ η : p.quiver.Vertex → ℤ)
    (hw : θ + η = eulerWeightRight p.target)
    (f g s t : MvPolynomial (RepVar p.source) ℂ)
    (hf : f ∈ semiInvariants ℂ p.source θ) (hg : g ∈ semiInvariants ℂ p.source θ)
    (hs : s ∈ semiInvariants ℂ p.source η) (ht : t ∈ semiInvariants ℂ p.source η)
    (hfg : LinearIndependent ℂ ![f, g]) (hst : LinearIndependent ℂ ![s, t]) : False := by
  have hDS := Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input (k := ℂ)
    Spanning.algebraicallyClosedSincereSpanningInput p.source p.quiver.increasing
  let := hDS.finiteDimensional (θ + η)
  rcases hp with ⟨_, _, _, _, _, _, hsq, _, _⟩
  have hsquare : characterSquarefree p.source (θ + η) := hw.symm ▸ hsq
  have hfour := four_le_finrank_of_squarefree_products hsquare f g s t hf hg hs ht hfg hst
  have he : Module.finrank ℂ (semiInvariants ℂ p.source (θ + η)) = p.coeff := by
    rw [hw]
    rfl
  rw [he] at hfour
  lia

end StretchedLRFiniteness.Skeleton
