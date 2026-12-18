/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The algebra of a directed cycle deformation

## Main declarations

* `MvPolynomial.cycle_invariant_monomial_exponents_equal`: zero incidence weight makes
  exponents constant around a cycle.
* `MvPolynomial.cycle_two_factors_coeff_eq_zero`: two vanishing invariant factors exclude
  the squarefree cycle monomial from their product, including any remaining factor.
* `Matrix.det_cycle_entries`: the determinant of weighted cyclic entries.

Source: companion `core-lemma-3`, final paragraph. Invariance is expressed by the exact
coefficient-support condition (zero incidence weight). The geometric construction that
supplies this condition is separate from these unconditional algebraic statements.
-/

@[expose] public section

namespace MvPolynomial

variable {I k : Type*}

/-- A successor visits every vertex of a directed cycle. -/
def IsCycleSuccessor (next : I → I) : Prop := ∀ i j, ∃ n : ℕ, next^[n] i = j

/-- Vanishing incidence weight forces equal exponents on every cycle edge. -/
theorem cycle_invariant_monomial_exponents_equal (next : I → I)
    (hcycle : IsCycleSuccessor next) (d : I →₀ ℕ)
    (hweight : ∀ i, (d (next i) : ℤ) - d i = 0) : ∀ i j, d i = d j := by
  have hstep (i : I) : d (next i) = d i := by have := hweight i; lia
  intro i j
  obtain ⟨n, rfl⟩ := hcycle i j
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hstep, ← ih]

variable [CommSemiring k]

/-- The coefficient form of invariance under the independent cycle-vertex scalings. -/
def HasCycleWeightZero (next : I → I) (f : MvPolynomial I k) : Prop :=
  ∀ d, f.coeff d ≠ 0 → ∀ i, (d (next i) : ℤ) - d i = 0

/-- A vanishing invariant factor uses every variable in each nonzero monomial. -/
theorem cycle_exponent_pos (next : I → I) (hcycle : IsCycleSuccessor next)
    {f : MvPolynomial I k} (hf : HasCycleWeightZero next f) (hf₀ : f.coeff 0 = 0)
    {d : I →₀ ℕ} (hd : f.coeff d ≠ 0) (i : I) : 0 < d i := by
  have heq := cycle_invariant_monomial_exponents_equal next hcycle d (hf d hd)
  by_contra hn
  have hz : d = 0 := by
    ext j
    have := heq j i
    simp only [Finsupp.zero_apply]
    lia
  exact hd (hz ▸ hf₀)

/-- Two vanishing invariant factors have no monomial of exponent below two at any vertex. -/
theorem cycle_mul_coeff_eq_zero (next : I → I) (hcycle : IsCycleSuccessor next)
    {f g : MvPolynomial I k} (hf : HasCycleWeightZero next f)
    (hg : HasCycleWeightZero next g) (hf₀ : f.coeff 0 = 0) (hg₀ : g.coeff 0 = 0)
    (d : I →₀ ℕ) (i : I) (hi : d i < 2) : (f * g).coeff d = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have he := congrArg (fun e : I →₀ ℕ ↦ e i) (Finset.mem_antidiagonal.mp hab)
  simp only [Finsupp.add_apply] at he
  by_cases ha : f.coeff ab.1 = 0
  · simp [ha]
  by_cases hb : g.coeff ab.2 = 0
  · simp [hb]
  have := cycle_exponent_pos next hcycle hf hf₀ ha i
  have := cycle_exponent_pos next hcycle hg hg₀ hb i
  lia

/-- Two vanishing invariant factors contradict a nonzero squarefree cycle coefficient.
The remaining factor is arbitrary; no invariance or vanishing is required of it. -/
theorem cycle_two_factors_coeff_eq_zero [Fintype I] [Nonempty I]
    (next : I → I) (hcycle : IsCycleSuccessor next)
    {f g : MvPolynomial I k} (hf : HasCycleWeightZero next f)
    (hg : HasCycleWeightZero next g) (hf₀ : f.coeff 0 = 0) (hg₀ : g.coeff 0 = 0)
    (h : MvPolynomial I k) :
    (f * g * h).coeff (Finsupp.onFinset Finset.univ (fun _ ↦ 1) (by simp)) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  let i : I := Classical.choice inferInstance
  have he := congrArg (fun e : I →₀ ℕ ↦ e i) (Finset.mem_antidiagonal.mp hab)
  have hle : ab.1 i < 2 := by
    simp only [Finsupp.add_apply, Finsupp.onFinset_apply] at he
    lia
  rw [cycle_mul_coeff_eq_zero next hcycle hf hg hf₀ hg₀ ab.1 i hle, zero_mul]

end MvPolynomial

namespace Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]

/-- Weighted entries around a permutation have determinant equal to the signed product. -/
theorem det_cycle_entries (next : Equiv.Perm I) (ρ : I → k) :
    Matrix.det (fun i j ↦ if next i = j then ρ i else 0) =
      (Equiv.Perm.sign next : k) * ∏ i, ρ i := by
  have he : ((fun i j ↦ if next i = j then ρ i else 0) : Matrix I I k) =
      (Matrix.diagonal (fun j ↦ ρ (next.symm j))).submatrix next id := by
    ext i j
    simp only [submatrix_apply, id_eq, diagonal_apply]
    split_ifs with h
    · subst j; simp
    · rfl
  rw [he, det_permute, det_diagonal]
  congr 1
  exact Fintype.prod_equiv next.symm _ _ (fun _ ↦ rfl)

end Matrix
