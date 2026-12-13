/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
module

public import AFPublic.Shared.Polynomials.Lorentzian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Testing Lorentzian factorial normalization with the original coefficients

Each differentiation of the normalized polynomial cancels one factorial.
The constant Hessian after the prescribed derivatives is thus a slice of the
original coefficient array, also for repeated indices on the diagonal.
-/

@[expose] public section

namespace MvPolynomial

open Finset Finsupp RealRooted.Lorentzian

variable {n : ℕ}

private noncomputable def factorialProduct (v : Fin n →₀ ℕ) : ℝ :=
  ∏ i, ((v i).factorial : ℝ)

private theorem factorialProduct_pos (v : Fin n →₀ ℕ) : 0 < factorialProduct v :=
  Finset.prod_pos fun i _ => by exact_mod_cast (v i).factorial_pos

private theorem factorialProduct_succ (v : Fin n →₀ ℕ) (i : Fin n) :
    factorialProduct (v + single i 1) = factorialProduct v * (v i + 1) := by
  classical
  have h (j : Fin n) : ((((v + single i 1 : Fin n →₀ ℕ) j).factorial : ℕ) : ℝ) =
      ((v j).factorial : ℝ) * (if j = i then (v i : ℝ) + 1 else 1) := by
    by_cases hij : j = i
    · subst j
      simp [Nat.factorial_succ, mul_comm]
    · simp [hij]
  unfold factorialProduct
  simp only [h, Finset.prod_mul_distrib]
  simp

private def ShiftedCoeffs (p : MvPolynomial (Fin n) ℝ) (s : Fin n →₀ ℕ)
    (g : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ v, g.coeff v = p.coeff (v + s) / factorialProduct v

private theorem shiftedCoeffs_pderiv {p g : MvPolynomial (Fin n) ℝ} {s : Fin n →₀ ℕ}
    (h : ShiftedCoeffs p s g) (i : Fin n) : ShiftedCoeffs p (single i 1 + s) (pderiv i g) := by
  intro v
  rw [coeff_pderiv, h, factorialProduct_succ, add_assoc]
  have hi : (v i : ℝ) + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'
  field_simp

private theorem shiftedCoeffs_iterate {p g : MvPolynomial (Fin n) ℝ} {s : Fin n →₀ ℕ}
    (h : ShiftedCoeffs p s g) (i : Fin n) (k : ℕ) :
    ShiftedCoeffs p (single i k + s) ((pderiv i)^[k] g) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', single_add, add_comm (single i k),
      add_assoc]
    exact shiftedCoeffs_pderiv ih i

private theorem shiftedCoeffs_fold (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ)
    (l : List (Fin n)) :
    ShiftedCoeffs p (l.map fun i => single i (α i)).sum
      (l.foldr (fun i g => (pderiv i)^[α i] g) (factorialNormalize p)) := by
  induction l with
  | nil =>
    intro v
    simp [factorialProduct]
  | cons i l ih => exact shiftedCoeffs_iterate ih i (α i)

/-- Every coefficient of an iterated partial derivative of the factorial normalization. -/
theorem coeff_partialDeriv_factorialNormalize (p : MvPolynomial (Fin n) ℝ) (α v : Fin n →₀ ℕ) :
    (partialDeriv α (factorialNormalize p)).coeff v = p.coeff (v + α) /
      ∏ i, ((v i).factorial : ℝ) := by
  have h := shiftedCoeffs_fold p α (List.finRange n) v
  have hs : ((List.finRange n).map fun i => single i (α i)).sum = α := by
    rw [← List.ofFn_eq_map, Fin.sum_ofFn, Finsupp.univ_sum_single]
  rwa [hs] at h

/-- Entrywise Hessian formula, without any homogeneity or sign assumption on the input. -/
theorem hessian_partialDeriv_factorialNormalize (p : MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    hessian (partialDeriv α (factorialNormalize p)) =
      Matrix.of (fun i j => p.coeff (α + single i 1 + single j 1)) := by
  have h : ShiftedCoeffs p α (partialDeriv α (factorialNormalize p)) :=
    coeff_partialDeriv_factorialNormalize p α
  ext i j
  rw [hessian, constantCoeff_eq, (shiftedCoeffs_pderiv (shiftedCoeffs_pderiv h j) i) 0]
  simp [factorialProduct, add_comm, add_left_comm]

@[simp] theorem support_factorialNormalize (p : MvPolynomial (Fin n) ℝ) :
    (factorialNormalize p).support = p.support := by
  ext v
  rw [mem_support_iff, mem_support_iff, coeff_factorialNormalize]
  exact (div_ne_zero_iff).trans (and_iff_left (factorialProduct_pos v).ne')

/-- The coefficient form of the criterion used for a factorially normalized polynomial.
For degree zero or one the slice condition is empty. -/
theorem hasLorentzianNormalization_iff_coefficients (p : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    p.HasLorentzianNormalization d ↔
      p.IsHomogeneous d ∧ (∀ v, 0 ≤ p.coeff v) ∧ IsMConvex (p.support : Set (Fin n →₀ ℕ)) ∧
      ∀ α : Fin n →₀ ℕ, (∑ i, α i) + 2 = d →
        HasAtMostOnePositiveEigenvalue
          (Matrix.of fun i j => p.coeff (α + single i 1 + single j 1)) := by
  have hhom : (factorialNormalize p).IsHomogeneous d ↔ p.IsHomogeneous d := by
    constructor
    · intro h v hv
      apply h
      rw [← mem_support_iff, support_factorialNormalize, mem_support_iff]
      exact hv
    · intro h v hv
      apply h
      rwa [← mem_support_iff, support_factorialNormalize, mem_support_iff] at hv
  unfold HasLorentzianNormalization IsLorentzian
  rw [hhom, support_factorialNormalize]
  have hsign (v) : 0 ≤ (factorialNormalize p).coeff v ↔ 0 ≤ p.coeff v := by
    change 0 ≤ p.coeff v / factorialProduct v ↔ _
    rw [le_div_iff₀ (factorialProduct_pos v), zero_mul]
  simp only [hsign, hessian_partialDeriv_factorialNormalize]

/-- Coefficient log-concavity along a coordinate difference, including vanishing endpoints. -/
theorem HasLorentzianNormalization.coeff_mul_le_sq {p : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hp : p.HasLorentzianNormalization d) (γ : Fin n →₀ ℕ) (hγ : (∑ k, γ k) + 2 = d)
    (i j : Fin n) :
    p.coeff (γ + single i 1 + single i 1) * p.coeff (γ + single j 1 + single j 1) ≤
      p.coeff (γ + single i 1 + single j 1) ^ 2 := by
  obtain ⟨_, hnn, _, hslice⟩ := (hasLorentzianNormalization_iff_coefficients p d).mp hp
  rcases (hnn (γ + single i 1 + single i 1)).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]
    exact sq_nonneg _
  · have h := hslice γ hγ (Pi.single i 1) (Pi.single j 1)
    simp only [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply] at h
    exact h hpos

end MvPolynomial

namespace RealRooted.Lorentzian

open Filter Matrix
open scoped Topology

/-- The reverse Cauchy–Schwarz condition is closed under entrywise limits.
Only eventual control of the approximating matrices is needed. -/
theorem hasAtMostOnePositiveEigenvalue_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ℕ} {A : ι → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hlim : ∀ i j, Tendsto (fun s => A s i j) l (𝓝 (B i j)))
    (hA : ∀ᶠ s in l, HasAtMostOnePositiveEigenvalue (A s)) :
    HasAtMostOnePositiveEigenvalue B := by
  have hbil (x y : Fin n → ℝ) : Tendsto (fun s => x ⬝ᵥ A s *ᵥ y) l (𝓝 (x ⬝ᵥ B *ᵥ y)) := by
    unfold dotProduct mulVec
    apply tendsto_finsetSum
    intro i _
    apply tendsto_const_nhds.mul
    exact tendsto_finsetSum _ fun j _ => (hlim i j).mul tendsto_const_nhds
  intro x y hx
  apply le_of_tendsto_of_tendsto ((hbil x x).mul (hbil y y)) ((hbil x y).pow 2)
  filter_upwards [hA, (hbil x x).eventually (eventually_gt_nhds hx)] with s hs hpos
  exact hs x y hpos

end RealRooted.Lorentzian
