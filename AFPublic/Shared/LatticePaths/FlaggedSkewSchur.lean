/- Adapted for Lean 4.36 and the AFPublic module hierarchy. -/
module

public import AFPublic.Shared.LatticePaths.JacobiTrudi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Flagged skew Schur polynomials on a finite alphabet -/

@[expose] public section

namespace LatticePath

open Finset MvPolynomial

/-- On the one-based tableau alphabet, entry `j+1` has variable `X j`.
Zero and letters above `n` have weight zero. -/
noncomputable def finLetterWeight (R : Type*) [CommSemiring R] (n : ℕ) :
    ℕ → MvPolynomial (Fin n) R
  | 0 => 0
  | j + 1 => if h : j < n then X ⟨j, h⟩ else 0

/-- The polynomial enumerating flagged skew tableaux on the finite alphabet `1,...,n`. -/
noncomputable def flaggedSkewSchurFin (R : Type*) [CommSemiring R] {rows : ℕ} (n : ℕ)
    (lam mu a b : Fin rows → ℕ) : MvPolynomial (Fin n) R :=
  flaggedSkewSchur (finLetterWeight R n) lam mu a b

theorem sum_finLetterWeight (R : Type*) [CommSemiring R] (n : ℕ) :
    ∑ j ∈ Icc 1 n, finLetterWeight R n j = ∑ i, X i := by
  symm
  apply sum_bij (fun (i : Fin n) _ => i.val + 1)
  · intro i _
    exact mem_Icc.mpr ⟨by lia, i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro j hj
    obtain ⟨hj, hn⟩ := mem_Icc.mp hj
    exact ⟨⟨j - 1, by lia⟩, mem_univ _, by simp; lia⟩
  · intro i _
    simp [finLetterWeight, i.isLt]

theorem flaggedSkewSchurFin_isHomogeneous (R : Type*) [CommSemiring R] {rows : ℕ}
    (n : ℕ) (lam mu a b : Fin rows → ℕ) :
    (flaggedSkewSchurFin R n lam mu a b).IsHomogeneous (∑ i, (lam i - mu i)) := by
  have hletter (j : ℕ) : (finLetterWeight R n j).IsHomogeneous 1 := by
    cases j with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j =>
      simp only [finLetterWeight]
      split
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
  have hrow (row : Multiset ℕ) :
      ((row.map (finLetterWeight R n)).prod).IsHomogeneous row.card := by
    induction row using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin n) R
    | cons x s ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm 1] using
        (hletter x).mul ih
  apply IsHomogeneous.sum
  intro T _
  apply IsHomogeneous.prod
  intro i _
  have hh := hrow (T i)
  have hcard : ((T i : Sym ℕ _) : Multiset ℕ).card = lam i - mu i := (T i).property
  rwa [hcard] at hh

end LatticePath
