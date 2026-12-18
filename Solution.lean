module

public import AFPublic.StretchedLRFiniteness.EhrhartPolynomials

public section

open Polynomial

namespace StretchedLRFiniteness.Palomar

/-- Multiply every row length by the stretching factor. -/
@[expose] def stretchRows (n : ℕ) (D : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (D.colLen 0) => n * D.rowLen i)
    (fun _ _ h => Nat.mul_le_mul_left n (D.rowLen_anti _ _ h))

/-- The finiteness assertion in King, Tollu and Toumazet, Conjecture 3.3.
This includes zero. We require agreement at positive integers only. -/
theorem finite_stretched_lr_polynomials (k : ℕ) :
    {p : ℚ[X] | p.eval 1 = k ∧ ∃ a b c : YoungDiagram,
      ∀ n : ℕ, 1 ≤ n → p.eval (n : ℚ) =
        Nat.card (TauCeti.LRTableau (stretchRows n a) (stretchRows n c)
          (stretchRows n b))}.Finite := by
  exact StretchedLRFiniteness.finite_lrEhrhartPolynomials k

end StretchedLRFiniteness.Palomar
