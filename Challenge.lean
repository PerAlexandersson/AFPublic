module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.Order
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Finiteness of stretched Littlewood–Richardson polynomials

Fix the value at one. We allow all triples of partitions, with no bound on
the size or the number of parts. For each polynomial the same triple must
give its values at every positive integer.

We use the tableau definition of the Littlewood–Richardson coefficient.
In `TauCeti.LRTableau a c b` the shape is `c / a` and the content is `b`.
The rows are weakly increasing, columns strictly increasing, and every
prefix of the word read right to left from the top row down contains at
least as many copies of each letter as of its successor.
-/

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
  sorry

end StretchedLRFiniteness.Palomar
