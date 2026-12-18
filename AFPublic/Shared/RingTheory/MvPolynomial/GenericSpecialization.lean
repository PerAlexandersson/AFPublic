/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Coefficients of a line specialization

Specializing one block of variables along an affine line gives a univariate
polynomial whose coefficients are polynomials in the other block.
-/

public section

namespace MvPolynomial

/-- Each coefficient along a line in the second block is a polynomial in the first block,
whose evaluation commutes with extension of the coefficient field. -/
theorem exists_line_coeff_polynomial {L k σ α : Type} [Field L] [Field k] [Algebra L k]
    (x v : σ → L) (p : MvPolynomial (α ⊕ σ) ℤ) (n : ℕ) :
    ∃ q : MvPolynomial α L, ∀ u : α → k,
      aeval u q = (aeval (R := ℤ)
        (Sum.elim (fun i ↦ Polynomial.C (u i))
          (fun j ↦ Polynomial.C (algebraMap L k (x j)) +
            Polynomial.X * Polynomial.C (algebraMap L k (v j)))) p).coeff n := by
  let w : α ⊕ σ → Polynomial (MvPolynomial α L) :=
    Sum.elim (fun i ↦ Polynomial.C (X i))
      (fun j ↦ Polynomial.C (C (x j)) + Polynomial.X * Polynomial.C (C (v j)))
  let P := aeval (R := ℤ) w p
  refine ⟨P.coeff n, ?_⟩
  intro u
  let f : MvPolynomial α L →+* k := (aeval u).toRingHom
  let y : α ⊕ σ → Polynomial k :=
    Sum.elim (fun i ↦ Polynomial.C (u i))
      (fun j ↦ Polynomial.C (algebraMap L k (x j)) +
        Polynomial.X * Polynomial.C (algebraMap L k (v j)))
  have h : (Polynomial.mapRingHom f).comp (aeval (R := ℤ) w).toRingHom =
      (aeval (R := ℤ) y).toRingHom := by
    apply ringHom_ext'
    · exact RingHom.ext_int _ _
    · rintro (i | j) <;> simp [w, y, f]
  have he := DFunLike.congr_fun h p
  change P.map f = aeval (R := ℤ) y p at he
  change f (P.coeff n) = (aeval (R := ℤ) y p).coeff n
  rw [← Polynomial.coeff_map, he]

end MvPolynomial
