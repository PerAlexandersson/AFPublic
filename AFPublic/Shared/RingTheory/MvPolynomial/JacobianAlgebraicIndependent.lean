/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import AFPublic.Shared.LinearAlgebra.Matrix.GenericRank
import TauCeti.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# The characteristic-zero Jacobian criterion for algebraic independence

We prove the characteristic-zero replacement for the first half of Tau Ceti
`TauCeti/RingTheory/MvPolynomial/Dominant.lean` at commit `b2350004` (Apache-2.0).
We use AF's generic rank instead of the power-series order argument: surjectivity
at one point gives full row rank over the fraction field. Differentiating a
polynomial relation and applying row independence gives relations for every
partial derivative. Induction on total degree then makes the relation constant;
in characteristic zero, a polynomial with all partial derivatives zero is constant.

This deliberate characteristic-zero specialization supports companion §prelim and
DW Theorem 2.7. It avoids the power-series and directional-order dependency chain.

## Main declarations

* `MvPolynomial.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero`:
  a polynomial map with surjective Jacobian at one point has independent components.
* `MvPolynomial.eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt_of_charZero`:
  a polynomial vanishing on its image is zero.
-/

public section

namespace MvPolynomial

open Matrix

variable {K σ ι : Type*} [Field K] [CharZero K]

private theorem eq_C_of_pderiv_eq_zero {q : MvPolynomial ι K}
    (hq : ∀ i, pderiv i q = 0) : q = C (q.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (Finsupp.ext h)
    have heq : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      Finsupp.sub_add_single_one_cancel hi
    have hc := congrArg (fun r : MvPolynomial ι K ↦ r.coeff (m - Finsupp.single i 1))
      (hq i)
    simp only [coeff_pderiv, heq, AddMonoidAlgebra.coeff_zero] at hc
    have hnat : (((m - (Finsupp.single i 1 : ι →₀ ℕ)) i : K) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero ((m - (Finsupp.single i 1 : ι →₀ ℕ)) i)
    have hcoeff : q.coeff m = 0 := (mul_eq_zero.mp hc).resolve_right hnat
    rw [hcoeff, coeff_C_of_ne_zero hm]

/-- In characteristic zero, a polynomial family with surjective Jacobian at a point
is algebraically independent. Full generic rank reduces differentiated relations
to relations of strictly smaller total degree. -/
theorem algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero
    [Fintype σ] [Finite ι] {p : ι → MvPolynomial σ K} {v : σ → K}
    (hJ : (TauCeti.jacobiMatrixAt p v).mulVec.Surjective) :
    AlgebraicIndependent K p := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let J : Matrix ι σ (MvPolynomial σ K) := fun i j ↦ pderiv j (p i)
  let F := FractionRing (MvPolynomial σ K)
  let φ : MvPolynomial σ K →+* F := algebraMap _ _
  have heval : J.map (eval v) = TauCeti.jacobiMatrixAt p v := by
    ext i j
    exact (TauCeti.jacobiMatrixAt_apply p v i j).symm
  have hrank : (J.map (eval v)).rank = Fintype.card ι := by
    rw [heval]
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mp hJ
  have hfull : (J.map φ).rank = Fintype.card ι := by
    exact le_antisymm (Matrix.rank_le_card_height _)
      (hrank ▸ Matrix.rank_map_eval_le_genericRank J v)
  have hli : LinearIndependent F (J.map φ).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hfull]
  have hderiv {q : MvPolynomial ι K} (hq : aeval p q = 0) (i : ι) :
      aeval p (pderiv i q) = 0 := by
    have hrel : ∑ i, φ (aeval p (pderiv i q)) • (J.map φ).row i = 0 := by
      ext j
      have hd := congrArg (fun r : MvPolynomial σ K ↦ φ (pderiv j r)) hq
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      change ∑ i, φ (aeval p (pderiv i q)) * φ (pderiv j (p i)) = 0
      simpa only [pderiv_aeval, map_sum, map_mul, map_zero] using hd
    have hi := Fintype.linearIndependent_iff.1 hli _ hrel i
    apply (IsFractionRing.injective (MvPolynomial σ K) F)
    change φ (aeval p (pderiv i q)) = φ 0
    simpa only [map_zero] using hi
  refine algebraicIndependent_iff.2 fun q hq ↦ ?_
  have hzero : ∀ n (q : MvPolynomial ι K), q.totalDegree = n → aeval p q = 0 → q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hdeg hq
      have hconst : q = C (q.coeff 0) := by
        by_cases hn : n = 0
        · exact totalDegree_eq_zero_iff_eq_C.1 (hdeg.trans hn)
        · exact eq_C_of_pderiv_eq_zero fun i ↦ ih (pderiv i q).totalDegree (by
            have := totalDegree_pderiv_le i q
            lia) _ rfl (hderiv hq i)
      rw [hconst, aeval_C] at hq
      have hc : q.coeff 0 = 0 := by simpa only [algebraMap_eq, C_eq_zero] using hq
      rw [hconst, hc, map_zero]
  exact hzero q.totalDegree q rfl hq

/-- A polynomial vanishing on the image of a polynomial map with surjective Jacobian
at one point is zero, over a characteristic-zero field. -/
theorem eq_zero_of_forall_eval_eq_zero_of_mulVec_surjective_jacobiMatrixAt_of_charZero
    [Fintype σ] [Finite ι] {p : ι → MvPolynomial σ K} {v : σ → K}
    (hJ : (TauCeti.jacobiMatrixAt p v).mulVec.Surjective) {q : MvPolynomial ι K}
    (hq : ∀ x : σ → K, eval (fun i ↦ eval x (p i)) q = 0) : q = 0 := by
  have hp := algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hJ
  refine hp.eq_zero_of_aeval_eq_zero q (MvPolynomial.funext fun x ↦ ?_)
  rw [map_zero, aeval_eq_bind₁, ← hq x]
  simpa only [aeval_eq_eval] using aeval_bind₁ x p q

end MvPolynomial
