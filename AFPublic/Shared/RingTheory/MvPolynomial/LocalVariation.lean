/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.FirstVariation
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# Local independence from first variations

The first coefficient of a line restriction vanishes on the square of the
evaluation kernel. A nonzero two-by-two minor of first coefficients detects
independence of two vanishing polynomials modulo that square.
-/

public section

noncomputable section

namespace MvPolynomial

open scoped Polynomial

variable {K k σ : Type} [Field K] [Field k] [Algebra K k]

private def lineAtOver (x v : σ → k) : MvPolynomial σ K →+* k[X] :=
  (lineAt x v).toRingHom.comp (map (algebraMap K k))

private theorem coeff_zero_lineAtOver (x v : σ → k) (p : MvPolynomial σ K) :
    (lineAtOver x v p).coeff 0 = aeval x p := by
  change (lineAt x v (map (algebraMap K k) p)).coeff 0 = _
  rw [coeff_zero_lineAt, eval_map, aeval_def]

private theorem coeff_one_lineAtOver_of_mem_sq (x v : σ → k) {p : MvPolynomial σ K}
    (h : p ∈ RingHom.ker (aeval (R := K) x).toRingHom ^ 2) :
    (lineAtOver x v p).coeff 1 = 0 := by
  rw [pow_two] at h
  refine Submodule.mul_induction_on h ?_ ?_
  · intro r hr s hs
    have hr₀ : aeval x r = 0 := RingHom.mem_ker.mp hr
    have hs₀ : aeval x s = 0 := RingHom.mem_ker.mp hs
    simp only [map_mul, Polynomial.mul_coeff_one, coeff_zero_lineAtOver,
      hr₀, hs₀, zero_mul, mul_zero, add_zero]
  · intro r s hr hs
    rw [map_add, Polynomial.coeff_add, hr, hs, add_zero]

/-- Two nonzero first-variation directions certify independence of two relations
in the evaluation ideal modulo its square. -/
theorem pair_independent_of_lineAt (x y z : σ → k) {f g : MvPolynomial σ K}
    (hf : aeval x f = 0) (hg : aeval x g = 0)
    (hi : (lineAt x y (map (algebraMap K k) f)).coeff 1 *
          (lineAt x z (map (algebraMap K k) g)).coeff 1 ≠
        (lineAt x z (map (algebraMap K k) f)).coeff 1 *
          (lineAt x y (map (algebraMap K k) g)).coeff 1)
    (a b : MvPolynomial σ K)
    (hab : a * f + b * g ∈ RingHom.ker (aeval (R := K) x).toRingHom ^ 2) :
    a ∈ RingHom.ker (aeval (R := K) x).toRingHom ∧
      b ∈ RingHom.ker (aeval (R := K) x).toRingHom := by
  have hline (v : σ → k) : aeval x a * (lineAtOver x v f).coeff 1 +
      aeval x b * (lineAtOver x v g).coeff 1 = 0 := by
    have h := coeff_one_lineAtOver_of_mem_sq x v hab
    simpa only [map_add, map_mul, Polynomial.coeff_add, Polynomial.mul_coeff_one,
      coeff_zero_lineAtOver, hf, hg, mul_zero, add_zero] using h
  let d := (lineAtOver x y f).coeff 1 * (lineAtOver x z g).coeff 1 -
    (lineAtOver x z f).coeff 1 * (lineAtOver x y g).coeff 1
  have hd : d ≠ 0 := sub_ne_zero.mpr hi
  have ha : aeval x a * d = 0 := by
    dsimp only [d]
    linear_combination (lineAtOver x z g).coeff 1 * hline y -
      (lineAtOver x y g).coeff 1 * hline z
  have hb : aeval x b * d = 0 := by
    dsimp only [d]
    linear_combination (lineAtOver x y f).coeff 1 * hline z -
      (lineAtOver x z f).coeff 1 * hline y
  exact ⟨RingHom.mem_ker.mpr ((mul_eq_zero.mp ha).resolve_right hd),
    RingHom.mem_ker.mpr ((mul_eq_zero.mp hb).resolve_right hd)⟩

end MvPolynomial
