/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.LocalPair
public import Mathlib.Algebra.MvPolynomial.PDeriv
import AFPublic.Shared.RingTheory.MvPolynomial.GradientMinor
import AFPublic.Shared.RingTheory.MvPolynomial.HeightIndependent
import Mathlib.Tactic

/-!
# Local parameters at a split quadratic point

For `local-lemma-4`, choose two partial derivatives spanning the
localized prime. After clearing denominators the equation is a
quadratic in these generators, with discriminant outside the prime.
-/

public section

namespace MvPolynomial

open scoped Polynomial

variable {K k σ : Type} [Field K] [Field k] [Algebra K k]

private theorem coeff_two_product (p q : k[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]

private theorem coeff_two_triple (p q r : k[X]) (hq : q.coeff 0 = 0)
    (hr : r.coeff 0 = 0) :
    (p * q * r).coeff 2 = p.coeff 0 * q.coeff 1 * r.coeff 1 := by
  rw [coeff_two_product, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one]
  simp [hq, hr]

private theorem discriminant_ne_zero {r s t a b c d u : k} (hu : u ≠ 0)
    (ha : r * a ^ 2 + s * a * c + t * c ^ 2 = 0)
    (hb : r * b ^ 2 + s * b * d + t * d ^ 2 = 0)
    (hc : r * (a + b) ^ 2 + s * (a + b) * (c + d) + t * (c + d) ^ 2 = u) :
    s ^ 2 - 4 * r * t ≠ 0 := by
  have he : 2 * r * a * b + s * (a * d + b * c) + 2 * t * c * d = u := by
    linear_combination hc - ha - hb
  intro hz
  apply pow_ne_zero 2 hu
  rw [← he]
  linear_combination (a * d - b * c) ^ 2 * hz +
    4 * (r * b ^ 2 + s * b * d + t * d ^ 2) * ha

private theorem clear_quadratic (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (a b F : MvPolynomial σ K) (hF : F ∈ P)
    (hgen : ∀ q ∈ P, ∃ d ∉ P, d * q ∈ Ideal.span {a, b})
    (hlin : ∀ d u v, u * a + v * b = d * F → u ∈ P ∧ v ∈ P) :
    ∃ d ∉ P, ∃ r s t, d * F = r * a ^ 2 + s * a * b + t * b ^ 2 := by
  obtain ⟨d, hd, he⟩ := hgen F hF
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp he
  obtain ⟨hu, hv⟩ := hlin d u v huv
  obtain ⟨e, he, hu'⟩ := hgen u hu
  obtain ⟨f, hf, hv'⟩ := hgen v hv
  obtain ⟨i, j, hij⟩ := Ideal.mem_span_pair.mp hu'
  obtain ⟨m, n, hmn⟩ := Ideal.mem_span_pair.mp hv'
  refine ⟨e * f * d, ?_, f * i, f * j + e * m, e * n, ?_⟩
  · exact ‹P.IsPrime›.mul_notMem (‹P.IsPrime›.mul_notMem he hf) hd
  linear_combination -e * f * huv - f * a * hij - e * b * hmn

variable [Finite σ]

/-- The two partial derivatives give local generators with a quadratic
relation whose discriminant is a unit at the prime. -/
theorem exists_node_parameters (x y z : σ → k) (F : MvPolynomial σ K) (u : kˣ)
    (hh : (RingHom.ker (aeval (R := K) x).toRingHom).height ≤ 2)
    (hF : aeval x F = 0) (hgrad : ∀ i, aeval x (pderiv i F) = 0)
    (hs : ∀ s t : k, let p := lineAt x (s • y + t • z) (map (algebraMap K k) F)
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t)) :
    ∃ a b : MvPolynomial σ K, aeval x a = 0 ∧ aeval x b = 0 ∧
      (∀ q : MvPolynomial σ K, aeval x q = 0 ↔
        ∃ d : MvPolynomial σ K, aeval x d ≠ 0 ∧ d * q ∈ Ideal.span {a, b}) ∧
      (∀ r s : MvPolynomial σ K, r * a + s * b ∈ RingHom.ker (aeval x).toRingHom ^ 2 →
        aeval x r = 0 ∧ aeval x s = 0) ∧
      ∃ d r s t : MvPolynomial σ K, aeval x d ≠ 0 ∧
        d * F = r * a ^ 2 + s * a * b + t * b ^ 2 ∧ aeval x (s ^ 2 - 4 * r * t) ≠ 0 := by
  let : Fintype σ := Fintype.ofFinite σ
  let L (w : σ → k) := (lineAt x w).toRingHom.comp (map (algebraMap K k))
  have h0 (w : σ → k) (p : MvPolynomial σ K) : (L w p).coeff 0 = aeval x p := by
    change (lineAt x w (map (algebraMap K k) p)).coeff 0 = _
    rw [coeff_zero_lineAt, eval_map, aeval_def]
  obtain ⟨i, j, hminor⟩ := exists_gradient_minor_of_split x y z (map (algebraMap K k) F)
    u (fun s t ↦ (hs s t).2.2)
  rw [pderiv_map, pderiv_map] at hminor
  let a := pderiv i F
  let b := pderiv j F
  have ha : aeval x a = 0 := hgrad i
  have hb : aeval x b = 0 := hgrad j
  obtain ⟨ι, _, e, hi, hc⟩ := exists_independent_of_height_le (n := 2) hh
  have hgen := local_pair_iff x y z hi hc ha hb hminor
  refine ⟨a, b, ha, hb, hgen, pair_independent_of_lineAt x y z ha hb hminor, ?_⟩
  let P := RingHom.ker (aeval (R := K) x).toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hlin (d r s : MvPolynomial σ K) (he : r * a + s * b = d * F) :
      r ∈ P ∧ s ∈ P := by
    have hl (w : σ → k) (hw : (L w F).coeff 1 = 0) :
        aeval x r * (L w a).coeff 1 + aeval x s * (L w b).coeff 1 = 0 := by
      have h := congrArg (fun q ↦ (L w q).coeff 1) he
      simpa only [map_add, map_mul, Polynomial.coeff_add, Polynomial.mul_coeff_one,
        h0, ha, hb, hF, hw, mul_zero, add_zero, zero_add] using h
    have hy : (L y F).coeff 1 = 0 := by simpa [L] using (hs 1 0).2.1
    have hz : (L z F).coeff 1 = 0 := by simpa [L] using (hs 0 1).2.1
    let D := (L y a).coeff 1 * (L z b).coeff 1 - (L z a).coeff 1 * (L y b).coeff 1
    have hD : D ≠ 0 := sub_ne_zero.mpr hminor
    change aeval x r = 0 ∧ aeval x s = 0
    constructor
    · apply (mul_eq_zero.mp (show aeval x r * D = 0 from ?_)).resolve_right hD
      dsimp only [D]
      linear_combination (L z b).coeff 1 * hl y hy - (L y b).coeff 1 * hl z hz
    · apply (mul_eq_zero.mp (show aeval x s * D = 0 from ?_)).resolve_right hD
      dsimp only [D]
      linear_combination (L y a).coeff 1 * hl z hz - (L z a).coeff 1 * hl y hy
  obtain ⟨d, hd, r, s, t, he⟩ := clear_quadratic P a b F hF
    (fun q hq ↦ (hgen q).mp hq) hlin
  have hd' : aeval x d ≠ 0 := hd
  refine ⟨d, r, s, t, hd', he, ?_⟩
  have hq (m n : k) :
      let w := m • y + n • z
      aeval x r * (L w a).coeff 1 ^ 2 +
        aeval x s * (L w a).coeff 1 * (L w b).coeff 1 +
        aeval x t * (L w b).coeff 1 ^ 2 = aeval x d * (u.val * (m * n)) := by
    let w := m • y + n • z
    have he' : d * F = r * a * a + s * a * b + t * b * b := by
      rw [he, pow_two, pow_two, mul_assoc r, mul_assoc t]
    have h := congrArg (fun q ↦ (L w q).coeff 2) he'.symm
    have ha' := (h0 w a).trans ha
    have hb' := (h0 w b).trans hb
    have hs' : (L w F).coeff 0 = 0 ∧ (L w F).coeff 1 = 0 ∧
        (L w F).coeff 2 = u.val * (m * n) := hs m n
    simp only [map_add, map_mul, Polynomial.coeff_add, coeff_two_triple _ _ _ ha' ha',
      coeff_two_triple _ _ _ ha' hb', coeff_two_triple _ _ _ hb' hb'] at h
    rw [coeff_two_product, hs'.1, hs'.2.1, hs'.2.2] at h
    simpa only [h0, mul_zero, add_zero, pow_two, ← mul_assoc] using h
  rw [map_sub, map_pow, map_mul, map_mul, map_ofNat]
  apply discriminant_ne_zero (a := (L y a).coeff 1) (b := (L z a).coeff 1)
    (c := (L y b).coeff 1) (d := (L z b).coeff 1) (mul_ne_zero hd' u.ne_zero)
  · simpa using hq 1 0
  · simpa using hq 0 1
  · simpa [L, coeff_one_lineAt_add] using hq 1 1

end MvPolynomial
