/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Nullstellensatz
import AFPublic.Shared.RingTheory.MvPolynomial.WeightSaturation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic

/-! # Transferring a residue between two pairs of equations -/

public section

namespace Ideal

variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  {f g x y h a b c d t : R}

omit [IsDomain R] [DecompositionMonoid R] in
private theorem first_dvd {s : R} (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    (hx : a * f + b * g = x * h) (hy : c * f + d * g = y * h) :
    g ∣ s * (y * a - x * c) := by
  apply hc
  exact ⟨x * d - y * b, by linear_combination y * hx - x * hy⟩

omit [DecompositionMonoid R] in
private theorem transfer {s : R} (hg : g ≠ 0) (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    (hx : a * f + b * g = x * h) (hy : c * f + d * g = y * h)
    (ht : s * (y * a - x * c) = g * t) (z : R) (hz : z * h ∈ span {f, g}) :
    z * t ∈ span {x, y} := by
  obtain ⟨u, v, huv⟩ := mem_span_pair.mp hz
  obtain ⟨l, hl⟩ := first_dvd hc hx huv
  obtain ⟨m, hm⟩ := first_dvd hc hy huv
  refine mem_span_pair.mpr ⟨-m, l, ?_⟩
  apply mul_left_cancel₀ hg
  linear_combination z * ht - y * hl + x * hm

private theorem recover {s : R} (hg : g ≠ 0) (hn : x ≠ 0) (hr : IsRelPrime x y)
    (hx : a * f + b * g = x * h) (hy : c * f + d * g = y * h)
    (ht : s * (y * a - x * c) = g * t) (hz : t ∈ span {x, y}) :
    s * h ∈ span {f, g} := by
  have he : s * (x * d - y * b) = f * t := by
    apply mul_left_cancel₀ hg
    linear_combination s * x * hy - s * y * hx + f * ht
  obtain ⟨u, v, huv⟩ := mem_span_pair.mp hz
  have hl : x ∣ s * a - g * v := by
    apply hr.dvd_of_dvd_mul_left
    exact ⟨s * c + g * u, by linear_combination ht - g * huv⟩
  have hm : x ∣ s * b + f * v := by
    apply hr.dvd_of_dvd_mul_left
    exact ⟨s * d - f * u, by linear_combination -he + f * huv⟩
  obtain ⟨l, hl⟩ := hl
  obtain ⟨m, hm⟩ := hm
  refine mem_span_pair.mpr ⟨l, m, ?_⟩
  apply mul_left_cancel₀ hn
  linear_combination s * hx - f * hl - g * hm

/-- The transition numerator `t` represents a class modulo `(x,y)` with
the same annihilator as the original numerator `h` modulo `(f,g)`. -/
theorem pair_residue_iff (hg : g ≠ 0) (hn : x ≠ 0)
    (hc : IsRelPrime f g) (hr : IsRelPrime x y)
    (hx : a * f + b * g = x * h) (hy : c * f + d * g = y * h)
    (ht : y * a - x * c = g * t) (z : R) :
    z * h ∈ span {f, g} ↔ z * t ∈ span {x, y} :=
  ⟨transfer (s := 1) hg (fun _ hu => by rw [one_mul]; exact hc.symm.dvd_of_dvd_mul_left hu)
      hx hy (by rwa [one_mul]) z,
    recover hg hn hr hx hy (by rw [ht]; ring)⟩

end Ideal

namespace MvPolynomial

variable {σ k : Type*} [Field k]

/-- Support test for the two normal powers. -/
theorem mem_pair_X_pow (x y : σ) (n m : ℕ) (h : MvPolynomial σ k) :
    h ∈ Ideal.span {X x ^ n, X y ^ m} ↔ ∀ d ∈ h.support, n ≤ d x ∨ m ≤ d y := by
  simpa only [X_pow_eq_monomial, Set.image_insert_eq, Set.image_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff] using
    (mem_ideal_span_monomial_image (x := h) (s := {Finsupp.single x n, Finsupp.single y m}))

private theorem normal_relPrime {x y : σ} (h : x ≠ y) (n m : ℕ) :
    IsRelPrime ((X x : MvPolynomial σ k) ^ n) (X y ^ m) :=
  ((prime_X (R := k) (i := x)).irreducible.isRelPrime_iff_not_dvd.mpr
    (mt X_dvd_X.mp h)).pow

private theorem cancel_third {x y z : σ} (hzx : z ≠ x) (hzy : z ≠ y)
    (n m l : ℕ) (t : MvPolynomial σ k)
    (h : X z ^ l * t ∈ Ideal.span {X x ^ n, X y ^ m}) :
    t ∈ Ideal.span {X x ^ n, X y ^ m} := by
  classical
  rw [mem_pair_X_pow] at h ⊢
  intro d hd
  have he : Finsupp.single z l + d ∈ (X z ^ l * t).support := by
    simpa [mem_support_iff, X_pow_eq_monomial] using (mem_support_iff.mp hd)
  simpa [Finsupp.single_apply, hzx, hzy] using h _ he

/-- No residue modulo two relatively prime equations has support on the
simultaneous vanishing of three distinct variables. Each variable may
annihilate the residue only after taking an arbitrary power. The multiplier
`s` clears the common factors of the two equations. -/
theorem mul_mem_pair_of_three_powers {f g h s : MvPolynomial σ k} (hg : g ≠ 0)
    (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    {x y z : σ} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    {n m l : ℕ} (hx : X x ^ n * h ∈ Ideal.span {f, g})
    (hy : X y ^ m * h ∈ Ideal.span {f, g}) (hz : X z ^ l * h ∈ Ideal.span {f, g}) :
    s * h ∈ Ideal.span {f, g} := by
  obtain ⟨a, b, ha⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨c, d, hb⟩ := Ideal.mem_span_pair.mp hy
  obtain ⟨t, ht⟩ := Ideal.first_dvd hc ha hb
  exact Ideal.recover hg (pow_ne_zero _ (X_ne_zero _)) (normal_relPrime hxy n m) ha hb ht
    (cancel_third hzx hzy n m l t (Ideal.transfer hg hc ha hb ht _ hz))

variable {w : σ → ℤ} {p q r : ℤ} {f g h : MvPolynomial σ k}

private theorem homogeneous_solution (hf : f.IsWeightedHomogeneous w p)
    (hg : g.IsWeightedHomogeneous w q) (hh : h.IsWeightedHomogeneous w r)
    (he : h ∈ Ideal.span {f, g}) :
    ∃ a b, a * f + b * g = h ∧ a.IsWeightedHomogeneous w (r - p) := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp he
  refine ⟨weightedHomogeneousComponent w (r - p) a, weightedHomogeneousComponent w (r - q) b,
    ?_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  rw [← weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ hf,
    ← weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ hg,
    sub_add_cancel, sub_add_cancel, ← map_add, hab, hh.weightedHomogeneousComponent_same]

private theorem weight_le_two [Finite σ] {x y : σ} (hxy : x ≠ y)
    (hx : w x = 1) (hy : w y = 1) (hw : ∀ i, i ≠ x → i ≠ y → w i ≤ 0)
    (d : σ →₀ ℕ) : Finsupp.weight w d ≤ (d x : ℤ) + d y := by
  classical
  let := Fintype.ofFinite σ
  rw [Finsupp.weight_eq_sum]
  have h (i : σ) : d i • w i ≤
      (if i = x then (d x : ℤ) else 0) + (if i = y then (d y : ℤ) else 0) := by
    by_cases hix : i = x
    · simp [hix, hxy, hx]
    by_cases hiy : i = y
    · simp [hiy, hxy.symm, hy]
    simp only [ite_eq_right hix, ite_eq_right hiy, add_zero, nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hw i hix hiy)
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem mul_mem_pair_of_two_powers_of_weight [Finite σ] {s : MvPolynomial σ k}
    (hne : g ≠ 0) (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    (hf : f.IsWeightedHomogeneous w p) (hg : g.IsWeightedHomogeneous w q)
    (hh : h.IsWeightedHomogeneous w r) (hr : p + q - 2 < r)
    {x y : σ} (hxy : x ≠ y) (hx : w x = 1) (hy : w y = 1)
    (hw : ∀ i, i ≠ x → i ≠ y → w i ≤ 0)
    {n m : ℕ} (hn : X x ^ n * h ∈ Ideal.span {f, g})
    (hm : X y ^ m * h ∈ Ideal.span {f, g}) :
    weightedHomogeneousComponent w 0 s * h ∈ Ideal.span {f, g} := by
  have hu : IsWeightedHomogeneous w ((X x : MvPolynomial σ k) ^ n) (n : ℤ) := by
    simpa [hx] using (isWeightedHomogeneous_X (R := k) w x).pow n
  have hv : IsWeightedHomogeneous w ((X y : MvPolynomial σ k) ^ m) (m : ℤ) := by
    simpa [hy] using (isWeightedHomogeneous_X (R := k) w y).pow m
  obtain ⟨a, b, ha, hwa⟩ := homogeneous_solution hf hg (hu.mul hh) hn
  obtain ⟨c, d, hb, hwc⟩ := homogeneous_solution hf hg (hv.mul hh) hm
  obtain ⟨t, ht⟩ := Ideal.first_dvd hc ha hb
  have hwc' := hu.mul hwc
  rw [show (n : ℤ) + (m + r - p) = (m : ℤ) + (n + r - p) by ring] at hwc'
  have hwv := (hv.mul hwa).sub hwc'
  have he := congrArg (weightedHomogeneousComponent w (0 + ((m : ℤ) + (n + r - p)))) ht
  rw [weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ hwv] at he
  let u := (0 : ℤ) + (m + (n + r - p))
  have he' : weightedHomogeneousComponent w 0 s * (X y ^ m * a - X x ^ n * c) =
      g * weightedHomogeneousComponent w (u - q) t := by
    rw [he, mul_comm g t, mul_comm g,
      ← weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ hg, sub_add_cancel]
  have hwt := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) (u - q) t
  apply Ideal.recover hne (pow_ne_zero _ (X_ne_zero _)) (normal_relPrime hxy n m) ha hb he'
  rw [mem_pair_X_pow]
  intro v hu'
  have hdeg := hwt (mem_support_iff.mp hu')
  have hle := weight_le_two hxy hx hy hw v
  dsimp only [u] at hdeg
  lia

private theorem const_zero_part (w : σ → ℤ) (s : MvPolynomial σ k) :
    constantCoeff (weightedHomogeneousComponent w 0 s) = constantCoeff s := by
  simp [constantCoeff_eq, coeff_weightedHomogeneousComponent]

private theorem positive_mem (hw : ∀ i, w i ≤ 1) (hp : 0 < p)
    (hf : f.IsWeightedHomogeneous w p) :
    f ∈ Ideal.span (X '' {i | w i = 1}) := by
  rw [mem_ideal_span_X_image]
  intro d hd
  have he := hf (mem_support_iff.mp hd)
  by_contra! h
  have hle : Finsupp.weight w d ≤ 0 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hne : w i ≠ 1 := fun e => Finsupp.mem_support_iff.mp hi (h i e)
    rw [nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by have := hw i; lia)
  exact (not_lt_of_ge hle) (he.symm ▸ hp)

private theorem two_positive {s : MvPolynomial σ k} (hs : constantCoeff s ≠ 0)
    (hne : g ≠ 0) (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    (hw : ∀ i, w i ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hf : f.IsWeightedHomogeneous w p) (hg : g.IsWeightedHomogeneous w q) :
    ∃ x y, x ≠ y ∧ w x = 1 ∧ w y = 1 := by
  have hfg := positive_mem hw hp hf
  have hgg := positive_mem hw hq hg
  by_contra! hn
  have hnonempty : {i | w i = 1}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, Set.image_empty, Ideal.span_empty] at hgg
    exact hne hgg
  obtain ⟨i, hi⟩ := hnonempty
  have he : {j | w j = 1} = {i} := by
    ext j
    exact ⟨fun hj => by_contra fun hji => hn j i hji hj hi,
      fun h => (Set.mem_singleton_iff.mp h).symm ▸ hi⟩
  rw [he, Set.image_singleton, Ideal.mem_span_singleton] at hfg hgg
  obtain ⟨u, hu⟩ := hfg
  obtain ⟨v, hv⟩ := hgg
  obtain ⟨d, hd⟩ := hc v ⟨u, by rw [hu, hv]; ring⟩
  have hv' : v ≠ 0 := right_ne_zero_of_mul (hv ▸ hne)
  have he' : s = X i * d := by
    apply mul_right_cancel₀ hv'
    rw [hd, hv]
    ring
  exact hs (by rw [he']; simp)

private theorem component_mul_mem_pair (hf : f.IsWeightedHomogeneous w p)
    (hg : g.IsWeightedHomogeneous w q) (hh : h.IsWeightedHomogeneous w r)
    {a : MvPolynomial σ k} (hem : a * h ∈ Ideal.span {f, g}) (l : ℤ) :
    weightedHomogeneousComponent w l a * h ∈ Ideal.span {f, g} := by
  have hcomp (b : MvPolynomial σ k) {c : MvPolynomial σ k} {j : ℤ}
      (hcc : c.IsWeightedHomogeneous w j) :
      weightedHomogeneousComponent w (l + r) (b * c) =
        weightedHomogeneousComponent w (l + r - j) b * c := by
    rw [← weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ hcc, sub_add_cancel]
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hem
  have hb := congrArg (weightedHomogeneousComponent w (l + r)) hbc
  rw [map_add, hcomp _ hf, hcomp _ hg,
    weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ hh] at hb
  exact Ideal.mem_span_pair.mpr ⟨_, _, hb⟩

/-- The local residue bound on a normal slice. The factors need be relatively
prime only near the origin, as expressed by the denominator `s` in `hc`.
Both the pole orders and the local denominators can vary by coordinate.
A class of weight strictly above the socle bound cannot be supported on
the locus where all positive-weight variables vanish. -/
theorem exists_mul_mem_pair_of_normal_support [Finite σ] {s : MvPolynomial σ k}
    (hs : constantCoeff s ≠ 0) (hne : g ≠ 0) (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    (hw : ∀ i, w i ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hf : f.IsWeightedHomogeneous w p) (hg : g.IsWeightedHomogeneous w q)
    (hh : h.IsWeightedHomogeneous w r) (hr : p + q - 2 < r)
    (hl : ∀ i, w i = 1 → ∃ (n : ℕ) (u : MvPolynomial σ k),
      constantCoeff u ≠ 0 ∧ u * (X i ^ n * h) ∈ Ideal.span {f, g}) :
    ∃ v : MvPolynomial σ k, constantCoeff v ≠ 0 ∧ v * h ∈ Ideal.span {f, g} := by
  classical
  let I := {i : σ // w i = 1}
  let := Fintype.ofFinite I
  choose n u hu hmem using fun i : I => hl i.val i.property
  let e := ∏ i : I, u i
  have he : constantCoeff e ≠ 0 := by
    unfold e
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  let e₀ := weightedHomogeneousComponent w 0 e
  have he₀ : constantCoeff e₀ ≠ 0 := (const_zero_part w e).symm ▸ he
  have hlocal (i : I) : X i.val ^ n i * (e₀ * h) ∈ Ideal.span {f, g} := by
    let a := X i.val ^ n i * h
    have ha := ((isWeightedHomogeneous_X (R := k) w i.val).pow (n i)).mul hh
    have hem : e * a ∈ Ideal.span {f, g} :=
      Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem u (Finset.mem_univ i)) _)
        (hmem i)
    rw [mul_left_comm]
    exact component_mul_mem_pair hf hg ha hem 0
  obtain ⟨x, y, hxy, hx, hy⟩ := two_positive hs hne hc hw hp hq hf hg
  by_cases hz : ∃ z, z ≠ x ∧ z ≠ y ∧ w z = 1
  · obtain ⟨z, hzx, hzy, hz⟩ := hz
    refine ⟨s * e₀, by rw [map_mul]; exact mul_ne_zero hs he₀, ?_⟩
    rw [mul_assoc]
    exact mul_mem_pair_of_three_powers hne hc hxy hzx hzy
      (hlocal ⟨x, hx⟩) (hlocal ⟨y, hy⟩) (hlocal ⟨z, hz⟩)
  · have hrest (i : σ) (hix : i ≠ x) (hiy : i ≠ y) : w i ≤ 0 := by
      have hne' : w i ≠ 1 := fun h => hz ⟨i, hix, hiy, h⟩
      have := hw i
      lia
    refine ⟨weightedHomogeneousComponent w 0 s * e₀, ?_, ?_⟩
    · rw [map_mul, const_zero_part]
      exact mul_ne_zero hs he₀
    rw [mul_assoc]
    exact mul_mem_pair_of_two_powers_of_weight hne hc hf hg
      ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul hh) (by lia)
      hxy hx hy hrest (hlocal ⟨x, hx⟩) (hlocal ⟨y, hy⟩)

open scoped Pointwise

/-- A homogeneous support test on the positive coordinate subspace.
If the only possible common zero there is the origin, powers of all
positive coordinates belong locally to the ideal, with one common
denominator. Nonpositive weights may include zero. -/
theorem exists_mul_pow_mem_of_positive_slice [Finite σ] (K : Type*) [Field K]
    [Algebra k K] [IsAlgClosed K] (J : Ideal (MvPolynomial σ k))
    (hw : ∀ i, w i ≤ 1)
    (hj : ∀ a ∈ J, ∀ l, weightedHomogeneousComponent w l a ∈ J)
    (hz : ∀ x ∈ zeroLocus K J, (∀ i, w i ≤ 0 → x i = 0) → ∀ i, x i = 0) :
    ∃ (n : ℕ) (u : MvPolynomial σ k), constantCoeff u ≠ 0 ∧
      ∀ i, w i = 1 → u * X i ^ n ∈ J := by
  classical
  let := Fintype.ofFinite σ
  let I := Ideal.span (Set.range fun i : {i // w i ≤ 0} => (X i.val : MvPolynomial σ k))
  have hrad : idealOfVars σ k ≤ (J ⊔ I).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩ x hx
    rw [aeval_X]
    apply hz x (fun a ha => hx a (Ideal.mem_sup_left ha)) _ i
    intro j h
    simpa using hx (X j) (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨j, h⟩, rfl⟩))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (fg_idealOfVars σ k)
  let P := Ideal.span {a : MvPolynomial σ k | ∃ l : ℤ, n ≤ l ∧ a.IsWeightedHomogeneous w l}
  have hle : P ≤ J ⊔ I • P := by
    apply Ideal.span_le.mpr
    rintro a ⟨l, hl, ha⟩
    have han : a ∈ idealOfVars σ k ^ n := by
      rw [mem_pow_idealOfVars_iff]
      intro d hd
      have h := ha (mem_support_iff.mp hd)
      have hd' : Finsupp.weight w d ≤ (d.degree : ℤ) := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, Nat.cast_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [nsmul_eq_mul]
        exact mul_le_of_le_one_right (by positivity) (hw i)
      lia
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp (hn han)
    obtain ⟨e, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
    have he := congrArg (weightedHomogeneousComponent w l) hbc
    rw [map_add, map_sum, ha.weightedHomogeneousComponent_same] at he
    rw [← he]
    apply Submodule.add_mem_sup (hj b hb l)
    apply Submodule.sum_mem
    intro i _
    have hcomp := weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous
      (l - w i.val) (e i) (isWeightedHomogeneous_X (R := k) w i.val)
    rw [sub_add_cancel] at hcomp
    rw [hcomp, mul_comm]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩)
      (Ideal.subset_span ⟨l - w i.val, by have := i.property; lia,
        weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩)
  obtain ⟨u, hu, huP⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    P.fg_of_isNoetherianRing le_rfl hle
  refine ⟨n, u, ?_, fun i hi => huP (Submodule.smul_mem_pointwise_smul _ _ _ ?_)⟩
  · have hi : I ≤ RingHom.ker (constantCoeff (σ := σ) (R := k)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simp
    have he := RingHom.mem_ker.mp (hi hu)
    rw [map_sub, map_one, sub_eq_zero] at he
    exact he ▸ one_ne_zero
  · exact Ideal.subset_span ⟨n, le_rfl, by simpa [hi] using
      (isWeightedHomogeneous_X (R := k) w i).pow n⟩

/-- If a class above the weight bound survives at the origin, it must
survive at some nonzero point on the positive coordinate subspace.
The point can be taken over any algebraically closed extension. -/
theorem exists_positive_point_of_pair_residue [Finite σ] (K : Type*) [Field K]
    [Algebra k K] [IsAlgClosed K] {s : MvPolynomial σ k}
    (hs : constantCoeff s ≠ 0) (hne : g ≠ 0) (hc : ∀ u, g ∣ f * u → g ∣ s * u)
    (hw : ∀ i, w i ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hf : f.IsWeightedHomogeneous w p) (hg : g.IsWeightedHomogeneous w q)
    (hh : h.IsWeightedHomogeneous w r) (hr : p + q - 2 < r)
    (hbad : ∀ v, v * h ∈ Ideal.span {f, g} → constantCoeff v = 0) :
    ∃ x : σ → K, x ≠ 0 ∧ (∀ i, w i ≤ 0 → x i = 0) ∧
      ∀ v, v * h ∈ Ideal.span {f, g} → aeval x v = 0 := by
  let J := (Ideal.span {f, g}).colon {h}
  have hj : ∀ a ∈ J, ∀ l, weightedHomogeneousComponent w l a ∈ J := fun a ha l ↦
    Submodule.mem_colon_singleton.mpr
      (component_mul_mem_pair hf hg hh (Submodule.mem_colon_singleton.mp ha) l)
  by_contra hn
  have hz : ∀ x ∈ zeroLocus K J, (∀ i, w i ≤ 0 → x i = 0) → ∀ i, x i = 0 := by
    intro x hx hzero i
    by_contra hne'
    exact hn ⟨x, fun he ↦ hne' (congrFun he i), hzero,
      fun v hv ↦ hx v (Submodule.mem_colon_singleton.mpr hv)⟩
  obtain ⟨n, u, hu, hm⟩ := exists_mul_pow_mem_of_positive_slice K J hw hj hz
  obtain ⟨v, hv, hmem⟩ := exists_mul_mem_pair_of_normal_support hs hne hc hw hp hq hf hg hh hr
    (fun i hi => ⟨n, u, hu, by
      rw [← mul_assoc]
      exact Submodule.mem_colon_singleton.mp (hm i hi)⟩)
  exact hv (hbad v hmem)

end MvPolynomial
