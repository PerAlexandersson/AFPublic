/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.PrimeSquareTaylor
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-! # Three independent sections with squarefree linear combinations -/

public section

namespace MvPolynomial

variable {k σ : Type*} [Field k]

/-- At a simple root in one variable the last congruence follows from
the others, provided the two roots coincide at a point of the prime. -/
theorem prime_dvd_sub_of_simple_coordinate {R ι : Type*} [CommRing R] [Finite ι]
    (P : MvPolynomial ι R) (u v : ι → R) (j : ι) (π : R) (hπ : Prime π)
    (ρ : R →+* k) (hρ : ρ π = 0) (hj : ρ (v j - u j) = 0)
    (hu : eval u P = 0) (hv : eval v P = 0)
    (hd : ρ (eval u (pderiv j P)) ≠ 0)
    (hrest : ∀ i, i ≠ j → π ∣ v i - u i) :
    π ∣ v j - u j := by
  classical
  let _ := Fintype.ofFinite ι
  let w := Function.update u j (v j)
  let z := v j - u j
  have hw : π ∣ eval w P := by
    have hh : π ∣ eval v P - eval w P := by
      apply dvd_eval_sub_eval
      intro i
      by_cases hi : i = j
      · simp [w, hi]
      · simpa only [w, Function.update_of_ne hi] using hrest i hi
    simpa only [hv, zero_sub, dvd_neg] using hh
  have hz : ∀ i, z ∣ w i - u i := fun i ↦ by
    by_cases hi : i = j <;> simp [w, hi, z]
  have hs : ∑ i, eval u (pderiv i P) * (w i - u i) = eval u (pderiv j P) * z := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [w, hi]) (by simp)]
    simp [w, z]
  obtain ⟨q, hq⟩ := mul_dvd_eval_sub_eval_sub_sum_pderiv P (t := u) (x := u)
    (x' := w) (fun _ => by simp) (dvd_refl z) hz
  rw [hu, sub_zero, hs] at hq
  have he : eval w P = z * (eval u (pderiv j P) + z * q) := by
    rw [sub_eq_iff_eq_add.mp hq]
    ring
  rw [he] at hw
  refine (hπ.dvd_or_dvd hw).resolve_right fun h => hd ?_
  have hzero := map_dvd ρ h
  rwa [hρ, zero_dvd_iff, map_add, map_mul, show ρ z = 0 from hj, zero_mul, add_zero] at hzero

private theorem exists_prime_through_point (g : MvPolynomial σ k)
    (hg : g ≠ 0) (y : σ → k) (hy : eval y g = 0) :
    ∃ π, Prime π ∧ π ∣ g ∧ eval y π = 0 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hg rfl).elim
  | unit g hu => exact ((hu.map (eval y)).ne_zero hy).elim
  | mul g p hg0 hp ih =>
    rw [map_mul, mul_eq_zero] at hy
    rcases hy with hy | hy
    · exact ⟨p, hp.prime, dvd_mul_right _ _, hy⟩
    · obtain ⟨π, hπ, hd, he⟩ := ih hg0 hy
      exact ⟨π, hπ, hd.trans (dvd_mul_left _ _), he⟩

variable [Infinite k]

/-- Every partial derivative of a homogeneous relation is a relation.
Choose a point where the proposed nonzero derivative survives, then a
prime through it in a pencil of the other two sections. -/
theorem derivative_relation_of_squarefree_sections (f : Fin 3 → MvPolynomial σ k)
    (hind : LinearIndependent k f)
    (hsq : ∀ g ∈ Submodule.span k (Set.range f), g ≠ 0 → Squarefree g)
    (P : MvPolynomial (Fin 3) k) {D : ℕ} (hP : P.IsHomogeneous (D + 1))
    (hf : aeval f P = 0) (j : Fin 3) :
    aeval f (pderiv j P) = 0 := by
  by_contra hn
  obtain ⟨i, l, hil, hall⟩ :
      ∃ i l : Fin 3, i ≠ l ∧ ∀ r, r ≠ j → r = i ∨ r = l := by
    fin_cases j <;> decide
  obtain ⟨y, hy⟩ : ∃ y, eval y (f i * aeval f (pderiv j P)) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (hind.ne_zero i) hn (MvPolynomial.funext fun y => by rw [map_zero, h])
  rw [map_mul, mul_ne_zero_iff] at hy
  let a := fun r => eval y (f r)
  have he (q : MvPolynomial (Fin 3) k) : eval y (aeval f q) = eval a q := by
    rw [aeval_eq_bind₁]
    exact aeval_bind₁ y f q
  have ha : eval a P = 0 := by rw [← he, hf, map_zero]
  have hgrad : eval a (pderiv j P) ≠ 0 := by rw [← he]; exact hy.2
  let t := C (a i)⁻¹ * f i
  have ht : eval y t = 1 := by
    rw [show t = C (a i)⁻¹ * f i from rfl, map_mul, eval_C]
    exact inv_mul_cancel₀ hy.1
  have hi : f i = t * C (a i) := by
    dsimp only [t]
    rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ (show a i ≠ 0 from hy.1), map_one, one_mul]
  have hl : f l - t * C (a l) ≠ 0 := by
    intro hz
    have hli := (linearIndepOn_pair_iff f hil (hind.ne_zero i)).mp (hind.linearIndepOn _)
    apply hli ((a i)⁻¹ * a l)
    rw [smul_eq_C_mul, map_mul, sub_eq_zero.mp hz]
    dsimp only [t]
    ring
  have hzero (r) : eval y (f r - t * C (a r)) = 0 := by
    rw [map_sub, map_mul, ht, one_mul, eval_C, sub_self]
  obtain ⟨π, hπ, hdiv, hπy⟩ := exists_prime_through_point _ hl y (hzero l)
  have hπt : ¬π ∣ t := by
    intro h
    have hh := map_dvd (eval y) h
    rw [hπy, ht, zero_dvd_iff] at hh
    exact one_ne_zero hh
  refine no_smooth_prime_fiber_of_squarefree_sections f hind hsq P hP a t π hπ hπt hf ha
    ?_ ⟨j, hgrad⟩
  let u := t • (fun r => (C (a r) : MvPolynomial σ k))
  have heval (q : MvPolynomial (Fin 3) k) :
      eval (fun r => (C (a r) : MvPolynomial σ k)) (map C q) = C (eval a q) := by
    rw [eval_map, eval₂_comp]
    rfl
  have hrest : ∀ r, r ≠ j → π ∣ f r - u r := by
    intro r hr
    rcases hall r hr with rfl | rfl
    · exact (sub_eq_zero.mpr hi).symm ▸ dvd_zero π
    · exact hdiv
  intro r
  by_cases hr : r = j
  · subst r
    refine prime_dvd_sub_of_simple_coordinate (map C P) u f j π hπ (eval y) hπy (hzero j)
      ?_ ?_ ?_ hrest
    · dsimp only [u]
      rw [(hP.map C).eval_smul, heval, ha, map_zero, mul_zero]
    · simpa only [eval_map, aeval_def, algebraMap_eq] using hf
    · dsimp only [u]
      rw [(hP.map C).pderiv.eval_smul, pderiv_map, heval, map_mul, map_pow, ht,
        one_pow, one_mul, eval_C]
      exact hgrad
  · exact hrest r hr

/-- An independent triple all of whose nonzero linear combinations are
squarefree admits no nonzero homogeneous relation. -/
theorem eq_zero_of_homogeneous_relation_of_squarefree_sections [CharZero k]
    (f : Fin 3 → MvPolynomial σ k) (hind : LinearIndependent k f)
    (hsq : ∀ g ∈ Submodule.span k (Set.range f), g ≠ 0 → Squarefree g)
    (P : MvPolynomial (Fin 3) k) {D : ℕ} (hP : P.IsHomogeneous D)
    (hf : aeval f P = 0) : P = 0 := by
  induction D generalizing P with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, aeval_C, algebraMap_eq, map_eq_zero_iff _ (C_injective _ _)] at hf
    rw [hP, hf, map_zero]
  | succ D ih =>
    have hd (j : Fin 3) : pderiv j P = 0 :=
      ih _ hP.pderiv (derivative_relation_of_squarefree_sections f hind hsq P hP hf j)
    have he := hP.sum_X_mul_pderiv
    simp only [hd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero D)

/-- If the image is closed under nonzero scaling, independence in each
homogeneous degree implies independence of the three polynomials. -/
theorem algebraicIndependent_of_squarefree_sections [CharZero k]
    (f : Fin 3 → MvPolynomial σ k) (hind : LinearIndependent k f)
    (hsq : ∀ g ∈ Submodule.span k (Set.range f), g ≠ 0 → Squarefree g)
    (hscale : ∀ (y : σ → k) (t : k), t ≠ 0 →
      ∃ z : σ → k, ∀ i, eval z (f i) = t * eval y (f i)) :
    AlgebraicIndependent k f := by
  refine algebraicIndependent_iff.mpr fun P hP => ?_
  let S := Finset.range (P.totalDegree + 1)
  have he (y : σ → k) : eval (fun i => eval y (f i)) P = 0 := by
    have hh := congrArg (eval y) hP
    rw [aeval_eq_bind₁, map_zero] at hh
    exact (aeval_bind₁ y f P).symm.trans hh
  have hc (d : ℕ) (hd : d ∈ S) : homogeneousComponent d P = 0 := by
    apply eq_zero_of_homogeneous_relation_of_squarefree_sections f hind hsq _
      (homogeneousComponent_isHomogeneous _ _)
    refine MvPolynomial.funext fun y ↦ ?_
    let a := fun i => eval y (f i)
    let q : Polynomial k := ∑ m ∈ S,
      Polynomial.C (eval a (homogeneousComponent m P)) * Polynomial.X ^ m
    have hq : q = 0 := by
      refine Polynomial.eq_of_infinite_eval_eq _ _
        ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono fun t ht ↦ ?_)
      obtain ⟨z, hz⟩ := hscale y t (by simpa using ht)
      have ha : (fun i => eval z (f i)) = t • a := _root_.funext hz
      have hh := he z
      rw [ha, ← sum_homogeneousComponent P, map_sum] at hh
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) hh
      rw [(homogeneousComponent_isHomogeneous m P).eval_smul, mul_comm]
    have hh := congrArg (fun p : Polynomial k => p.coeff d) hq
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Finset.sum_ite_eq, ite_eq_left hd, Polynomial.coeff_zero] at hh
    rw [map_zero, aeval_eq_bind₁]
    exact (aeval_bind₁ y f _).trans hh
  exact (sum_homogeneousComponent P).symm.trans (Finset.sum_eq_zero hc)

end MvPolynomial
