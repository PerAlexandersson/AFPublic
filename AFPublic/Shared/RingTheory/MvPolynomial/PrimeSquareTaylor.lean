/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import TauCeti.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-! # The prime-square contradiction for a homogeneous section relation -/

public section

namespace MvPolynomial

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]

/-- A homogeneous relation and a prime along a scalar fiber force a double prime
in the gradient section. The exponent is two after cancellation as well. -/
theorem prime_square_dvd_gradient_section (P : MvPolynomial ι R) {D : ℕ}
    (hP : P.IsHomogeneous (D + 1)) (f a : ι → R) (t π : R) (hπ : Prime π)
    (hπt : ¬π ∣ t) (hf : eval f P = 0) (ha : eval a P = 0)
    (hdiv : ∀ i, π ∣ f i - t * a i) :
    π ^ 2 ∣ ∑ i, eval a (pderiv i P) * f i := by
  have ht : eval (t • a) P = 0 := by rw [hP.eval_smul, ha, mul_zero]
  have heuler : ∑ i, eval a (pderiv i P) * a i = 0 := by
    have he := congrArg (eval a) hP.sum_X_mul_pderiv
    simpa only [map_sum, map_mul, eval_X, map_nsmul, ha, nsmul_zero, mul_comm] using he
  have hd (i : ι) : eval (t • a) (pderiv i P) =
      t ^ D * eval a (pderiv i P) := by
    simpa only [Nat.add_sub_cancel] using hP.pderiv.eval_smul t a
  have hh := mul_dvd_eval_sub_eval_sub_sum_pderiv P
    (d := π) (e := π) (t := t • a) (x := t • a) (x' := f)
    (fun _ => by simp) (dvd_refl π) hdiv
  have hs : ∑ i, eval (t • a) (pderiv i P) * (f i - (t • a) i) =
      t ^ D * ∑ i, eval a (pderiv i P) * f i := by
    simp only [hd, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hfirst : ∑ i, t ^ D * eval a (pderiv i P) * f i =
        t ^ D * ∑ i, eval a (pderiv i P) * f i := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [hfirst]
    have he : ∑ i, t ^ D * eval a (pderiv i P) * (t * a i) =
        t ^ D * t * ∑ i, eval a (pderiv i P) * a i := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [he, heuler, mul_zero, sub_zero]
  rw [hf, ht, sub_self, zero_sub, hs, dvd_neg, ← pow_two] at hh
  exact hπ.pow_dvd_of_dvd_mul_left 2 (fun h => hπt (hπ.dvd_of_dvd_pow h)) hh

/-- Whenever the tangent section is nonzero and squarefree, no such good prime
fiber can exist. This is the last contradiction in the three-section argument. -/
theorem not_squarefree_gradient_section (P : MvPolynomial ι R) {D : ℕ}
    (hP : P.IsHomogeneous (D + 1)) (f a : ι → R) (t π : R) (hπ : Prime π)
    (hπt : ¬π ∣ t) (hf : eval f P = 0) (ha : eval a P = 0)
    (hdiv : ∀ i, π ∣ f i - t * a i) :
    ¬Squarefree (∑ i, eval a (pderiv i P) * f i) := by
  intro hsq
  exact hπ.not_isUnit (hsq π (by
    simpa only [← pow_two] using
      prime_square_dvd_gradient_section P hP f a t π hπ hπt hf ha hdiv))

omit [Fintype ι] in
/-- Apply the prime-square contradiction to an actual independent unit system.
Only the smooth prime fiber still needs to be constructed; scalar gradient
coefficients put its nonzero tangent section in the original complete space. -/
theorem no_smooth_prime_fiber_of_squarefree_sections
    {k τ : Type*} [Field k] [Finite ι] (f : ι → MvPolynomial τ k)
    (hind : LinearIndependent k f)
    (hsq : ∀ g ∈ Submodule.span k (Set.range f), g ≠ 0 → Squarefree g)
    (P : MvPolynomial ι k) {D : ℕ} (hP : P.IsHomogeneous (D + 1))
    (a : ι → k) (t π : MvPolynomial τ k) (hπ : Prime π) (hπt : ¬π ∣ t)
    (hf : aeval f P = 0) (ha : eval a P = 0)
    (hdiv : ∀ i, π ∣ f i - t * C (a i))
    (hgrad : ∃ j, eval a (pderiv j P) ≠ 0) : False := by
  let _ := Fintype.ofFinite ι
  let c : ι → k := fun i => eval a (pderiv i P)
  let v : MvPolynomial τ k := ∑ i, c i • f i
  have hv : v ≠ 0 := by
    intro hz
    obtain ⟨j, hj⟩ := hgrad
    exact hj (Fintype.linearIndependent_iff.mp hind c hz j)
  have hvS : v ∈ Submodule.span k (Set.range f) := by
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have heval (q : MvPolynomial ι k) :
      eval (fun i => (C (a i) : MvPolynomial τ k)) (map C q) = C (eval a q) := by
    rw [eval_map, eval₂_comp]
    rfl
  have hmap : eval f (map (C : k →+* MvPolynomial τ k) P) = 0 := by
    simpa only [eval_map, aeval_def, algebraMap_eq] using hf
  have hh := not_squarefree_gradient_section (map (C : k →+* MvPolynomial τ k) P)
    (hP.map C) f (fun i => C (a i)) t π hπ hπt hmap (by rw [heval, ha, map_zero]) hdiv
  have he : (∑ i, eval (fun i => (C (a i) : MvPolynomial τ k))
      (pderiv i (map C P)) * f i) = v := by
    simp only [pderiv_map, heval, v, c, Algebra.smul_def, algebraMap_eq]
  rw [he] at hh
  exact hh (hsq v hvS hv)

end MvPolynomial
