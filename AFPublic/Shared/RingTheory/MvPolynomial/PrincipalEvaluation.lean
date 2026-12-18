/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A principal evaluation kernel

When all but one coordinate of an evaluation point are algebraically independent,
an irreducible relation generates the evaluation kernel.
-/

public section

namespace MvPolynomial

private theorem polynomial_dvd_of_eval₂_eq_zero
    {R L : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field L]
    (f : R →+* L) (hf : Function.Injective f) (y : L)
    {p q : Polynomial R} (hp : Irreducible p)
    (hz : p.eval₂ f y = 0) (hq : q.eval₂ f y = 0) : p ∣ q := by
  have hprim : p.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    rintro a ⟨r, hr⟩
    rcases hp.isUnit_or_isUnit hr with hu | hu
    · exact Polynomial.isUnit_C.mp hu
    · have hne : r.eval₂ f y ≠ 0 := (hu.map (Polynomial.eval₂RingHom f y)).ne_zero
      have hzero : f a * r.eval₂ f y = 0 := by
        simpa only [hr, Polynomial.eval₂_mul, Polynomial.eval₂_C] using hz
      have ha : a = 0 := hf (((mul_eq_zero.mp hzero).resolve_right hne).trans (map_zero f).symm)
      exact (hp.ne_zero (by simp [hr, ha])).elim
  let K := FractionRing R
  let g : K →+* L := IsFractionRing.lift hf
  let : Algebra K L := g.toAlgebra
  have hg : (algebraMap K L).comp (algebraMap R K) = f :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap hf a
  have he (r : Polynomial R) :
      Polynomial.aeval y (r.map (algebraMap R K)) = r.eval₂ f y := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hg]
  have hirr : Irreducible (p.map (algebraMap R K)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hp
  exact hprim.dvd_of_fraction_map_dvd_fraction_map
    ((hirr.dvd_iff_aeval_eq_zero ((he p).trans hz)).mp ((he q).trans hq))

/-- Every relation is divisible by an irreducible relation when the other coordinates
are algebraically independent. -/
theorem dvd_of_aeval_eq_zero_of_independent_complement
    {σ k L : Type} [Field k] [Field L] [Algebra k L] (x : σ → L) (i : σ)
    (hi : AlgebraicIndependent k (fun j : {j : σ // j ≠ i} => x j))
    {p q : MvPolynomial σ k} (hp : Irreducible p) (hz : aeval x p = 0)
    (hq : aeval x q = 0) : p ∣ q := by
  classical
  let τ := {j : σ // j ≠ i}
  let f : MvPolynomial τ k →ₐ[k] L := aeval fun j : τ => x j
  let e : MvPolynomial σ k ≃ₐ[k] Polynomial (MvPolynomial τ k) :=
    (renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k τ)
  have he : (Polynomial.eval₂RingHom f.toRingHom (x i)).comp e.toRingEquiv.toRingHom =
      (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, f, optionEquivLeft_C]
    · intro j
      by_cases hj : j = i
      · subst j
        simp [e, f, optionEquivLeft_X_none]
      · simp [e, f, Equiv.optionSubtypeNe_symm_of_ne hj, optionEquivLeft_X_some]
  have heval (r : MvPolynomial σ k) : (e r).eval₂ f.toRingHom (x i) = aeval x r :=
    DFunLike.congr_fun he r
  obtain ⟨r, hr⟩ := polynomial_dvd_of_eval₂_eq_zero f.toRingHom
    (algebraicIndependent_iff_injective_aeval.mp hi) (x i) (hp.map e)
    ((heval p).trans hz) ((heval q).trans hq)
  refine ⟨e.symm r, e.injective ?_⟩
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using hr

end MvPolynomial
