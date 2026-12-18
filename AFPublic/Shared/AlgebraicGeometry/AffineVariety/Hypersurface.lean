/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative
import AFPublic.Shared.RingTheory.MvPolynomial.SimpleFactorDerivative
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# General points of irreducible affine hypersurfaces

## Main declarations

* `MvPolynomial.GenericallyOnZeros`: a property holds on a principal open of a hypersurface.
* `MvPolynomial.vanishingIdeal_zeroLocus_span_singleton`: the ideal of an irreducible hypersurface.
* `MvPolynomial.isIrreducible_zeros`: irreducibility in the affine Zariski topology.
* `MvPolynomial.ringKrullDim_quotient_span_singleton_add_one`: hypersurfaces have codimension one.
* `MvPolynomial.eq_or_eq_univ_of_isIrreducible_of_zeros_subset`: maximality of hypersurfaces.
* `MvPolynomial.irreducible_rename_inl`: adjoining affine coordinates preserves irreducibility.
* `MvPolynomial.generallyOnZeros_exists_pderiv_ne_zero`: generic smoothness in characteristic zero.
* `Matrix.generallyOnZeros_finrank_ker_eq_one`: generic nullity one for an irreducible determinant.

Sources: the LR finiteness companion, Section `sec:fixed`, `fixed-lemma-divisor` and
`fixed-persistence-and-equal-dimensional-multiplication`; the hypersurface argument used with
Schofield, *General representations of quivers* (1992), Section 5, and Derksen--Weyman,
arXiv:math/0608288v2, Section 2. The assertions here are elementary commutative algebra.
-/

@[expose] public section

namespace MvPolynomial

open AlgebraicGeometry

variable {K σ τ : Type*} [Field K] {f g : MvPolynomial σ K}
  {P Q : (σ → K) → Prop}

/-- `P` holds at a general point of the hypersurface `f = 0`. -/
def GenericallyOnZeros (f : MvPolynomial σ K) (P : (σ → K) → Prop) : Prop :=
  ∃ g : MvPolynomial σ K, ¬ f ∣ g ∧ ∀ x, eval x f = 0 → eval x g ≠ 0 → P x

/-- A property holding at general zeros implies every weaker property there. -/
theorem GenericallyOnZeros.mono (h : GenericallyOnZeros f P) (hPQ : ∀ x, P x → Q x) :
    GenericallyOnZeros f Q := by
  obtain ⟨g, hg, hP⟩ := h
  exact ⟨g, hg, fun x hfx hgx ↦ hPQ x (hP x hfx hgx)⟩

/-- Two general properties hold simultaneously on an irreducible hypersurface. -/
theorem GenericallyOnZeros.and (hf : Prime f) (hP : GenericallyOnZeros f P)
    (hQ : GenericallyOnZeros f Q) : GenericallyOnZeros f fun x ↦ P x ∧ Q x := by
  obtain ⟨g, hg, hP⟩ := hP
  obtain ⟨h, hh, hQ⟩ := hQ
  refine ⟨g * h, fun hdiv ↦ (hf.dvd_or_dvd hdiv).elim hg hh, fun x hfx hghx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hghx
  exact ⟨hP x hfx hghx.1, hQ x hfx hghx.2⟩

/-- A polynomial vanishing at every zero of an irreducible polynomial is divisible by it.
Only the finite sets of variables occurring in the two polynomials enter Nullstellensatz. -/
theorem dvd_of_forall_eval_eq_zero [IsAlgClosed K] (hf : Irreducible f)
    (h : ∀ x, eval x f = 0 → eval x g = 0) : f ∣ g := by
  classical
  obtain ⟨s, f', g', rfl, rfl⟩ := exists_finset_rename₂ f g
  have hf' : Prime f' := (prime_rename_iff (s : Set σ)).1 hf.prime
  let I : Ideal (MvPolynomial s K) := Ideal.span {f'}
  have : I.IsPrime := (Ideal.span_singleton_prime hf'.ne_zero).2 hf'
  have hg' : g' ∈ vanishingIdeal K (zeroLocus K I) := by
    intro x hx
    let y : σ → K := fun i ↦ if hi : i ∈ s then x ⟨i, hi⟩ else 0
    have hy : y ∘ ((↑) : s → σ) = x := by
      funext i
      simp [y]
    have hfx : eval x f' = 0 := hx f' (Ideal.mem_span_singleton_self f')
    have hgy := h y (by simpa only [eval_rename, hy] using hfx)
    simpa only [eval_rename, hy, aeval_eq_eval] using hgy
  rw [IsPrime.vanishingIdeal_zeroLocus I, Ideal.mem_span_singleton] at hg'
  exact map_dvd (rename ((↑) : s → σ)) hg'

/-- The vanishing ideal of an irreducible hypersurface is its principal ideal. -/
theorem vanishingIdeal_zeroLocus_span_singleton [IsAlgClosed K] (hf : Irreducible f) :
    vanishingIdeal K {x | eval x f = 0} = Ideal.span {f} := by
  ext g
  refine ⟨?_, fun hg x hx ↦ ?_⟩
  · exact fun hg ↦ Ideal.mem_span_singleton.2 (dvd_of_forall_eval_eq_zero hf hg)
  · obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.1 hg
    change eval x (f * h) = 0
    rw [map_mul, hx, zero_mul]

/-- An irreducible polynomial defines an irreducible closed hypersurface. -/
theorem isIrreducible_zeros [IsAlgClosed K] (hf : Irreducible f) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ) {x | eval x f = 0} := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal,
    vanishingIdeal_zeroLocus_span_singleton hf]
  exact (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime

/-- An irreducible hypersurface is nonempty over an algebraically closed field. -/
theorem exists_eval_eq_zero [IsAlgClosed K] (hf : Irreducible f) :
    ∃ x : σ → K, eval x f = 0 := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact (isIrreducible_zeros hf).nonempty

/-- General properties of an irreducible hypersurface are attained. -/
theorem GenericallyOnZeros.exists [IsAlgClosed K] (hf : Irreducible f)
    (h : GenericallyOnZeros f P) : ∃ x, eval x f = 0 ∧ P x := by
  obtain ⟨g, hg, hP⟩ := h
  obtain ⟨x, hfx, hgx⟩ : ∃ x, eval x f = 0 ∧ eval x g ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hg (dvd_of_forall_eval_eq_zero hf hn)
  exact ⟨x, hfx, hP x hfx hgx⟩

/-- Every hypersurface of a nonzero nonunit in finite-dimensional affine space has
codimension one, without requiring the polynomial to be irreducible. -/
theorem ringKrullDim_quotient_span_singleton_add_one [Finite σ] (hf : f ≠ 0)
    (hu : ¬ IsUnit f) :
    ringKrullDim (MvPolynomial σ K ⧸ Ideal.span {f}) + 1 = Nat.card σ := by
  obtain ⟨M, hM, hle⟩ := (Ideal.span {f}).exists_le_maximal
    (mt Ideal.span_singleton_eq_top.1 hu)
  have : M.IsMaximal := hM
  have hheight : M.height = ringKrullDim (MvPolynomial σ K) := by
    rw [height_eq_natCard_of_isMaximal,
      ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add]
    norm_cast
  have hdim := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf) hheight (hle (Ideal.mem_span_singleton_self f))
  simpa only [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] using hdim

/-- An irreducible closed set containing an irreducible hypersurface is that hypersurface
or the entire affine space. -/
theorem eq_or_eq_univ_of_isIrreducible_of_zeros_subset [IsAlgClosed K]
    (hf : Irreducible f) {Z : Set (σ → K)}
    (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z)
    (hZi : @IsIrreducible (σ → K) (affineZariskiTopology K σ) Z)
    (h : {x | eval x f = 0} ⊆ Z) : Z = {x | eval x f = 0} ∨ Z = Set.univ := by
  let I := vanishingIdeal K Z
  have hI : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hZi
  have hle : I ≤ Ideal.span {f} := by
    rw [← vanishingIdeal_zeroLocus_span_singleton hf]
    exact vanishingIdeal_anti_mono h
  have hclosed : zeroLocus K I = Z := by
    have hc := isClosed_affineZariski_iff_zariskiClosure.1 hZ
    simpa only [zariskiClosure_apply] using hc
  by_cases hbot : I = ⊥
  · right
    rw [← hclosed, hbot]
    exact zeroLocus_bot
  · left
    obtain ⟨q, hqI, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hI hbot
    have hdiv : f ∣ q := Ideal.mem_span_singleton.1 (hle hqI)
    have hqf : q ∣ f := (hf.associated_of_dvd hq.irreducible hdiv).symm.dvd
    have hfI : f ∈ I := Ideal.mem_of_dvd I hqf hqI
    have hEq : I = Ideal.span {f} := hle.antisymm ((Ideal.span_singleton_le_iff_mem I).2 hfI)
    rw [← hclosed, hEq]
    ext x
    simp [zeroLocus_span, aeval_def]

/-- Adjoining any set of new affine coordinates preserves an irreducible polynomial. -/
theorem irreducible_rename_inl (hf : Irreducible f) :
    Irreducible (rename (Sum.inl : σ → σ ⊕ τ) f) := by
  let e := (renameEquiv K (Equiv.sumComm σ τ)).trans (sumAlgEquiv K τ σ)
  have he : e (rename Sum.inl f) = C f := by
    change sumAlgEquiv K τ σ (rename (Equiv.sumComm σ τ) (rename Sum.inl f)) = C f
    rw [rename_rename]
    change sumAlgEquiv K τ σ (rename Sum.inr f) = C f
    exact congrArg (fun h : MvPolynomial σ K →ₐ[K] MvPolynomial τ (MvPolynomial σ K) ↦ h f)
      (sumAlgEquiv_comp_rename_inr K τ σ)
  have hprime : Prime (C f : MvPolynomial τ (MvPolynomial σ K)) :=
    (prime_C_iff τ).2 hf.prime
  exact ((MulEquiv.prime_iff e).1 (he.symm ▸ hprime)).irreducible

/-- In characteristic zero, an irreducible polynomial has a derivative not divisible by it. -/
theorem exists_not_dvd_pderiv [CharZero K] (hf : Irreducible f) :
    ∃ s, ¬ f ∣ pderiv s f := by
  have hdeg : f.totalDegree ≠ 0 := by
    intro hz
    have hc := totalDegree_eq_zero_iff_eq_C.1 hz
    exact hf.not_isUnit (hc ▸ (isUnit_iff_ne_zero.2
      fun h0 ↦ hf.ne_zero (by rw [hc, h0, map_zero])).map C)
  obtain ⟨s, hs⟩ : ∃ s, pderiv s f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hdeg (totalDegree_eq_zero_iff_eq_C.2 (eq_C_of_forall_pderiv_eq_zero _ hall))
  refine ⟨s, fun hdiv ↦ ?_⟩
  have hle := totalDegree_le_of_dvd_of_isDomain hdiv hs
  have hlt := totalDegree_pderiv_le s f
  lia

/-- A general zero of an irreducible polynomial in characteristic zero has nonzero gradient.
Algebraic closure is needed only to deduce an actual point from this generic property. -/
theorem generallyOnZeros_exists_pderiv_ne_zero [CharZero K] (hf : Irreducible f) :
    GenericallyOnZeros f fun x ↦ ∃ s, eval x (pderiv s f) ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_not_dvd_pderiv hf
  exact ⟨pderiv s f, hs, fun _ _ h ↦ ⟨s, h⟩⟩

end MvPolynomial

namespace Matrix

variable {K σ n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n]

/-- A polynomial matrix with irreducible determinant has corank one at a general zero of
its determinant. This is the matrix form of companion fixed persistence. -/
theorem generallyOnZeros_rank_add_one_eq_card (A : Matrix n n (MvPolynomial σ K))
    (hA : Irreducible A.det) :
    MvPolynomial.GenericallyOnZeros A.det fun x ↦
      (A.map (MvPolynomial.eval x)).rank + 1 = Fintype.card n := by
  obtain ⟨g, hg, h⟩ := MvPolynomial.generallyOnZeros_exists_pderiv_ne_zero hA
  refine ⟨g, hg, fun x hfx hgx ↦ ?_⟩
  obtain ⟨s, hs⟩ := h x hfx hgx
  exact rank_add_one_eq_card_of_eval_pderiv_det_ne_zero A x hfx hs

/-- The kernel of a polynomial square matrix with irreducible determinant has dimension one
at a general zero. Hom spaces represented by such kernels inherit the same conclusion. -/
theorem generallyOnZeros_finrank_ker_eq_one (A : Matrix n n (MvPolynomial σ K))
    (hA : Irreducible A.det) :
    MvPolynomial.GenericallyOnZeros A.det fun x ↦
      Module.finrank K (LinearMap.ker (A.map (MvPolynomial.eval x)).mulVecLin) = 1 := by
  refine (generallyOnZeros_rank_add_one_eq_card A hA).mono fun x hx ↦ ?_
  have hdim := (A.map (MvPolynomial.eval x)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change Module.finrank K (LinearMap.range (A.map (MvPolynomial.eval x)).mulVecLin) + 1 =
    Fintype.card n at hx
  lia

end Matrix
