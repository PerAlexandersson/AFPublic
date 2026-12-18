/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Continuity and irreducibility of affine polynomial and rational images

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/BorelOrbit.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
curve limits, projective elimination, Borel groups, orbit rigidity and witnesses removed.
We retain the denominator-clearing helpers required by rational-image irreducibility.
This affine-space foundation supports companion §prelim and DW Theorem 2.7.

## Main declarations

* `AlgebraicGeometry.continuous_affineZariski_poly`: polynomial maps are Zariski continuous.
* `AlgebraicGeometry.isIrreducible_affineZariski_univ`: affine space over an infinite field.
* `AlgebraicGeometry.isIrreducible_affineZariski_inter_open` and
  `AlgebraicGeometry.isIrreducible_affineZariski_open_nonempty`: open subsets.
* `AlgebraicGeometry.isIrreducible_affineZariski_closure`: irreducibility of closures.
* `AlgebraicGeometry.isIrreducible_affineZariski_image_poly` and
  `AlgebraicGeometry.isIrreducible_affineZariski_image_rat`: irreducibility of images.
-/

public section

open Set

namespace AlgebraicGeometry

open MvPolynomial

private noncomputable def clearDenom {k R σ : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (P Q : σ → R) (p : MvPolynomial σ k) : R :=
  ∑ d ∈ p.support,
    algebraMap k R (p.coeff d) * ∏ i ∈ p.vars, P i ^ d i * Q i ^ (p.totalDegree - d i)

private lemma map_clearDenom {k R K σ : Type*} [Field k] [CommRing R] [Field K]
    [Algebra k R] [Algebra k K] (f : R →+* K)
    (hf : f.comp (algebraMap k R) = algebraMap k K)
    (P Q : σ → R) (p : MvPolynomial σ k) (hQ : ∀ i ∈ p.vars, f (Q i) ≠ 0) :
    f (clearDenom P Q p) =
      (∏ i ∈ p.vars, f (Q i) ^ p.totalDegree) *
        MvPolynomial.aeval (fun i ↦ f (P i) / f (Q i)) p := by
  classical
  have hle (d : σ →₀ ℕ) (hd : d ∈ p.support) (i : σ) : d i ≤ p.totalDegree := by
    have hdeg : d.sum (fun _ e ↦ e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m ↦ m.sum fun _ e ↦ e) hd
    by_cases hi : i ∈ d.support
    · exact (Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi).trans hdeg
    · simp [show d i = 0 by simpa [Finsupp.mem_support_iff] using hi]
  rw [clearDenom, map_sum]
  have hterm (d : σ →₀ ℕ) (hd : d ∈ p.support) :
      f (algebraMap k R (p.coeff d) * ∏ i ∈ p.vars, P i ^ d i * Q i ^ (p.totalDegree - d i)) =
        (∏ i ∈ p.vars, f (Q i) ^ p.totalDegree) *
          (algebraMap k K (p.coeff d) * ∏ i ∈ p.vars, (f (P i) / f (Q i)) ^ d i) := by
    rw [map_mul, ← RingHom.comp_apply, hf, map_prod]
    have hprod : ∏ i ∈ p.vars, f (P i ^ d i * Q i ^ (p.totalDegree - d i)) =
        (∏ i ∈ p.vars, f (Q i) ^ p.totalDegree) * ∏ i ∈ p.vars, (f (P i) / f (Q i)) ^ d i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hQi : f (Q i) ≠ 0 := hQ i hi
      have hdi : d i ≤ p.totalDegree := hle d hd i
      rw [map_mul, map_pow, map_pow, div_pow, mul_comm (f (Q i) ^ p.totalDegree)]
      have hpow : f (Q i) ^ p.totalDegree = f (Q i) ^ d i * f (Q i) ^ (p.totalDegree - d i) := by
        rw [← pow_add, Nat.add_sub_of_le hdi]
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hQi)]
    rw [hprod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hp_eq : p = ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * ∏ i ∈ p.vars, X i ^ d i := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
    refine Finset.prod_subset
      (fun i hi ↦ by simp only [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hi⟩)
      (fun i _ hi ↦ by simp [show d i = 0 by simpa [Finsupp.mem_support_iff] using hi])
  conv_rhs => rw [hp_eq]; rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [map_mul, map_prod, map_pow]

section IrreducibleImages

variable {K σ τ : Type*} [Field K]

/-- Every polynomial map `u ↦ (fun i ↦ MvPolynomial.aeval u (P i))` is continuous with respect to
the classical affine Zariski topologies on `τ → K` and `σ → K`. -/
theorem continuous_affineZariski_poly (P : σ → MvPolynomial τ K) :
    @Continuous (τ → K) (σ → K) (affineZariskiTopology K τ) (affineZariskiTopology K σ)
      (fun u i ↦ MvPolynomial.aeval u (P i)) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [continuous_iff_isClosed]; intro S hS
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hS
  refine isClosed_affineZariski_iff.2
    ⟨Ideal.span (MvPolynomial.bind₁ P '' (I : Set (MvPolynomial σ K))), ?_⟩
  ext u
  rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_preimage,
    MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hu p hp ↦ ?_, fun hu q ⟨p, hp, hpq⟩ ↦ ?_⟩
  · simpa [MvPolynomial.aeval_bind₁] using hu (MvPolynomial.bind₁ P p) ⟨p, hp, rfl⟩
  · simpa [← hpq, MvPolynomial.aeval_bind₁] using hu p hp

/-- Over an infinite field `K`, the whole affine space `Set.univ : Set (τ → K)` is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_univ [Infinite K] :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) Set.univ := by
  simpa using isIrreducible_affineZariski_submodule (⊤ : Submodule K (τ → K))

/-- Any nonempty Zariski-open intersection `S ∩ U` with a Zariski-irreducible set `S` is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_inter_open {S U : Set (τ → K)}
    (hS : @IsIrreducible (τ → K) (affineZariskiTopology K τ) S)
    (hU : @IsOpen (τ → K) (affineZariskiTopology K τ) U) (hne : (S ∩ U).Nonempty) :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) (S ∩ U) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  refine ⟨hne, fun u v hu hv hsu hsv ↦ ?_⟩
  obtain ⟨x, ⟨hxS, hxU⟩, hxu⟩ := hsu; obtain ⟨y, ⟨hyS, hyV⟩, hyv⟩ := hsv
  obtain ⟨z, hzS, ⟨hzu, hzU⟩, hzv, _⟩ := hS.isPreirreducible (u ∩ U) (v ∩ U)
    (hu.inter hU) (hv.inter hU) ⟨x, hxS, hxu, hxU⟩ ⟨y, hyS, hyv, hyV⟩
  exact ⟨z, ⟨hzS, hzU⟩, hzu, hzv⟩

/-- Over an infinite field `K`, every nonempty Zariski-open subset `U ⊆ τ → K` is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_open_nonempty [Infinite K] {U : Set (τ → K)}
    (hU : @IsOpen (τ → K) (affineZariskiTopology K τ) U) (hne : U.Nonempty) :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) U := by
  simpa using isIrreducible_affineZariski_inter_open isIrreducible_affineZariski_univ hU
    (by simpa using hne)

/-- The Zariski closure of any Zariski-irreducible set is Zariski irreducible (and Zariski
closed). -/
theorem isIrreducible_affineZariski_closure {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ) (MvPolynomial.zariskiClosure K S) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [← closure_affineZariski_eq_zariskiClosure]; exact hS.closure

/-- The image of a Zariski-irreducible subset `U ⊆ τ → K` under a polynomial map
`u ↦ (fun i ↦ MvPolynomial.aeval u (P i))` is Zariski irreducible. -/
theorem isIrreducible_affineZariski_image_poly (P : σ → MvPolynomial τ K) {U : Set (τ → K)}
    (hU : @IsIrreducible (τ → K) (affineZariskiTopology K τ) U) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ)
      ((fun u i ↦ MvPolynomial.aeval u (P i)) '' U) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact hU.image _ (continuous_affineZariski_poly P).continuousOn

/-- The image of a Zariski-irreducible subset `U ⊆ τ → K` under a regular rational map
`u ↦ (fun i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i))` (with all denominators
nonvanishing on `U`) is Zariski irreducible. -/
theorem isIrreducible_affineZariski_image_rat (P Q : σ → MvPolynomial τ K) {U : Set (τ → K)}
    (hU : @IsIrreducible (τ → K) (affineZariskiTopology K τ) U)
    (hQ : ∀ u ∈ U, ∀ i, MvPolynomial.aeval u (Q i) ≠ 0) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ)
      ((fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)) '' U) := by
  classical
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let Φ : (τ → K) → (σ → K) := fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, Ideal.isPrime_iff]
  have hU_prime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hU
  refine ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hU.nonempty
    have h1 : (1 : MvPolynomial σ K) ∈ MvPolynomial.vanishingIdeal K (Φ '' U) :=
      htop ▸ Submodule.mem_top
    simpa using h1 (Φ u) ⟨u, hu, rfl⟩
  · have heval_cd (u : τ → K) (hu : u ∈ U) (r : MvPolynomial σ K) :
        MvPolynomial.aeval u (clearDenom P Q r) =
          (∏ i ∈ r.vars, MvPolynomial.aeval u (Q i) ^ r.totalDegree) *
            MvPolynomial.aeval (Φ u) r := by
      have hcomp :
          (MvPolynomial.aeval u (R := K)).toRingHom.comp (algebraMap K (MvPolynomial τ K)) =
            algebraMap K K := by ext c; simp
      exact map_clearDenom (MvPolynomial.aeval u).toRingHom hcomp P Q r (fun i _ ↦ hQ u hu i)
    have hpt : clearDenom P Q p * clearDenom P Q q ∈ MvPolynomial.vanishingIdeal K U := by
      intro u hu; rw [map_mul, heval_cd u hu p, heval_cd u hu q]
      have h0 : MvPolynomial.aeval (Φ u) (p * q) = 0 := hpq (Φ u) ⟨u, hu, rfl⟩
      rw [map_mul] at h0
      linear_combination (∏ i ∈ p.vars, MvPolynomial.aeval u (Q i) ^ p.totalDegree) *
        (∏ i ∈ q.vars, MvPolynomial.aeval u (Q i) ^ q.totalDegree) * h0
    have hzero (u : τ → K) (hu : u ∈ U) (r : MvPolynomial σ K)
        (h : MvPolynomial.aeval u (clearDenom P Q r) = 0) : MvPolynomial.aeval (Φ u) r = 0 := by
      rw [heval_cd u hu r, mul_eq_zero] at h
      exact h.resolve_left (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hQ u hu i))
    rcases hU_prime.mem_or_mem hpt with hpU | hqU
    · exact .inl fun _ ⟨u, hu, h⟩ ↦ h ▸ hzero u hu p (hpU u hu)
    · exact .inr fun _ ⟨u, hu, h⟩ ↦ h ▸ hzero u hu q (hqU u hu)

end IrreducibleImages

end AlgebraicGeometry
