/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.NumericalThreeDerivativeSpan
import AFPublic.StretchedLRFiniteness.Skeleton.FactorGroupDecomposition
import AFPublic.StretchedLRFiniteness.Skeleton.GlobalSpanningAdapters
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.SincereSpanningProof
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.PrimeOrder
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SpanningComparison
import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import AFPublic.Shared.RingTheory.MvPolynomial.CoprimeSections
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Dominance excludes a factorization of the joint determinant -/

public section

namespace StretchedLRFiniteness.Skeleton

open MvPolynomial Quiver.RepSpace

section Products

variable {σ ι : Type} [Finite ι] {V M N : Submodule ℂ (MvPolynomial σ ℂ)}

private theorem sum_preserves_relation (B : Module.Basis ι ℂ V)
    (hB : AlgebraicIndependent ℂ (fun i => (B i).val)) (x y : σ → ℂ)
    {p q r s : MvPolynomial σ ℂ} (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hs : s ∈ V)
    (he : p * q = r * s) :
    (eval x p + eval y p) * (eval x q + eval y q) =
      (eval x r + eval y r) * (eval x s + eval y s) := by
  let _ := Fintype.ofFinite ι
  let L (f : V) : MvPolynomial ι ℂ := ∑ i, B.repr f i • X i
  have hl (f : V) : aeval (fun i => (B i).val) (L f) = f.val := by
    simpa only [L, map_sum, map_smul, aeval_X, Submodule.subtype_apply] using
      congrArg V.subtype (B.sum_repr f)
  let a := fun i => eval x (B i).val + eval y (B i).val
  have ha (f : V) : aeval a (L f) = eval x f.val + eval y f.val := by
    have hu (z : σ → ℂ) : aeval (fun i => eval z (B i).val) (L f) = eval z f.val := by
      have h := congrArg (aeval z) (hl f)
      rw [comp_aeval_apply] at h
      simpa only [aeval_eq_eval] using h
    rw [← hu, ← hu]
    simp only [L, map_sum, map_smul, aeval_X, a, smul_add, Finset.sum_add_distrib]
  have h : L ⟨p, hp⟩ * L ⟨q, hq⟩ = L ⟨r, hr⟩ * L ⟨s, hs⟩ := by
    apply algebraicIndependent_iff_injective_aeval.mp hB
    rw [map_mul, map_mul, hl, hl, hl, hl]
    exact he
  simpa only [map_mul, ha] using congrArg (aeval a) h

private theorem exists_point {p : MvPolynomial σ ℂ} (hp : p ≠ 0) : ∃ x, eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)

private theorem diff_ne_zero {f g : MvPolynomial σ ℂ} (hi : LinearIndependent ℂ ![f, g])
    (x : σ → ℂ) (hx : eval x f ≠ 0) : C (eval x f) * g - C (eval x g) * f ≠ 0 := by
  intro he
  have h : (-eval x g) • f + eval x f • g = 0 := by
    rw [smul_eq_C_mul, smul_eq_C_mul, map_neg, neg_mul, add_comm, ← sub_eq_add_neg]
    exact he
  exact hx (LinearIndependent.pair_iff.mp hi _ _ h).2

private theorem no_rectangle (B : Module.Basis ι ℂ V)
    (hB : AlgebraicIndependent ℂ (fun i => (B i).val)) (he : V = M * N)
    {f g u v : MvPolynomial σ ℂ} (hf : f ∈ M) (hg : g ∈ M) (hu : u ∈ N) (hv : v ∈ N)
    (hi : LinearIndependent ℂ ![f, g]) (hj : LinearIndependent ℂ ![u, v]) : False := by
  obtain ⟨x, hx⟩ := exists_point (mul_ne_zero (show f ≠ 0 from hi.ne_zero 0)
    (show u ≠ 0 from hj.ne_zero 0))
  rw [map_mul] at hx
  obtain ⟨y, hy⟩ := exists_point (mul_ne_zero (diff_ne_zero hi x (left_ne_zero_of_mul hx))
    (diff_ne_zero hj x (right_ne_zero_of_mul hx)))
  have hmul {p q} (hp : p ∈ M) (hq : q ∈ N) : p * q ∈ V :=
    he.symm ▸ Submodule.mul_mem_mul hp hq
  have h := sum_preserves_relation B hB x y (hmul hf hu) (hmul hg hv)
    (hmul hf hv) (hmul hg hu) (by ring)
  simp only [map_mul] at h
  apply hy
  simp only [map_mul, map_sub, eval_C]
  linear_combination h

end Products

section Factor

variable {σ ι : Type} [Finite ι] {V M N : Submodule ℂ (MvPolynomial σ ℂ)}

private theorem gcd_factor (he : V = M * N)
    (hg : ∀ p : MvPolynomial σ ℂ, Irreducible p → ∃ f ∈ V, ¬ p ∣ f) :
    ∀ p : MvPolynomial σ ℂ, Irreducible p → ∃ f ∈ M, ¬ p ∣ f := by
  intro p hp
  obtain ⟨f, hf, hn⟩ := hg p hp
  rw [he] at hf
  by_contra! h
  exact hn (Submodule.mul_induction_on hf (fun x hx y _ => dvd_mul_of_dvd_left (h x hx) y)
    (fun _ _ => dvd_add))

/-- If a dominant system of gcd one is a product of two systems,
one factor consists only of scalars. -/
theorem dominant_product_obstruction (B : Module.Basis ι ℂ V)
    (hB : AlgebraicIndependent ℂ (fun i => (B i).val)) (he : V = M * N)
    (hg : ∀ p : MvPolynomial σ ℂ, Irreducible p → ∃ f ∈ V, ¬ p ∣ f)
    {f u : MvPolynomial σ ℂ} (hf : f ∈ M) (hu : u ∈ N) (hf₀ : f ≠ 0) (hu₀ : u ≠ 0) :
    IsUnit f ∨ IsUnit u := by
  by_contra! h
  obtain ⟨g, hg', hi⟩ := exists_linearIndependent_pair_of_gcdOne M (gcd_factor he hg) f hf₀ h.1
  obtain ⟨v, hv, hj⟩ := exists_linearIndependent_pair_of_gcdOne N
    (gcd_factor (he.trans (mul_comm M N)) hg) u hu₀ h.2
  exact no_rectangle B hB he hf hg' hu hv hi hj

end Factor

/-- Dominance on the source precludes two distinct mixed primes.
The coefficient is unrestricted. -/
theorem detIrreducible_of_sourceUnitDominant (p : Pair) (hp : p.IsReduced)
    (hd : SourceUnitDominant p) : p.DetIrreducible := by
  classical
  have hDW := globalFactorDeterminantalSpanningInput_of_algebraicallyClosedSincere_input
    Spanning.algebraicallyClosedSincereSpanningInput
  have hspan := factorDeterminantalSpanningInput_of_globalSpanning hDW
  obtain ⟨D⟩ := exists_factorEulerDecomposition hspan p hp
  let F := D.primes
  let V := semiInvariants ℂ p.source (eulerWeightRight p.target)
  let W := fun i => semiInvariants ℂ p.source (F.sourceWeight i)
  have he : V = ∏ i, W i := F.source_unit_eq_prod hp.2.1
    (determinantPolynomial_ne_zero_of_positive D.indexing hp.1.1) (hspan p hp D.indexing).1
  have hv : V ≠ ⊥ := semiInvariants_ne_bot_of_genericHom_eq_zero D.indexing hp.1.1.2
  have hds := Spanning.determinantalSpanning_of_algebraicallyClosedSincere_input (k := ℂ)
    Spanning.algebraicallyClosedSincereSpanningInput p.source p.quiver.increasing
  let _ := hds.finiteDimensional (eulerWeightRight p.target)
  let B := Module.finBasisOfFinrankEq ℂ V (show Module.finrank ℂ V = p.coeff from rfl)
  have hn (i) (f : MvPolynomial (RepVar p.source) ℂ) (hf : f ∈ W i) : ¬ IsUnit f := by
    intro hu
    obtain ⟨c, hc, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have hz := eq_zero_of_C_mem_semiInvariants hc.ne_zero hf hp.2.1
    apply D.target_nonzero i
    apply Reduction.eulerWeightRight_injective_of_acyclic p.quiver.increasing
    rw [← D.sourceWeight, eulerWeightRight_zero]
    exact hz
  have unique (i j : Fin F.count) : i = j := by
    by_contra hij
    let J := Finset.univ.erase i
    let R := ∏ t ∈ J.erase j, W t
    have he' : V = W i * (W j * R) := by
      rw [he, ← Finset.mul_prod_erase _ W (Finset.mem_univ i)]
      exact congrArg (W i * ·)
        (Finset.mul_prod_erase J W (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).symm
    rw [he', Ne, Submodule.mul_eq_bot, Submodule.mul_eq_bot, not_or, not_or] at hv
    obtain ⟨f, hf, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv.1
    obtain ⟨g, hg, hg₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv.2.1
    obtain ⟨r, hr, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv.2.2
    have h := dominant_product_obstruction B (hd B) he' hp.2.2.2.2.2.1 hf
      (Submodule.mul_mem_mul hg hr) hf₀ (mul_ne_zero hg₀ hr₀)
    exact hn j g hg (isUnit_of_mul_isUnit_left (h.resolve_left (hn i f hf)))
  have hpos : 0 < F.count := by
    by_contra! h
    let _ : IsEmpty (Fin F.count) := ⟨fun i => by have := i.isLt; lia⟩
    apply hp.2.2.2.1.1
    funext v
    exact (D.source_sum v).symm.trans (Finset.sum_of_isEmpty _)
  let _ : Unique (Fin F.count) := ⟨⟨⟨0, hpos⟩⟩, fun i => unique i _⟩
  refine ⟨D.indexing, F.factorization.irreducible_iff.mpr ?_⟩
  rw [Fintype.prod_unique]
  exact F.irreducible _

end StretchedLRFiniteness.Skeleton
