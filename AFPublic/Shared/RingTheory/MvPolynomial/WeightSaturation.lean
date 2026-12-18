/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.MvPolynomial.BigradedSubalgebra
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Finsupp.PWO
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic

/-! # Weight saturation and generation in bounded degree -/

@[expose] public noncomputable section

open Module

namespace MvPolynomial

open Finsupp

variable {k K S ι M : Type*}

section Monoid

variable [AddCommMonoid M]

/-- The exponent vectors `ε` of the monomials in the generators whose weight lies on the ray of
`μ`: `weight w ε = ε.degree • μ`. -/
def rayMonoid (w : ι → M) (μ : M) : AddSubmonoid (ι →₀ ℕ) :=
  (weight w).eqLocusM ((multiplesHom M μ).comp degree)

theorem mem_rayMonoid {w : ι → M} {μ : M} {ε : ι →₀ ℕ} :
    ε ∈ rayMonoid w μ ↔ weight w ε = ε.degree • μ := by
  simp [rayMonoid, AddMonoidHom.mem_eqLocusM]

/-- **Gordan's lemma** for the monoid of monomials of weight on the ray of `μ`: it is finitely
generated. -/
theorem rayMonoid_fg [Finite ι] [IsCancelAdd M] (w : ι → M) (μ : M) : (rayMonoid w μ).FG :=
  AddSubmonoid.fg_eqLocusM _ _

/-- The weights `w i`, `i ∈ s`, are *saturated at `μ`*: whenever `n • μ` is a sum of `n ≥ 1`
weights `w i` with `i ∈ s` (with repetition), `μ` is the weight of some `i ∈ s`. For
`s = {i | x i ≠ 0}` this is implied by `W(x) = conv W(x) ∩ ℤ^m` for the set `W(x)` of weights of
the generators that do not vanish at `x`. -/
def IsSaturatedAt (w : ι → M) (μ : M) (s : Set ι) : Prop :=
  ∀ ε ∈ rayMonoid w μ, ε ≠ 0 → (ε.support : Set ι) ⊆ s → ∃ i ∈ s, w i = μ

end Monoid

/-- The component of a product with a weighted homogeneous factor. -/
theorem weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous {σ R N : Type*}
    [CommSemiring R] [AddCancelCommMonoid N] {w : σ → N} (a : N) {b : N}
    (p : MvPolynomial σ R) {q : MvPolynomial σ R} (hq : q.IsWeightedHomogeneous w b) :
    weightedHomogeneousComponent w (a + b) (p * q) = weightedHomogeneousComponent w a p * q := by
  classical
  let _ := weightedGradedAlgebra R w
  have key : ∀ (x : MvPolynomial σ R) (i : N),
      (DirectSum.decompose (weightedHomogeneousSubmodule R w) x i : MvPolynomial σ R) =
        weightedHomogeneousComponent w i x :=
    fun x i => weightedDecomposition.decompose'_apply R w x i
  rw [← key, ← key]
  exact DirectSum.coe_decompose_mul_add_of_right_mem _ hq

section Main

variable [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [CommRing S] [Algebra k S]
  [AddCancelCommMonoid M] [Finite ι] {g : ι → S} {w : ι → M} {μ : M}

/-- **Step 2.** For a nonzero exponent vector `ε` on the ray of `μ`, under pointwise
saturation some power of the product `g ^ ε` lies in `A 1 * A (N * ε.degree - 1)`. -/
theorem exists_pow_mem_rayPiece_one_mul (hrel : HasBihomogeneousRelations k g w)
    (hsat : ∀ x ∈ zeroLocus K (RingHom.ker (aeval g : MvPolynomial ι k →ₐ[k] S)),
      IsSaturatedAt w μ {i | x i ≠ 0})
    {ε : ι →₀ ℕ} (hε : ε ∈ rayMonoid w μ) (hε0 : ε ≠ 0) :
    ∃ N, 0 < N ∧ aeval g (monomial (N • ε) (1 : k)) ∈
      rayPiece k g w μ 1 * rayPiece k g w μ (N * ε.degree - 1) := by
  classical
  have := Fintype.ofFinite ι
  set I := RingHom.ker (aeval g : MvPolynomial ι k →ₐ[k] S)
  let J : Ideal (MvPolynomial ι k) :=
    I ⊔ Ideal.span (Set.range fun i : {i // w i = μ} => (X i.1 : MvPolynomial ι k))
  -- the monomial `X ^ ε` vanishes on the zero locus of `J`
  have hvan : monomial ε (1 : k) ∈ vanishingIdeal k (zeroLocus K J) := by
    intro x hx
    have hxI : x ∈ zeroLocus K I := fun p hp => hx p (Ideal.mem_sup_left hp)
    have hx0 : ∀ i, w i = μ → x i = 0 := fun i hi => by
      simpa using hx (X i) (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
    by_contra hne
    rw [aeval_monomial, map_one, one_mul] at hne
    have hsupp : (ε.support : Set ι) ⊆ {i | x i ≠ 0} := fun i hi h0 =>
      hne (Finsupp.prod_eq_zero_iff.mpr
        ⟨i, hi, by rw [h0]; exact zero_pow (Finsupp.mem_support_iff.mp hi)⟩)
    obtain ⟨i, hi, hiμ⟩ := hsat x hxI ε hε hε0 hsupp
    exact hi (hx0 i hiμ)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨N, hN⟩ := hvan
  have hN' : monomial ε (1 : k) ^ (N + 1) ∈ J := by
    rw [pow_succ]
    exact J.mul_mem_right _ hN
  rw [monomial_pow, one_pow] at hN'
  refine ⟨N + 1, N.succ_pos, ?_⟩
  obtain ⟨q, hq, t, ht, hqt⟩ := Submodule.mem_sup.mp hN'
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
  -- the bidegree of `X ^ ((N + 1) • ε)`
  set n := (N + 1) * ε.degree with hn_def
  have hn : 1 ≤ n :=
    Nat.mul_pos N.succ_pos (Nat.pos_of_ne_zero ((degree_eq_zero_iff ε).not.mpr hε0))
  have hhom : (monomial ((N + 1) • ε) (1 : k)).IsWeightedHomogeneous (degWeight w)
      (n, n • μ) := by
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [weight_degWeight, map_nsmul, map_nsmul, mem_rayMonoid.mp hε, smul_smul, smul_eq_mul]
  have hX : ∀ i : {i // w i = μ},
      (X i.1 : MvPolynomial ι k).IsWeightedHomogeneous (degWeight w) (1, μ) := fun i => by
    have h : degWeight w i.1 = (1, μ) := by simp [degWeight, i.2]
    rw [← h]
    exact isWeightedHomogeneous_X k (degWeight w) i.1
  have hm : ((n, n • μ) : ℕ × M) = (n - 1, (n - 1) • μ) + (1, μ) := by
    refine Prod.ext (by simp only [Prod.fst_add]; lia) ?_
    simp only [Prod.snd_add]
    rw [← succ_nsmul, Nat.sub_add_cancel hn]
  have key := congr_arg (fun p => aeval g (weightedHomogeneousComponent (degWeight w) (n, n • μ) p))
    hqt
  rw [weightedHomogeneousComponent_eq_self hhom] at key
  rw [← key, map_add, map_add, map_sum, map_sum, (RingHom.mem_ker).mp (hrel q hq _), zero_add]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [hm, weightedHomogeneousComponent_add_mul_of_isWeightedHomogeneous _ _ (hX i), map_mul,
    aeval_X, mul_comm (aeval g _) (g i.1)]
  exact Submodule.mul_mem_mul (mem_rayPiece_one i.2)
    (aeval_mem_bigradedPiece (weightedHomogeneousComponent_isWeightedHomogeneous _ _))

/-- **Generation in bounded degree** (`prop:finite`). If the relations among the generators are
bihomogeneous and the weights are saturated at `μ` at every point of the variety of relations,
then `A n = A 1 * A (n - 1)` for all large `n`, where `A n = rayPiece k g w μ n`. -/
theorem exists_rayPiece_eq_mul (hrel : HasBihomogeneousRelations k g w)
    (hsat : ∀ x ∈ zeroLocus K (RingHom.ker (aeval g : MvPolynomial ι k →ₐ[k] S)),
      IsSaturatedAt w μ {i | x i ≠ 0}) :
    ∃ n₀, ∀ n, n₀ < n →
      rayPiece k g w μ n = rayPiece k g w μ 1 * rayPiece k g w μ (n - 1) := by
  classical
  obtain ⟨S₀, hS₀, hfin⟩ := (AddSubmonoid.fg_iff _).mp (rayMonoid_fg w μ)
  obtain ⟨F, hF⟩ : ∃ F : Finset (ι →₀ ℕ), AddSubmonoid.closure (F : Set (ι →₀ ℕ)) =
      rayMonoid w μ := ⟨hfin.toFinset, by rw [hfin.coe_toFinset]; exact hS₀⟩
  choose! N hNpos hN using fun ε (hε : ε ∈ rayMonoid w μ) (hε0 : ε ≠ 0) ↦
    exists_pow_mem_rayPiece_one_mul hrel hsat hε hε0
  refine ⟨∑ f ∈ F, (N f - 1) * f.degree, fun n hn =>
    le_antisymm ?_ (rayPiece_one_mul_le g w μ (by lia))⟩
  refine (bigradedPiece_eq_span (k := k) g w n (n • μ)).le.trans ?_
  rw [Submodule.span_le]
  rintro _ ⟨ε, ⟨hdeg, hwt⟩, rfl⟩
  have hεw : weight w ε = ε.degree • μ := by rw [hwt, hdeg]
  have hεE : ε ∈ AddSubmonoid.closure (F : Set (ι →₀ ℕ)) := by
    rw [hF]
    exact mem_rayMonoid.mpr hεw
  obtain ⟨a, ha⟩ := AddSubmonoid.mem_closure_finset'.mp hεE
  -- some generator `f` occurs at least `N f` times
  obtain ⟨f, hf0, hfa⟩ : ∃ f : F, f.1 ≠ 0 ∧ N f.1 ≤ a f := by
    by_contra! hcon
    have : ε.degree ≤ ∑ f ∈ F, (N f - 1) * f.degree := by
      rw [ha, map_sum, ← Finset.sum_coe_sort F (fun f => (N f - 1) * f.degree)]
      refine Finset.sum_le_sum fun f _ => ?_
      rw [map_nsmul, smul_eq_mul]
      by_cases hf : f.1 = 0
      · simp [hf]
      · exact Nat.mul_le_mul_right _ (by have := hcon f hf; lia)
    lia
  have hfE : f.1 ∈ rayMonoid w μ := by
    rw [← hF]
    exact AddSubmonoid.subset_closure f.2
  have hle : N f.1 • f.1 ≤ ε := by
    rw [ha]
    calc N f.1 • f.1 ≤ a f • f.1 := nsmul_le_nsmul_left zero_le hfa
      _ ≤ ∑ i : F, a i • i.1 :=
        Finset.single_le_sum (f := fun i : F => a i • i.1) (fun i _ => zero_le)
          (Finset.mem_univ f)
  obtain ⟨ε', hsplit⟩ := exists_add_of_le hle
  have hε'w : weight w ε' = ε'.degree • μ := by
    have h1 := mem_rayMonoid.mp (AddSubmonoid.nsmul_mem _ hfE (N f.1))
    rw [hsplit, map_add, map_add, add_nsmul, h1] at hεw
    exact add_left_cancel hεw
  have hdeg' : ε.degree = N f.1 * f.1.degree + ε'.degree := by
    rw [hsplit, map_add, map_nsmul, smul_eq_mul]
  have hpos : 0 < N f.1 * f.1.degree :=
    Nat.mul_pos (hNpos _ hfE hf0) (Nat.pos_of_ne_zero ((degree_eq_zero_iff _).not.mpr hf0))
  have hidx : N f.1 * f.1.degree - 1 + ε'.degree = n - 1 := by lia
  change aeval g (monomial ε (1 : k)) ∈ _
  rw [hsplit, show (monomial (N f.1 • f.1 + ε') (1 : k)) =
    monomial (N f.1 • f.1) 1 * monomial ε' 1 by rw [monomial_mul_monomial, one_mul], map_mul]
  have hmem := Submodule.mul_mem_mul (hN _ hfE hf0)
    (aeval_monomial_mem_rayPiece (g := g) hε'w (1 : k))
  rw [mul_assoc] at hmem
  have hle' := mul_le_mul' (le_refl (rayPiece k g w μ 1))
    (rayPiece_mul_le g w μ (N f.1 * f.1.degree - 1) ε'.degree)
  rw [hidx] at hle'
  exact hle' hmem

/-- **Generation in bounded degree and the growth bound.** Under the hypotheses of
`exists_rayPiece_eq_mul`, with `A n = rayPiece k g w μ n`, there is `n₀` such that
`A n = A 1 * A (n - 1)` for `n > n₀` and `dim A n ≤ dim A n₀ * C(n - n₀ + dim A 1 - 1,
dim A 1 - 1)` for `n ≥ n₀`; in particular `dim A n = O(n ^ (dim A 1 - 1))`. -/
theorem exists_rayPiece_eq_mul_and_finrank_le (hrel : HasBihomogeneousRelations k g w)
    (hsat : ∀ x ∈ zeroLocus K (RingHom.ker (aeval g : MvPolynomial ι k →ₐ[k] S)),
      IsSaturatedAt w μ {i | x i ≠ 0}) :
    ∃ n₀, (∀ n, n₀ < n →
        rayPiece k g w μ n = rayPiece k g w μ 1 * rayPiece k g w μ (n - 1)) ∧
      ∀ n, n₀ ≤ n → finrank k (rayPiece k g w μ n) ≤ finrank k (rayPiece k g w μ n₀) *
        (n - n₀ + finrank k (rayPiece k g w μ 1) - 1).choose
          (finrank k (rayPiece k g w μ 1) - 1) := by
  obtain ⟨n₀, h⟩ := exists_rayPiece_eq_mul hrel hsat
  exact ⟨n₀, h, fun n hn => Submodule.finrank_le_of_eventually_eq_mul _ h hn⟩

end Main

end MvPolynomial
