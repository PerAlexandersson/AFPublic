/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.KernelBundle
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski

/-!
# Multi-projective elimination

## Main declarations

* `MvPolynomial.exists_multidegree_le_ideal`: if every zero of an ideal has a zero
  coordinate block, all monomials of sufficiently large degree in every block belong
  to the ideal.
* `AlgebraicGeometry.isClosed_affineZariski_setOf_exists_multihomogeneous_zero`:
  the projection of a multi-projective zero locus to its affine parameters is closed.

We use the Nullstellensatz for the monomial bound. At each parameter outside the
projection we choose finitely many monomial multiples from ideal-membership
certificates. Their coefficient matrix surjects onto one multihomogeneous piece.
Full row rank persists on an open neighborhood, which still excludes the projection.
The argument includes empty index types and needs no characteristic restriction.

This is the algebraic input to multi-projective elimination, used for the closedness
assertion in Schofield, *General representations of quivers* (1992), Lemma 3.1 and
Theorem 3.3(i); Derksen–Weyman, Theorem 2.7; companion §prelim.
-/

public section

open scoped BigOperators

namespace MvPolynomial

variable {k ι : Type*} [Field k] [IsAlgClosed k] [Finite ι]
  {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- The projective Nullstellensatz, with finitely many coordinate blocks. -/
theorem exists_multidegree_le_ideal (I : Ideal (MvPolynomial (Σ i, κ i) k))
    (hI : ∀ p ∈ zeroLocus k I, ∃ i, ∀ j, p ⟨i, j⟩ = 0) :
    ∃ N : ℕ, ∀ m : (Σ i, κ i) →₀ ℕ,
      (∀ i, N ≤ ∑ j, m ⟨i, j⟩) → monomial m 1 ∈ I := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hrad (g : ∀ i, κ i) : (∏ i, X (⟨i, g i⟩ : Σ i, κ i)) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro p hp
    obtain ⟨i, hi⟩ := hI p hp
    change eval p (∏ i, X (⟨i, g i⟩ : Σ i, κ i)) = 0
    simp only [map_prod, eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hi (g i))
  choose n hn using fun g ↦ (Ideal.mem_radical_iff.mp (hrad g))
  let e : ℕ := (∑ g, n g) + 1
  have he : 0 < e := Nat.succ_pos _
  have hpow (g : ∀ i, κ i) : (∏ i, X (⟨i, g i⟩ : Σ i, κ i)) ^ e ∈ I := by
    apply I.mem_of_dvd _ (hn g)
    exact pow_dvd_pow _ (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ g)) (Nat.le_succ _))
  refine ⟨((∑ i, Fintype.card (κ i)) + 1) * e, fun m hm ↦ ?_⟩
  have hchoose (i : ι) : ∃ j : κ i, e ≤ m ⟨i, j⟩ := by
    by_contra h
    push Not at h
    have hs : ∑ j, m ⟨i, j⟩ ≤ Fintype.card (κ i) * (e - 1) := by
      calc
        _ ≤ ∑ _j : κ i, (e - 1) := Finset.sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (h j)
        _ = _ := by simp
    have hc : Fintype.card (κ i) < (∑ i, Fintype.card (κ i)) + 1 :=
      Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i ↦ Fintype.card (κ i))
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
    have hb := hm i
    have hmul := Nat.mul_lt_mul_of_pos_right hc he
    have hmul' := Nat.mul_le_mul_left (Fintype.card (κ i)) (Nat.sub_le e 1)
    lia
  choose g hg using hchoose
  have hmono : (∏ i, X (⟨i, g i⟩ : Σ i, κ i)) ^ e =
      monomial (∑ i, Finsupp.single (⟨i, g i⟩ : Σ i, κ i) e) (1 : k) := by
    rw [← Finset.prod_pow]
    simp only [X_pow_eq_monomial]
    rw [monomial_sum_one]
  apply I.mem_of_dvd _ (hpow g)
  rw [hmono, monomial_dvd_monomial]
  refine ⟨Or.inr ?_, dvd_refl _⟩
  intro x
  rcases x with ⟨i, j⟩
  simp only [Finsupp.finsetSum_apply]
  have hsum : (∑ a : ι, (Finsupp.single (⟨a, g a⟩ : Σ i, κ i) e) ⟨i, j⟩) =
      (Finsupp.single (⟨i, g i⟩ : Σ i, κ i) e) ⟨i, j⟩ := by
    apply Finset.sum_eq_single i
    · simp_all
    · simp
  rw [hsum]
  by_cases hj : g i = j
  · grind
  · simp_all

end MvPolynomial

namespace AlgebraicGeometry

private noncomputable def blockWeight {ι : Type*} (κ : ι → Type*) :
    (Σ i, κ i) → ι → ℕ := by
  classical
  exact fun x ↦ Pi.single x.1 1

private theorem blockWeight_apply {ι : Type*} [Finite ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (m : (Σ i, κ i) →₀ ℕ) (i : ι) :
    Finsupp.weight (blockWeight κ) m i = ∑ j, m ⟨i, j⟩ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, Finset.sum_apply, Pi.smul_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [blockWeight]
  · intro a _ ha
    simp [blockWeight, Ne.symm ha]
  · simp

private theorem finite_block_degree {ι : Type*} [Finite ι] {κ : ι → Type*}
    [∀ i, Finite (κ i)] (D : ι → ℕ) :
    {m : (Σ i, κ i) →₀ ℕ | Finsupp.weight (blockWeight κ) m = D}.Finite := by
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (κ i) := Fintype.ofFinite (κ i)
  apply (Finsupp.finite_of_degree_eq (∑ i, D i)).subset
  intro m hm
  change m.degree = ∑ i, D i
  rw [Finsupp.degree_eq_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← blockWeight_apply, hm]

private theorem component_eq_sum {R ν M : Type*} [CommSemiring R] [AddCommMonoid M]
    (w : ν → M) (D : M) [Fintype {m : ν →₀ ℕ // Finsupp.weight w m = D}]
    (q : MvPolynomial ν R) :
    MvPolynomial.weightedHomogeneousComponent w D q =
      ∑ r : {m : ν →₀ ℕ // Finsupp.weight w m = D},
        MvPolynomial.monomial r.1 (q.coeff r.1) := by
  classical
  ext n
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_sum]
  by_cases hn : Finsupp.weight w n = D
  · rw [ite_eq_left hn]
    symm
    rw [Finset.sum_eq_single (⟨n, hn⟩ : {m : ν →₀ ℕ // Finsupp.weight w m = D})]
    · simp
    · simp_all
    · simp
  · rw [ite_eq_right hn]
    symm
    apply Finset.sum_eq_zero
    intro r _
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun h ↦ hn (h ▸ r.2)

private theorem homogeneous_map {R S ν M : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] (w : ν → M) (φ : R →+* S) {q : MvPolynomial ν R} {d : M}
    (hq : q.IsWeightedHomogeneous w d) : (MvPolynomial.map φ q).IsWeightedHomogeneous w d := by
  intro m hm
  apply hq
  exact fun h ↦ hm (by rw [MvPolynomial.coeff_map, h, map_zero])

private theorem eval_component_eq_zero {k ν M : Type*} [CommSemiring k] [AddCommMonoid M]
    (w : ν → M) (D : M) {q : MvPolynomial ν k} {d : M}
    (hq : q.IsWeightedHomogeneous w d) (p : ν → k) (hp : MvPolynomial.eval p q = 0) :
    MvPolynomial.eval p (MvPolynomial.weightedHomogeneousComponent w D q) = 0 := by
  classical
  by_cases h : D = d
  · subst D
    rwa [hq.weightedHomogeneousComponent_same]
  · rw [hq.weightedHomogeneousComponent_ne D h, map_zero]

end AlgebraicGeometry

namespace AlgebraicGeometry

open Classical in
/-- The projection of a multi-projective polynomial zero locus to its affine parameters
is closed. Each coordinate block is required to be nonzero. -/
theorem isClosed_affineZariski_setOf_exists_multihomogeneous_zero
    {k σ ι s : Type*} [Field k] [IsAlgClosed k] [Finite σ] [Finite ι] [Finite s]
    {κ : ι → Type*} [∀ i, Finite (κ i)]
    (f : s → MvPolynomial (Σ i, κ i) (MvPolynomial σ k)) (d : s → ι → ℕ)
    (hf : ∀ t, (f t).IsWeightedHomogeneous
      (fun x : Σ i, κ i ↦ (Pi.single x.1 1 : ι → ℕ)) (d t)) :
    @IsClosed (σ → k) (affineZariskiTopology k σ)
      {y : σ → k | ∃ p : (Σ i, κ i) → k,
        (∀ i, ∃ j, p ⟨i, j⟩ ≠ 0) ∧
        ∀ t, MvPolynomial.eval p (MvPolynomial.map (MvPolynomial.eval y) (f t)) = 0} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (κ i) := Fintype.ofFinite (κ i)
  let : Fintype s := Fintype.ofFinite s
  let : TopologicalSpace (σ → k) := affineZariskiTopology k σ
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  let f₀ : s → MvPolynomial (Σ i, κ i) k :=
    fun t ↦ MvPolynomial.map (MvPolynomial.eval y) (f t)
  let I := Ideal.span (Set.range f₀)
  have hI : ∀ p ∈ MvPolynomial.zeroLocus k I, ∃ i, ∀ j, p ⟨i, j⟩ = 0 := by
    intro p hp
    by_contra h
    push Not at h
    apply hy
    refine ⟨p, h, fun t ↦ ?_⟩
    exact hp (f₀ t) (Ideal.subset_span (Set.mem_range_self t))
  obtain ⟨N, hN⟩ := MvPolynomial.exists_multidegree_le_ideal I hI
  let D : ι → ℕ := fun _ ↦ N
  let ρ := {m : (Σ i, κ i) →₀ ℕ // Finsupp.weight (blockWeight κ) m = D}
  have : Finite ρ := (finite_block_degree D).to_subtype
  let : Fintype ρ := Fintype.ofFinite ρ
  have hmem (r : ρ) : MvPolynomial.monomial r.1 1 ∈ I := by
    apply hN r.1
    intro i
    rw [← blockWeight_apply, r.2]
  choose g hg using fun r ↦ (Ideal.mem_span_range_iff_exists_fun.mp (hmem r))
  let τ := Σ r : ρ, Σ t : s, {m // m ∈ (g r t).support}
  let : Fintype τ := Fintype.ofFinite τ
  let col (c : τ) : MvPolynomial (Σ i, κ i) (MvPolynomial σ k) :=
    MvPolynomial.monomial c.2.2.1 1 * f c.2.1
  let A : Matrix ρ τ (MvPolynomial σ k) := fun r c ↦ (col c).coeff r.1
  let C (z : σ → k) : Matrix ρ τ k := evalMatrix A z
  have hC (z : σ → k) (r : ρ) (c : τ) :
      C z r c = (MvPolynomial.map (MvPolynomial.eval z) (col c)).coeff r.1 := by
    change MvPolynomial.eval z ((col c).coeff r.1) = _
    exact (MvPolynomial.coeff_map (MvPolynomial.eval z) (col c) r.1).symm
  have hsurj : (C y).mulVec.Surjective := by
    change Function.Surjective (C y).mulVecLin
    rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
    let V := Submodule.span k (Set.range (C y).col)
    change V = ⊤
    have hsingle (r : ρ) : Pi.single r (1 : k) ∈ V := by
      have hsum : (fun r' : ρ ↦ (∑ t, g r t * f₀ t).coeff r'.1) ∈ V := by
        have hexp (t : s) : (fun r' : ρ ↦ (g r t * f₀ t).coeff r'.1) =
            ∑ m : {m // m ∈ (g r t).support},
              (g r t).coeff m.1 • (C y).col ⟨r, t, m⟩ := by
          ext r'
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hC]
          change (g r t * f₀ t).coeff r'.1 =
            ∑ m : {m // m ∈ (g r t).support}, (g r t).coeff m.1 *
              (MvPolynomial.map (MvPolynomial.eval y)
                (MvPolynomial.monomial m.1 1 * f t)).coeff r'.1
          simp only [map_mul, MvPolynomial.map_monomial, map_one]
          calc
            _ = ∑ m ∈ (g r t).support,
                (MvPolynomial.monomial m ((g r t).coeff m) * f₀ t).coeff r'.1 := by
              conv_lhs => rw [MvPolynomial.as_sum (g r t), Finset.sum_mul,
                MvPolynomial.coeff_sum]
            _ = ∑ m ∈ (g r t).support, (g r t).coeff m *
                (MvPolynomial.monomial m 1 * f₀ t).coeff r'.1 := by
              apply Finset.sum_congr rfl
              intro m _
              simp only [MvPolynomial.coeff_monomial_mul', one_mul]
              split_ifs <;> simp
            _ = _ := Finset.sum_subtype (F := inferInstance) (g r t).support
              (fun _ ↦ Iff.rfl) (fun m ↦ (g r t).coeff m *
                (MvPolynomial.monomial m 1 * f₀ t).coeff r'.1)
        have heq : (fun r' : ρ ↦ (∑ t, g r t * f₀ t).coeff r'.1) =
            ∑ t, (fun r' : ρ ↦ (g r t * f₀ t).coeff r'.1) := by
          ext r'
          simp
        rw [heq]
        apply V.sum_mem
        intro t _
        rw [hexp]
        apply V.sum_mem
        intro m _
        apply V.smul_mem
        exact Submodule.subset_span ⟨⟨r, t, m⟩, rfl⟩
      rw [hg r] at hsum
      have heq : (fun r' : ρ ↦ (MvPolynomial.monomial r.1 (1 : k)).coeff r'.1) =
          Pi.single r 1 := by
        ext r'
        simp only [MvPolynomial.coeff_monomial, Pi.single_apply]
        congr 1
        apply propext
        exact ⟨fun h ↦ (Subtype.ext h).symm, fun h ↦ congrArg Subtype.val h.symm⟩
      rwa [heq] at hsum
    apply top_unique
    intro v _
    have hv : v = ∑ r : ρ, v r • Pi.single r (1 : k) := by
      simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
        ((Pi.basisFun k ρ).sum_repr v).symm
    rw [hv]
    exact V.sum_mem fun r _ ↦ V.smul_mem (v r) (hsingle r)
  have hopen : IsOpen {z : σ → k | (C z).mulVec.Surjective} := by
    by_cases hcard : Fintype.card ρ = 0
    · have : IsEmpty ρ := Fintype.card_eq_zero_iff.mp hcard
      have heq : {z : σ → k | (C z).mulVec.Surjective} = Set.univ := by
        ext z
        simp [Function.Surjective, funext_iff]
      rw [heq]
      exact isOpen_univ
    · have heq : {z : σ → k | (C z).mulVec.Surjective} =
          {z : σ → k | Fintype.card ρ - 1 < (C z).rank} := by
        ext z
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.mulVec_surjective_iff_rank_eq_card]
        have hle := (C z).rank_le_card_height
        have hpos := Nat.pos_of_ne_zero hcard
        lia
      rw [heq]
      exact isOpen_affineZariski_lt_rank A _
  refine ⟨{z | (C z).mulVec.Surjective}, ?_, hopen, hsurj⟩
  intro z hz hbad
  obtain ⟨p, hp, hpf⟩ := hbad
  choose j hj using hp
  let m : (Σ i, κ i) →₀ ℕ := ∑ i, Finsupp.single (⟨i, j i⟩ : Σ i, κ i) N
  have hm : Finsupp.weight (blockWeight κ) m = D := by
    ext i
    simp only [m, map_sum, Finsupp.weight_single, Finset.sum_apply, Pi.smul_apply]
    simp [blockWeight, Pi.single_apply, D]
  let r : ρ := ⟨m, hm⟩
  obtain ⟨v, hv⟩ := hz (Pi.single r 1)
  have hzero (c : τ) :
      MvPolynomial.eval p (MvPolynomial.weightedHomogeneousComponent
        (blockWeight κ) D (MvPolynomial.map (MvPolynomial.eval z) (col c))) = 0 := by
    apply eval_component_eq_zero
      (blockWeight κ) D (homogeneous_map _ _ ((MvPolynomial.isWeightedHomogeneous_monomial
        (blockWeight κ) c.2.2.1 1 rfl).mul (hf c.2.1)))
    simp only [map_mul, hpf, mul_zero]
  have heval (c : τ) :
      ∑ r' : ρ, C z r' c * MvPolynomial.eval p (MvPolynomial.monomial r'.1 (1 : k)) = 0 := by
    have hc := hzero c
    rw [component_eq_sum] at hc
    simpa only [map_sum, MvPolynomial.eval_monomial, hC, one_mul] using hc
  have htotal : ∑ r' : ρ, ((C z).mulVec v) r' *
      MvPolynomial.eval p (MvPolynomial.monomial r'.1 (1 : k)) = 0 := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c _
    have hc := congrArg (fun x : k ↦ v c * x) (heval c)
    simpa only [Finset.mul_sum, mul_zero, mul_left_comm, mul_assoc] using hc
  rw [hv] at htotal
  have hvan : MvPolynomial.eval p (MvPolynomial.monomial m (1 : k)) = 0 := by
    rw [Finset.sum_eq_single r] at htotal
    · simpa only [Pi.single_eq_same, one_mul] using htotal
    · simp_all
    · simp
  have hprod : MvPolynomial.monomial m (1 : k) =
      ∏ i, (MvPolynomial.X (⟨i, j i⟩ : Σ i, κ i) : MvPolynomial (Σ i, κ i) k) ^ N := by
    simp only [m, MvPolynomial.monomial_sum_one, MvPolynomial.X_pow_eq_monomial]
  rw [hprod, map_prod] at hvan
  simp only [map_pow, MvPolynomial.eval_X] at hvan
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hj i)) hvan

end AlgebraicGeometry
