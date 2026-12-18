/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Fable 5, Per Alexandersson

Focused port from TauCeti/LinearAlgebra/Matrix/Rank.lean, commit
b2350004c40546f72a9ed4f47921b94b9517174e (Apache-2.0).
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
public import AFPublic.Shared.LinearAlgebra.Basis.OrderedGreedy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Determinant certificates, specialization and prefix ranks

Nonzero minors and integer coefficients certify exact ranks. Determinants
specialize safely through polynomial representatives. Strict prefix rank growth
is the greedy independence criterion modulo the initial row span.
-/

public section Minors

namespace Matrix

/-- Independent rows over a field have an invertible maximal minor. (Tau Ceti's version is
private, so this public copy stays.) -/
theorem linearIndependent_row_iff_exists_det_submatrix_ne_zero_of_field
    {m n K : Type*} [Fintype m] [DecidableEq m] [Finite n] [Field K]
    {A : Matrix m n K} :
    LinearIndependent K A.row ↔ ∃ e : m ↪ n, (A.submatrix id e).det ≠ 0 := by
  have : Fintype n := Fintype.ofFinite n
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card m = Fintype.card κ := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
        ← rank_eq_finrank_span_cols, h.rank_matrix]
    let e : m ↪ n := (Fintype.equivOfCardEq hcard).toEmbedding.trans ⟨a, ha⟩
    have hcol : LinearIndependent K (A.submatrix id e).col :=
      hli.comp _ (Fintype.equivOfCardEq hcard).injective
    exact ⟨e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_col_iff_isUnit.1 hcol)).ne_zero⟩
  · exact LinearIndependent.of_comp (LinearMap.funLeft K K e)
      (linearIndependent_rows_of_det_ne_zero he)

section CoefficientCertificates

variable {ι m n K : Type*} [Finite m] [Fintype n] [Field K]

/-- A nonzero integer coefficient in an ordered minor certifies its size. -/
def CoefficientCertificate (A : Matrix m n (MvPolynomial ι ℤ)) (p : ℕ) : Prop :=
  ∃ (r : Fin p ↪ m) (c : Fin p ↪ n) (ν : ι →₀ ℕ),
    (A.submatrix r c).det.coeff ν ≠ 0

/-- Largest size certified by an integer coefficient; the empty minor is permitted. -/
noncomputable def coefficientRank (A : Matrix m n (MvPolynomial ι ℤ)) : ℕ := by
  classical
  exact Nat.findGreatest (CoefficientCertificate A) (Fintype.card n)

/-- Coefficient certificates compute rank after every faithful embedding into a field. -/
theorem coefficientCertificate_iff_le_rank (A : Matrix m n (MvPolynomial ι ℤ))
    (f : MvPolynomial ι ℤ →+* K) (hf : Function.Injective f) (p : ℕ) :
    CoefficientCertificate A p ↔ p ≤ (A.map f).rank := by
  classical
  rw [le_rank_iff_exists_det_submatrix_ne_zero]
  have hminor (r : Fin p ↪ m) (c : Fin p ↪ n) :
      ((A.map f).submatrix r c).det ≠ 0 ↔ (A.submatrix r c).det ≠ 0 := by
    have hd : f (A.submatrix r c).det = ((A.map f).submatrix r c).det :=
      f.map_det (A.submatrix r c)
    rw [← hd, ← map_zero f, hf.ne_iff]
  simp only [hminor, MvPolynomial.ne_zero_iff]
  rfl

/-- The maximum coefficient certificate equals the rational-function-field rank. -/
theorem coefficientRank_eq_rank (A : Matrix m n (MvPolynomial ι ℤ))
    (f : MvPolynomial ι ℤ →+* K) (hf : Function.Injective f) :
    coefficientRank A = (A.map f).rank := by
  classical
  rw [coefficientRank, Nat.findGreatest_eq_iff]
  exact ⟨by simpa using (A.map f).rank_le_card_width,
    fun _ => (coefficientCertificate_iff_le_rank A f hf _).2 le_rfl,
    fun p hp _ hc => (not_le_of_gt hp) ((coefficientCertificate_iff_le_rank A f hf p).1 hc)⟩

end CoefficientCertificates

end Matrix
end Minors

public section Specialization

namespace Matrix

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

/-- A nonzero specialized determinant certifies a nonzero polynomial determinant. -/
theorem det_ne_zero_of_map_det_ne_zero (f : R →+* S) (M : Matrix ι ι R)
    (h : (M.map f).det ≠ 0) : M.det ≠ 0 := by
  intro he
  exact h (by change (f.mapMatrix M).det = 0; rw [← f.map_det, he, map_zero])

/-- An injective coefficient map preserves determinant nonvanishing. -/
theorem det_map_ne_zero (f : R →+* S) (hf : Function.Injective f)
    (M : Matrix ι ι R) (h : M.det ≠ 0) : (M.map f).det ≠ 0 := by
  change (f.mapMatrix M).det ≠ 0
  rw [← f.map_det]
  exact fun he => h (hf (he.trans (map_zero f).symm))

private theorem det_scaled (M : Matrix ι ι R) (a b : ι → R) :
    Matrix.det (of fun i j => a i * M i j * b j) =
      (∏ i, a i) * M.det * (∏ i, b i) := by
  have heq : (of fun i j => a i * M i j * b j : Matrix ι ι R) =
      of (fun i j => b j * (of fun i j => a i * M i j) i j) := by
    ext i j
    simp only [of_apply, mul_comm]
  rw [heq, det_mul_row, det_mul_column]
  ring

/-- Nonzero row and column scalings are reversible over a domain. -/
theorem det_ne_zero_of_scaled [IsDomain R] (M : Matrix ι ι R) (a b : ι → R)
    (h : Matrix.det (of fun i j => a i * M i j * b j) ≠ 0) : M.det ≠ 0 := by
  rw [det_scaled] at h
  exact fun he => h (by rw [he, mul_zero, zero_mul])

/-- Nonzero row and column scalings preserve determinant nonvanishing. -/
theorem det_scaled_ne_zero [IsDomain R] (M : Matrix ι ι R) (a b : ι → R)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (h : M.det ≠ 0) :
    Matrix.det (of fun i j => a i * M i j * b j) ≠ 0 := by
  rw [det_scaled]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)) h)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i))

/-- A polynomial matrix with nonzero constant specialization stays nonsingular
under every injective embedding of its polynomial coefficient ring. -/
theorem det_polynomial_map_ne_zero (P : Matrix ι ι (Polynomial R))
    (f : Polynomial R →+* S) (hf : Function.Injective f)
    (h : (P.map (Polynomial.evalRingHom (0 : R))).det ≠ 0) :
    (P.map f).det ≠ 0 :=
  det_map_ne_zero f hf P (det_ne_zero_of_map_det_ne_zero _ P h)

end Matrix
end Specialization

public noncomputable section Prefixes

namespace Matrix

open Submodule

variable {k R C : Type*} [Field k] [Finite R] [Fintype C] {N : ℕ}
  (initial : R → C → k) (v : Fin N → C → k)

/-- Initial rows together with the first `p` vectors, including dependent ones. -/
@[expose]
def orderedPrefix (p : ℕ) (hp : p ≤ N) : Matrix (R ⊕ Fin p) C k :=
  Sum.elim initial (fun t => v (Fin.castLE hp t))

/-- Span of all rows in the prefix, expressed without an enumeration of initial rows. -/
def prefixRowSpan (p : ℕ) : Submodule k (C → k) :=
  Submodule.span k (Set.range initial) ⊔ Submodule.span k (v '' {i | i.val < p})

/-- Prefix rank is the dimension of this actual row span. -/
theorem rank_orderedPrefix (p : ℕ) (hp : p ≤ N) :
    (orderedPrefix initial v p hp).rank = Module.finrank k (prefixRowSpan initial v p) := by
  have hr : Set.range (orderedPrefix initial v p hp).row =
      Set.range initial ∪ v '' {i | i.val < p} := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Sum.exists,
      orderedPrefix, Sum.elim_inl, Sum.elim_inr, Matrix.row]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨_, i.2, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨⟨i, hi⟩, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hr, Submodule.span_union, prefixRowSpan]

omit [Finite R] [Fintype C] in
/-- Appending one specified row adjoins its one-dimensional span. -/
theorem prefixRowSpan_succ (i : Fin N) :
    prefixRowSpan initial v (i.val + 1) =
      prefixRowSpan initial v i.val ⊔ Submodule.span k {v i} := by
  have hs : {t : Fin N | t.val < i.val + 1} = insert i {t | t.val < i.val} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
    lia
  rw [prefixRowSpan, hs, Set.image_insert_eq, Submodule.span_insert, prefixRowSpan]
  ac_rfl

omit [Finite R] [Fintype C] in
/-- The quotient test is membership modulo the initial span and all preceding vectors. -/
theorem quotient_previousSpan_iff (i : Fin N) :
    (Submodule.span k (Set.range initial)).mkQ (v i) ∈
      Module.previousSpan (k := k)
        (fun t => (Submodule.span k (Set.range initial)).mkQ (v t)) i ↔
      v i ∈ prefixRowSpan initial v i.val := by
  let W := Submodule.span k (Set.range initial)
  have he : Module.previousSpan (k := k) (fun t => W.mkQ (v t)) i =
      (Module.previousSpan (k := k) v i).map W.mkQ := by
    simp [Module.previousSpan, Submodule.map_span, Set.image_image]
  rw [he]
  change v i ∈ Submodule.comap W.mkQ ((Module.previousSpan v i).map W.mkQ) ↔ _
  rw [Submodule.comap_map_mkQ]
  rfl

/-- Strict growth of exact prefix ranks is the ordered quotient independence criterion. -/
theorem rank_orderedPrefix_lt_iff (i : Fin N) :
    (orderedPrefix initial v i.val (by lia)).rank <
      (orderedPrefix initial v (i.val + 1) (by lia)).rank ↔
    (Submodule.span k (Set.range initial)).mkQ (v i) ∉
      Module.previousSpan (k := k)
        (fun t => (Submodule.span k (Set.range initial)).mkQ (v t)) i := by
  rw [rank_orderedPrefix, rank_orderedPrefix, quotient_previousSpan_iff,
    prefixRowSpan_succ]
  by_cases hm : v i ∈ prefixRowSpan initial v i.val
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)]
    simp [hm]
  · rw [Submodule.finrank_sup_span_singleton hm]
    simp [hm]

end Matrix
end Prefixes
