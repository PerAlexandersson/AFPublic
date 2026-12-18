/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime

public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.ModuleZariski
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.LinearAlgebra.Matrix.Rank
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.PolynomialImageDim
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# Dominant Polynomial Maps and the Characteristic-Zero Jacobian Criterion

We prove the Zariski-openness of the full-rank Jacobian
locus, the characteristic-zero algebraic Jacobian criterion for algebraically independent polynomial
families, and the two-way equivalence between Zariski dominance on basic open sets and generic
surjectivity of the Jacobian matrix.

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/DominantJacobian.lean`,
commit `73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
witnesses removed, `omega` replaced by `lia`; the two forward dominance statements acquire
`[CharZero K]` to use the AF characteristic-zero algebraic independence criterion. The
algebraic criterion specializes the Jacobian criterion modulo a prime ideal to the zero ideal.
The full-rank-open results remain characteristic-free. This supplies the affine Jacobian layer
for the companion's §prelim and DW Theorem 2.7 (arXiv v2).

## Main declarations

* `AlgebraicGeometry.mulVec_surjective_iff_exists_det_submatrix_ne_zero`: over any field `K`,
  surjectivity of `M.mulVec` is equivalent to the existence of an invertible maximal column
  submatrix of `M`.
* `AlgebraicGeometry.isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt`: over any field `K`,
  the locus `{v | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective}` is Zariski open in `σ → K`.
* `AlgebraicGeometry.exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent`: over a
  field `K` of characteristic `0`, any algebraically independent family `P : τ → MvPolynomial σ K`
  has a nonzero maximal minor of its formal Jacobian matrix over `MvPolynomial σ K`.
* `AlgebraicGeometry.exists_nonempty_isOpen_subset_image_of_mulVec_surjective_jacobiMatrixAt`:
  over an algebraically closed field `K` of characteristic zero, surjectivity of
  `jacobiMatrixAt P v` at a point of a
  nonempty basic open `{x | MvPolynomial.aeval x h ≠ 0}` implies that the image contains a nonempty
  basic Zariski-open subset.
* `AlgebraicGeometry.dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt`: over a
  characteristic-zero
  field `K`, surjectivity of `jacobiMatrixAt P v` at a point of `{x | MvPolynomial.aeval x h ≠ 0}`
  (`h ≠ 0`) implies Zariski density of the image.
* `AlgebraicGeometry.exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image`:
  over a characteristic-`0` field `K`, Zariski density of the image of `{x | aeval x h ≠ 0}`
  (`h ≠ 0`) produces a nonempty Zariski-open subset `V ⊆ {x | aeval x h ≠ 0}` on which
  `jacobiMatrixAt P v` is surjective.
* `AlgebraicGeometry.dense_image_basicOpen_iff_exists_mulVec_surjective_jacobiMatrixAt` and
  `AlgebraicGeometry.dense_image_basicOpen_iff_exists_open_mulVec_surjective_jacobiMatrixAt`:
  over characteristic-`0` fields, two-way equivalence between Zariski density of `P(D(h))` and
  existence of a point (or nonempty Zariski-open subset) in `D(h)` with surjective Jacobian.
## References

* D. Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992, doi:10.1007/978-1-4757-2189-8.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer, 1975,
  doi:10.1007/978-1-4684-9443-3.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
* I. R. Shafarevich, *Basic Algebraic Geometry 1: Varieties in Projective Space*, Springer, 1994,
  doi:10.1007/978-3-642-57908-0.
-/

public section

open Set

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Zariski openness of the full-rank Jacobian locus -/

section FullRankOpen

private lemma det_submatrix_jacobiMatrixAt_eq
    {K σ τ : Type*} [CommRing K] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ K) (v : σ → K) (cIdx : τ ↪ σ) :
    ((TauCeti.jacobiMatrixAt P v).submatrix id cIdx).det =
      MvPolynomial.aeval v
        (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det := by
  have hmat :
      (TauCeti.jacobiMatrixAt P v).submatrix id cIdx =
        (MvPolynomial.aeval v).toRingHom.mapMatrix
          (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)) := by
    ext i j
    simp [TauCeti.jacobiMatrixAt_apply]
  rw [hmat, ← RingHom.map_det]
  rfl

/-- Over any field `K`, a matrix `M : Matrix τ σ K` induces a surjective map `M.mulVec` if and
only if some maximal square column submatrix `M.submatrix id cIdx` has nonzero determinant. -/
theorem mulVec_surjective_iff_exists_det_submatrix_ne_zero
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (M : Matrix τ σ K) :
    M.mulVec.Surjective ↔ ∃ cIdx : τ ↪ σ, (M.submatrix id cIdx).det ≠ 0 := by
  rw [← Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hrank : M.rank = Fintype.card τ := Matrix.mulVec_surjective_iff_rank_eq_card.1 h
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    exact linearIndependent_iff_card_eq_finrank_span.2 hrank.symm
  · exact h.mulVec_surjective

/-- Over an arbitrary field `K`, the locus of points `v : σ → K` at which the Jacobian matrix
`TauCeti.jacobiMatrixAt P v` is surjective is open in `affineZariskiTopology K σ`. -/
theorem isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) :
    @IsOpen (σ → K) (affineZariskiTopology K σ)
      {v : σ → K | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective} := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have heq :
      {v : σ → K | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective} =
        ⋃ cIdx : τ ↪ σ, {v : σ → K |
          MvPolynomial.aeval v
            ((Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det) ≠ 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
      mulVec_surjective_iff_exists_det_submatrix_ne_zero,
      det_submatrix_jacobiMatrixAt_eq]
  rw [heq]
  exact isOpen_iUnion fun cIdx ↦ isOpen_affineZariski_basicOpen _

end FullRankOpen

/-! ### Characteristic-zero algebraic Jacobian criterion -/

section AlgebraicJacobianCriterion

/-- **Characteristic-zero algebraic Jacobian criterion.** Over a field `K` of characteristic `0`,
if `P : τ → MvPolynomial σ K` is algebraically independent over `K`, then some `|τ| × |τ|` minor
of the formal Jacobian matrix `(∂(P i)/∂X_j)` is nonzero in `MvPolynomial σ K`. -/
theorem exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ K) (hP : AlgebraicIndependent K P) :
    ∃ cIdx : τ ↪ σ,
      (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det ≠ 0 := by
  have hP' : AlgebraicIndependent K
      (fun i ↦ Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial σ K)) (P i)) :=
    hP.map' (f := (AlgEquiv.quotientBot K (MvPolynomial σ K)).symm.toAlgHom)
      (AlgEquiv.quotientBot K (MvPolynomial σ K)).symm.injective
  simpa only [Ideal.mem_bot] using
    MvPolynomial.exists_det_submatrix_jacobiMatrix_notMem_of_algebraicIndependent_mk ⊥ P hP'

end AlgebraicJacobianCriterion

/-! ### Two-way equivalence between dominance and generic surjective differential -/

section DominanceEquivalence

private lemma aeval_aeval_eq {K σ τ : Type*} [CommRing K]
    (P : τ → MvPolynomial σ K) (x : σ → K) (q : MvPolynomial τ K) :
    MvPolynomial.aeval x (MvPolynomial.aeval P q) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval x (P j)) q :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) P (MvPolynomial.aeval x)) q

/-- Over an algebraically closed field `K` (of characteristic zero), if `jacobiMatrixAt P v`
is surjective at some point `v` of a basic open `{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`),
then the image of this basic open under `P` contains a nonempty basic Zariski-open subset
`{y | MvPolynomial.aeval y g ≠ 0}` (`g ≠ 0`). -/
theorem exists_nonempty_isOpen_subset_image_of_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0)
    (hv : ∃ v ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (TauCeti.jacobiMatrixAt P v).mulVec.Surjective) :
    ∃ g : MvPolynomial τ K, g ≠ 0 ∧
      @IsOpen (τ → K) (affineZariskiTopology K τ) {y : τ → K | MvPolynomial.aeval y g ≠ 0} ∧
      {y : τ → K | MvPolynomial.aeval y g ≠ 0}.Nonempty ∧
      {y : τ → K | MvPolynomial.aeval y g ≠ 0} ⊆
        (fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0} := by
  obtain ⟨v, -, hvJ⟩ := hv
  have hAlg : AlgebraicIndependent K P :=
    MvPolynomial.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hvJ
  obtain ⟨g, hg0, hgsub⟩ := hAlg.exists_ne_zero_setOf_eval_ne_zero_subset_image_basicOpen hh
  refine ⟨g, hg0, isOpen_affineZariski_basicOpen g, nonempty_affineZariski_basicOpen hg0, ?_⟩
  simpa only [MvPolynomial.aeval_eq_eval] using hgsub

/-- Over an infinite field `K` (of characteristic zero), if `jacobiMatrixAt P v` is surjective
at some point `v` of a basic open `{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`), then the image of
that basic open under `P` is Zariski dense in `τ → K`. -/
theorem dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [Infinite K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0)
    (hv : ∃ v ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (TauCeti.jacobiMatrixAt P v).mulVec.Surjective) :
    @Dense (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) := by
  obtain ⟨v, -, hvJ⟩ := hv
  have hAlg : AlgebraicIndependent K P :=
    MvPolynomial.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hvJ
  rw [dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
  intro q hq
  rw [Ideal.mem_bot]
  have hmul : h * MvPolynomial.aeval P q = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero, eval_mul, ← MvPolynomial.aeval_eq_eval]
    by_cases hx : MvPolynomial.aeval x h = 0
    · rw [hx, zero_mul]
    · rw [aeval_aeval_eq, MvPolynomial.mem_vanishingIdeal_iff.1 hq _ ⟨x, hx, rfl⟩, mul_zero]
  have haeval0 : MvPolynomial.aeval P q = 0 := (mul_eq_zero.1 hmul).resolve_left hh
  exact hAlg.eq_zero_of_aeval_eq_zero q haeval0

/-- Over a field `K` of characteristic `0`, if the image of `{x | MvPolynomial.aeval x h ≠ 0}`
(`h ≠ 0`) under `P` is Zariski dense in `τ → K`, then there exists a nonempty Zariski-open
subset `V ⊆ {x | MvPolynomial.aeval x h ≠ 0}` on which `TauCeti.jacobiMatrixAt P v` is
surjective. -/
theorem exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0)
    (hdense : @Dense (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0})) :
    ∃ V : Set (σ → K),
      @IsOpen (σ → K) (affineZariskiTopology K σ) V ∧ V.Nonempty ∧
      V ⊆ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
      ∀ v ∈ V, (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hvan :
      MvPolynomial.vanishingIdeal K
          ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) =
        ⊥ :=
    dense_affineZariski_iff_vanishingIdeal_eq_bot.1 hdense
  have hAlg : AlgebraicIndependent K P := by
    rw [algebraicIndependent_iff]
    intro q hq
    rw [← Ideal.mem_bot, ← hvan, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, -, rfl⟩
    rw [← aeval_aeval_eq, hq, map_zero]
  obtain ⟨cIdx, hcIdx⟩ :=
    exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent P hAlg
  let detPoly : MvPolynomial σ K :=
    (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det
  have hprod_ne : h * detPoly ≠ 0 := mul_ne_zero hh hcIdx
  obtain ⟨v₀, hv₀⟩ := nonempty_affineZariski_basicOpen hprod_ne
  rw [Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff] at hv₀
  let V : Set (σ → K) :=
    {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∩
      {v : σ → K | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective}
  have hv₀_surj : (TauCeti.jacobiMatrixAt P v₀).mulVec.Surjective := by
    rw [mulVec_surjective_iff_exists_det_submatrix_ne_zero]
    exact ⟨cIdx, by rw [det_submatrix_jacobiMatrixAt_eq]; exact hv₀.2⟩
  refine ⟨V, (isOpen_affineZariski_basicOpen h).inter
      (isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt P),
    ⟨v₀, hv₀.1, hv₀_surj⟩, Set.inter_subset_left, fun v hv ↦ hv.2⟩

/-- Over a field `K` of characteristic `0`, Zariski density of the image of a basic open
`{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`) under `P` is equivalent to the existence of a point
`v` in that basic open where `TauCeti.jacobiMatrixAt P v` is surjective. -/
theorem dense_image_basicOpen_iff_exists_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @Dense (τ → K) (affineZariskiTopology K τ)
        ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) ↔
      ∃ v ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0},
        (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  refine ⟨fun hdense ↦ ?_, dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt P hh⟩
  obtain ⟨V, -, ⟨v, hv⟩, hVsub, hVsurj⟩ :=
    exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image P hh hdense
  exact ⟨v, hVsub hv, hVsurj v hv⟩

/-- Over a field `K` of characteristic `0`, Zariski density of the image of a basic open
`{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`) under `P` is equivalent to the existence of a
nonempty Zariski-open subset `V ⊆ {x | MvPolynomial.aeval x h ≠ 0}` on which
`TauCeti.jacobiMatrixAt P v` is surjective. -/
theorem dense_image_basicOpen_iff_exists_open_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @Dense (τ → K) (affineZariskiTopology K τ)
        ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) ↔
      ∃ V : Set (σ → K),
        @IsOpen (σ → K) (affineZariskiTopology K σ) V ∧ V.Nonempty ∧
        V ⊆ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
        ∀ v ∈ V, (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  refine ⟨exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image P hh, ?_⟩
  rintro ⟨V, -, ⟨v, hv⟩, hVsub, hVsurj⟩
  exact dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt P hh ⟨v, hVsub hv, hVsurj v hv⟩

end DominanceEquivalence

end AlgebraicGeometry
