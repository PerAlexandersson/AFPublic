/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.KrullDimension

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.PolynomialImageDim
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.Constructible.Basic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Zariski Continuity of Rational Maps, Constructible Density, and Fiber Dimension

This module develops classical affine Zariski continuity for regular rational maps, exact
topological Krull dimension of nonempty Zariski-open and dense constructible subsets, and the
theorem on dimension of fibers for polynomial maps on basic open subsets:

1. **Zariski continuity of rational maps and matrix inversion**: clearing denominators on zero loci
   shows that any rational map `x ↦ (P(x) / Q(x))` with nonvanishing denominators on `S` is
   continuous for the subspace Zariski topology; in particular, matrix inversion on `GL_n(K)` is
   Zariski continuous via Cramer's rule.
2. **Exact Zariski dimension of opens and density characterization**: over an infinite field `K`
   with `[Finite σ]`, every nonempty Zariski-open subset has dimension `Nat.card σ`, non-dense
   subsets have strictly smaller coordinate-ring and subspace dimension, and a Zariski-constructible
   subset has dimension `Nat.card σ` if and only if it is Zariski dense.
3. **Fiber dimension theorem for polynomial maps on basic open sets**: for a polynomial map
   `f(x) = (P_j(x))` on a nonempty basic open set `U = {x | h(x) ≠ 0}` (`h ≠ 0`), there exists a
   polynomial `g ∉ vanishingIdeal K (f '' U)` such that for every `y ∈ f '' U` with `g(y) ≠ 0`,
   `dim (f⁻¹(y) ∩ U) + dim (K[Y] / vanishingIdeal K (f '' U)) ≤ Nat.card σ`. Consequently, a
   uniform fiber dimension lower bound `c` yields `dim (image) + c ≤ Nat.card σ`.
Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/FiberDimension.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
witnesses removed, `omega` replaced by `lia`, and the open-dimension proof uses
a cover by translates to avoid the characteristic-zero Jacobian lower bound. No
characteristic-zero assumption is needed in this module. This supplies the fiber dimension layer
for the companion's §prelim and DW Theorem 2.19 (arXiv v2).

## Main declarations

* `AlgebraicGeometry.continuous_rationalMap_affineZariski`,
  `AlgebraicGeometry.continuous_matrixInv_affineZariski`: Zariski continuity of regular rational
  maps and matrix inversion.
* `AlgebraicGeometry.topologicalKrullDim_affineZariski_open_eq`,
  `AlgebraicGeometry.ringKrullDim_quotient_lt_of_not_dense`,
  `AlgebraicGeometry.topologicalKrullDim_lt_of_not_dense`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_lt_of_not_dense`,
  `AlgebraicGeometry.topologicalKrullDim_eq_natCard_iff_dense_of_isConstructible`: Zariski
  dimension of nonempty opens, non-density dimension drop, and constructible density
  characterization.
* `AlgebraicGeometry.exists_poly_notMem_vanishingIdeal_forall_topologicalKrullDim_fiber_le`,
  `AlgebraicGeometry.ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge`,
  `AlgebraicGeometry.topologicalKrullDim_image_poly_basicOpen_add_le_of_fiber_ge`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_image_poly_basicOpen_add_le_of_fiber_ge`:
  fiber dimension theorem and uniform fiber-bound corollaries.
-/

public section

open Set

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Zariski continuity of rational maps and matrix inversion -/

section RationalMaps

private noncomputable def clearDenomPoly {K σ τ : Type*} [Field K]
    (P Q : τ → MvPolynomial σ K) (q : MvPolynomial τ K) : MvPolynomial σ K :=
  ∑ d ∈ q.support,
    MvPolynomial.C (q.coeff d) *
      ∏ j ∈ q.vars, P j ^ d j * Q j ^ (q.totalDegree - d j)

private lemma aeval_clearDenomPoly {K σ τ : Type*} [Field K]
    (P Q : τ → MvPolynomial σ K) (q : MvPolynomial τ K) (x : σ → K)
    (hQ : ∀ j ∈ q.vars, MvPolynomial.aeval x (Q j) ≠ 0) :
    MvPolynomial.aeval x (clearDenomPoly P Q q) =
      (∏ j ∈ q.vars, MvPolynomial.aeval x (Q j) ^ q.totalDegree) *
        MvPolynomial.aeval
          (fun j ↦ MvPolynomial.aeval x (P j) / MvPolynomial.aeval x (Q j)) q := by
  classical
  have hle (d : τ →₀ ℕ) (hd : d ∈ q.support) (j : τ) : d j ≤ q.totalDegree := by
    have hdeg : d.sum (fun _ e ↦ e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun m ↦ m.sum fun _ e ↦ e) hd
    by_cases hj : j ∈ d.support
    · exact (Finset.single_le_sum (f := fun k ↦ d k) (fun _ _ ↦ Nat.zero_le _) hj).trans hdeg
    · simp [show d j = 0 by simpa [Finsupp.mem_support_iff] using hj]
  rw [clearDenomPoly, map_sum]
  have hterm (d : τ →₀ ℕ) (hd : d ∈ q.support) :
      MvPolynomial.aeval x (MvPolynomial.C (q.coeff d) *
        ∏ j ∈ q.vars, P j ^ d j * Q j ^ (q.totalDegree - d j)) =
        (∏ j ∈ q.vars, MvPolynomial.aeval x (Q j) ^ q.totalDegree) *
          (algebraMap K K (q.coeff d) *
            ∏ j ∈ q.vars, (MvPolynomial.aeval x (P j) / MvPolynomial.aeval x (Q j)) ^ d j) := by
    rw [map_mul, MvPolynomial.aeval_C, map_prod]
    have hprod : ∏ j ∈ q.vars, MvPolynomial.aeval x (P j ^ d j * Q j ^ (q.totalDegree - d j)) =
        (∏ j ∈ q.vars, MvPolynomial.aeval x (Q j) ^ q.totalDegree) *
          ∏ j ∈ q.vars, (MvPolynomial.aeval x (P j) / MvPolynomial.aeval x (Q j)) ^ d j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hQj : MvPolynomial.aeval x (Q j) ≠ 0 := hQ j hj
      have hdj : d j ≤ q.totalDegree := hle d hd j
      rw [map_mul, map_pow, map_pow, div_pow,
        mul_comm (MvPolynomial.aeval x (Q j) ^ q.totalDegree)]
      have hpow : MvPolynomial.aeval x (Q j) ^ q.totalDegree =
          MvPolynomial.aeval x (Q j) ^ d j *
            MvPolynomial.aeval x (Q j) ^ (q.totalDegree - d j) := by
        rw [← pow_add, Nat.add_sub_of_le hdj]
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hQj)]
    rw [hprod]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hq_eq : q = ∑ d ∈ q.support, MvPolynomial.C (q.coeff d) * ∏ j ∈ q.vars, X j ^ d j := by
    conv_lhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_subset
      (fun j hj ↦ by simp only [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hj⟩)
      (fun j _ hj ↦ by simp [show d j = 0 by simpa [Finsupp.mem_support_iff] using hj])
  conv_rhs => rw [hq_eq, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [map_mul, map_prod, map_pow]

/-- Any regular rational map `x ↦ (fun j ↦ aeval x (P j) / aeval x (Q j))` with nonvanishing
denominators on `S` is continuous from `{x // x ∈ S}` (with the Zariski subspace topology) to
`(τ → K, affineZariskiTopology K τ)`. -/
theorem continuous_rationalMap_affineZariski {K σ τ : Type*} [Field K]
    (P Q : τ → MvPolynomial σ K) {S : Set (σ → K)}
    (hQ : ∀ x ∈ S, ∀ j, MvPolynomial.aeval x (Q j) ≠ 0) :
    @Continuous {x // x ∈ S} (τ → K)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (affineZariskiTopology K τ)
      (fun x j ↦ MvPolynomial.aeval x.1 (P j) / MvPolynomial.aeval x.1 (Q j)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ
  let J : Ideal (MvPolynomial σ K) :=
    Ideal.span (clearDenomPoly P Q '' (I : Set (MvPolynomial τ K)))
  refine isClosed_induced_iff.2
    ⟨MvPolynomial.zeroLocus K J, isClosed_affineZariski_zeroLocus J, ?_⟩
  ext x
  simp only [Set.mem_preimage, J, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq,
    MvPolynomial.mem_zeroLocus_iff, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun q _ ↦ ?_
  have hpref : (∏ j ∈ q.vars, MvPolynomial.aeval x.1 (Q j) ^ q.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hQ x.1 x.2 j)
  rw [aeval_clearDenomPoly P Q q x.1 (fun j _ ↦ hQ x.1 x.2 j), mul_eq_zero, or_iff_right hpref]

/-- Matrix inversion `A ↦ A⁻¹` on the Zariski-open locus `GL_n(K) = {A | det A ≠ 0}` is
continuous for the classical affine Zariski topology on `(Fin n × Fin n) → K`. -/
theorem continuous_matrixInv_affineZariski {K : Type*} [Field K] {n : ℕ} :
    @Continuous
      {A : Fin n × Fin n → K // (Matrix.of fun i j ↦ A (i, j)).det ≠ 0}
      (Fin n × Fin n → K)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n × Fin n)))
      (affineZariskiTopology K (Fin n × Fin n))
      (fun A p ↦ (Matrix.of fun i j ↦ A.1 (i, j))⁻¹ p.1 p.2) := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let P : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun p ↦ M.adjugate p.1 p.2
  let Q : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun _ ↦ M.det
  have hmap (A : Fin n × Fin n → K) :
      (MvPolynomial.aeval A).toRingHom.mapMatrix M = Matrix.of fun i j ↦ A (i, j) := by
    ext i j
    simp [M]
  have hQ : ∀ A ∈ {A : Fin n × Fin n → K | (Matrix.of fun i j ↦ A (i, j)).det ≠ 0},
      ∀ p : Fin n × Fin n, MvPolynomial.aeval A (Q p) ≠ 0 := by
    intro A hA _
    have hdet : MvPolynomial.aeval A M.det = (Matrix.of fun i j ↦ A (i, j)).det := by
      change (MvPolynomial.aeval A).toRingHom M.det = _
      rw [RingHom.map_det, hmap A]
    simpa [Q, hdet] using hA
  have hfun :
      (fun A : {A : Fin n × Fin n → K // (Matrix.of fun i j ↦ A (i, j)).det ≠ 0} ↦
          fun p : Fin n × Fin n ↦ (Matrix.of fun i j ↦ A.1 (i, j))⁻¹ p.1 p.2) =
        (fun A p ↦ MvPolynomial.aeval A.1 (P p) / MvPolynomial.aeval A.1 (Q p)) := by
    funext A p
    have hinv : (Matrix.of fun i j ↦ A.1 (i, j))⁻¹ =
        ((Matrix.of fun i j ↦ A.1 (i, j)).det)⁻¹ •
          (Matrix.of fun i j ↦ A.1 (i, j)).adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hadj : MvPolynomial.aeval A.1 (P p) =
        (Matrix.of fun i j ↦ A.1 (i, j)).adjugate p.1 p.2 := by
      change ((MvPolynomial.aeval A.1).toRingHom.mapMatrix M.adjugate) p.1 p.2 = _
      rw [RingHom.map_adjugate, hmap A.1]
    have hdet : MvPolynomial.aeval A.1 (Q p) = (Matrix.of fun i j ↦ A.1 (i, j)).det := by
      change (MvPolynomial.aeval A.1).toRingHom M.det = _
      rw [RingHom.map_det, hmap A.1]
    rw [hinv, Matrix.smul_apply, smul_eq_mul, hadj, hdet, div_eq_inv_mul]
  rw [hfun]
  exact continuous_rationalMap_affineZariski P Q hQ

end RationalMaps

/-! ### Exact Zariski dimension of nonempty opens and density characterization -/

section OpenAndDensity

/-- Over an infinite field `K` and finite coordinate index `σ`, every nonempty Zariski-open subset
`U ⊆ σ → K` has subspace topological Krull dimension equal to `Nat.card σ`. -/
theorem topologicalKrullDim_affineZariski_open_eq {K σ : Type*} [Field K] [Infinite K] [Finite σ]
    {U : Set (σ → K)} (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U)
    (hne : U.Nonempty) :
    @topologicalKrullDim {x // x ∈ U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      (Nat.card σ : WithBot ℕ∞) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine le_antisymm ?_ ?_
  · calc
      @topologicalKrullDim {x // x ∈ U} _
          ≤ @topologicalKrullDim (σ → K) (affineZariskiTopology K σ) :=
        Topology.IsInducing.subtypeVal.topologicalKrullDim_le
      _ = (Nat.card σ : WithBot ℕ∞) := topologicalKrullDim_affineZariski_eq
  · obtain ⟨v, hv⟩ := hne
    -- Translates of any nonempty open cover affine space and have the same dimension.
    let e (w : σ → K) : (σ → K) ≃ₜ (σ → K) :=
      { toFun := fun x ↦ x + w
        invFun := fun x ↦ x - w
        left_inv := fun x ↦ add_sub_cancel_right x w
        right_inv := fun x ↦ sub_add_cancel x w
        continuous_toFun := by
          convert continuous_affineZariski_poly (K := K)
            (fun i : σ ↦ MvPolynomial.X i + MvPolynomial.C (w i)) using 1
          ext x i
          simp
        continuous_invFun := by
          convert continuous_affineZariski_poly (K := K)
            (fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (w i)) using 1
          ext x i
          simp }
    let f (w : σ → K) : U → (σ → K) := fun x ↦ e w x.1
    have hf (w : σ → K) : Topology.IsOpenEmbedding (f w) :=
      (e w).isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal
    have hcover (x : σ → K) : ∃ w, x ∈ Set.range (f w) := by
      refine ⟨x - v, ⟨v, hv⟩, ?_⟩
      change v + (x - v) = x
      rw [add_comm, sub_add_cancel]
    have hdim := TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding f hf hcover
    have hdimU : topologicalKrullDim (σ → K) = topologicalKrullDim U := by
      simpa using hdim
    change (Nat.card σ : WithBot ℕ∞) ≤ topologicalKrullDim U
    rw [← hdimU, topologicalKrullDim_affineZariski_eq]

/-- Over an infinite field `K` and finite coordinate index `σ`, if `S ⊆ σ → K` is not Zariski
dense, then its coordinate ring `MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K S` has Krull
dimension strictly less than `Nat.card σ`. -/
theorem ringKrullDim_quotient_lt_of_not_dense {K σ : Type*} [Field K] [Infinite K] [Finite σ]
    {S : Set (σ → K)} (hS : ¬ @Dense (σ → K) (affineZariskiTopology K σ) S) :
    ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K S) <
      (Nat.card σ : WithBot ℕ∞) := by
  let I := MvPolynomial.vanishingIdeal K S
  have hI_ne : I ≠ ⊥ := by
    exact fun hbot ↦ hS (dense_affineZariski_iff_vanishingIdeal_eq_bot.2 hbot)
  obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
  have hle := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hp0)
    ((Ideal.Quotient.eq_zero_iff_mem).2 hpI)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hle
  change ringKrullDim (MvPolynomial σ K ⧸ I) < (Nat.card σ : WithBot ℕ∞)
  rcases eq_or_ne (ringKrullDim (MvPolynomial σ K ⧸ I)) ⊥ with hbot | hnbot
  · simp_all
  · lift ringKrullDim (MvPolynomial σ K ⧸ I) to ℕ∞ using hnbot with k
    cases k with
    | top =>
      have hle' : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 ≤ (Nat.card σ : WithBot ℕ∞) := hle
      exact absurd (WithBot.coe_le_coe.1 hle') (by simp)
    | coe k =>
      have h' : ((k + 1 : ℕ) : ℕ∞) ≤ ((Nat.card σ : ℕ) : ℕ∞) := by
        simpa using WithBot.coe_le_coe.mp hle
      have hk : k + 1 ≤ Nat.card σ := Nat.cast_le.mp h'
      exact_mod_cast (by lia : k < Nat.card σ)

/-- Over an infinite field `K` and finite coordinate index `σ`, any subset `S ⊆ σ → K` that is
not Zariski dense has subspace topological Krull dimension strictly less than `Nat.card σ`. -/
theorem topologicalKrullDim_lt_of_not_dense {K σ : Type*} [Field K] [Infinite K] [Finite σ]
    {S : Set (σ → K)} (hS : ¬ @Dense (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) <
      (Nat.card σ : WithBot ℕ∞) :=
  (topologicalKrullDim_subspace_le_ringKrullDim_quotient S).trans_lt
    (ringKrullDim_quotient_lt_of_not_dense hS)

/-- Over an infinite field `K` and finite coordinate index `σ`, if `S ⊆ σ → K` is not Zariski
dense, then its Zariski closure has subspace topological Krull dimension strictly less than
`Nat.card σ`. -/
theorem topologicalKrullDim_zariskiClosure_lt_of_not_dense {K σ : Type*} [Field K] [Infinite K]
    [Finite σ] {S : Set (σ → K)} (hS : ¬ @Dense (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) <
      (Nat.card σ : WithBot ℕ∞) := by
  refine (topologicalKrullDim_subspace_le_ringKrullDim_quotient _).trans_lt ?_
  rw [MvPolynomial.vanishingIdeal_zariskiClosure]
  exact ringKrullDim_quotient_lt_of_not_dense hS

/-- Over an infinite field `K` and finite coordinate index `σ`, a Zariski-constructible subset
`S ⊆ σ → K` has subspace topological Krull dimension `Nat.card σ` if and only if `S` is Zariski
dense in `σ → K`. -/
theorem topologicalKrullDim_eq_natCard_iff_dense_of_isConstructible {K σ : Type*} [Field K]
    [Infinite K] [Finite σ] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
        (Nat.card σ : WithBot ℕ∞) ↔
      @Dense (σ → K) (affineZariskiTopology K σ) S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine ⟨fun hdim ↦ ?_, fun hdense ↦ ?_⟩
  · by_contra hndense
    exact (ne_of_lt (topologicalKrullDim_lt_of_not_dense hndense)) hdim
  · have hdense_int : Dense (interior S) := Topology.IsConstructible.dense_interior hS hdense
    have hne_int : (interior S).Nonempty := by
      simpa using hdense_int.inter_open_nonempty Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩
    refine le_antisymm ?_ ?_
    · calc
        @topologicalKrullDim {x // x ∈ S} _
            ≤ @topologicalKrullDim (σ → K) (affineZariskiTopology K σ) :=
          Topology.IsInducing.subtypeVal.topologicalKrullDim_le
        _ = (Nat.card σ : WithBot ℕ∞) := topologicalKrullDim_affineZariski_eq
    · calc
        (Nat.card σ : WithBot ℕ∞)
            = @topologicalKrullDim {x // x ∈ interior S} _ :=
          (topologicalKrullDim_affineZariski_open_eq isOpen_interior hne_int).symm
        _ ≤ @topologicalKrullDim {x // x ∈ S} _ :=
          topologicalKrullDim_subspace_mono interior_subset

end OpenAndDensity

/-! ### Fiber dimension theorem for polynomial maps on basic open sets -/

section FiberDimension

private lemma aeval_aeval_eq {K σ τ : Type*} [Field K] (P : τ → MvPolynomial σ K) (x : σ → K)
    (q : MvPolynomial τ K) : MvPolynomial.aeval x (MvPolynomial.aeval P q) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval x (P j)) q :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) P (MvPolynomial.aeval x)) q

private lemma exists_mvPolynomial_away_lift_of_dvd {A K_A : Type*} [CommRing A] [IsDomain A]
    [Field K_A] [Algebra A K_A] [IsFractionRing A K_A] {s₀ : A} (hs₀ : s₀ ∈ nonZeroDivisors A)
    {d : ℕ} (ιA : Localization.Away s₀ →+* K_A)
    (hιA_comp : ιA.comp (algebraMap A (Localization.Away s₀)) = algebraMap A K_A)
    (f : MvPolynomial (Fin d) K_A)
    (hf : ∀ μ ∈ f.support, (IsLocalization.sec (nonZeroDivisors A) (f.coeff μ)).2.1 ∣ s₀) :
    ∃ f₀ : MvPolynomial (Fin d) (Localization.Away s₀), MvPolynomial.map ιA f₀ = f := by
  classical
  have hlifts₀ {z : K_A} (hdvd : (IsLocalization.sec (nonZeroDivisors A) z).2.1 ∣ s₀) :
      ∃ r : Localization.Away s₀, ιA r = z := by
    let sec := IsLocalization.sec (nonZeroDivisors A) z
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨algebraMap A (Localization.Away s₀) (sec.1 * c) *
        IsLocalization.Away.invSelf s₀, ?_⟩
    apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs₀)
    have hinv : ιA (IsLocalization.Away.invSelf s₀) * algebraMap A K_A s₀ = 1 := by
      have hmul := congrArg ιA (IsLocalization.Away.mul_invSelf s₀)
      rw [map_mul, ← RingHom.comp_apply, hιA_comp, map_one] at hmul
      rwa [mul_comm]
    have hs := IsLocalization.sec_spec (nonZeroDivisors A) z
    have hc' : algebraMap A K_A s₀ = algebraMap A K_A sec.2.1 * algebraMap A K_A c := by
      rw [← map_mul, ← hc]
    rw [map_mul, ← RingHom.comp_apply, hιA_comp, map_mul]
    linear_combination (algebraMap A K_A sec.1 * algebraMap A K_A c) * hinv -
      algebraMap A K_A c * hs - z * hc'
  have hcoeff : ∀ μ ∈ f.support, ∃ r : Localization.Away s₀, ιA r = f.coeff μ :=
    fun μ hμ ↦ hlifts₀ (hf μ hμ)
  refine ⟨∑ μ ∈ f.support, MvPolynomial.monomial μ
    (if hμ : μ ∈ f.support then Classical.choose (hcoeff μ hμ) else 0), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial]
  rw [Finset.sum_congr rfl fun μ hμ ↦ ?_, f.support_sum_monomial_coeff]
  split_ifs
  rw [Classical.choose_spec (hcoeff μ hμ)]

private lemma exists_monic_polynomial_away_lift {A K_A : Type*} [CommRing A] [IsDomain A]
    [Field K_A] [Algebra A K_A] [IsFractionRing A K_A] {s₀ : A} (hs₀ : s₀ ∈ nonZeroDivisors A)
    {d : ℕ} (ιA : Localization.Away s₀ →+* K_A) (hιA_inj : Function.Injective ιA)
    (hιA_comp : ιA.comp (algebraMap A (Localization.Away s₀)) = algebraMap A K_A)
    (p : Polynomial (MvPolynomial (Fin d) K_A)) (hp : p.Monic)
    (hden : ∀ k ∈ p.support, ∀ μ ∈ (p.coeff k).support,
      (IsLocalization.sec (nonZeroDivisors A) ((p.coeff k).coeff μ)).2.1 ∣ s₀) :
    ∃ q : Polynomial (MvPolynomial (Fin d) (Localization.Away s₀)),
      q.Monic ∧ q.map (MvPolynomial.map ιA) = p := by
  classical
  have hlift : ∀ k (hk : k ∈ p.support),
      ∃ c : MvPolynomial (Fin d) (Localization.Away s₀), MvPolynomial.map ιA c = p.coeff k :=
    fun k hk ↦ exists_mvPolynomial_away_lift_of_dvd hs₀ ιA hιA_comp (p.coeff k) (hden k hk)
  let q : Polynomial (MvPolynomial (Fin d) (Localization.Away s₀)) :=
    ∑ k ∈ p.support, Polynomial.monomial k
      (if hk : k ∈ p.support then Classical.choose (hlift k hk) else 0)
  have hmap : q.map (MvPolynomial.map ιA) = p := by
    simp only [q, Polynomial.map_sum, Polynomial.map_monomial]
    trans ∑ k ∈ p.support, Polynomial.C (p.coeff k) * Polynomial.X ^ k
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte, Classical.choose_spec (hlift k hk),
        Polynomial.C_mul_X_pow_eq_monomial]
    · exact p.as_sum_support_C_mul_X_pow.symm
  have hinj : Function.Injective (MvPolynomial.map ιA :
      MvPolynomial (Fin d) (Localization.Away s₀) →+* MvPolynomial (Fin d) K_A) :=
    MvPolynomial.map_injective _ hιA_inj
  have hdeg : q.natDegree = p.natDegree := by
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective hinj]
  have hmonic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hinj
    rw [map_one]
    have hcoeff_eq : MvPolynomial.map ιA (q.coeff p.natDegree) =
        (q.map (MvPolynomial.map ιA)).coeff p.natDegree := by
      simp
    rw [hcoeff_eq, hmap]
    exact hp.leadingCoeff
  exact ⟨q, hmonic, hmap⟩

private lemma exists_scaled_noether_norm {K A B : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] [Algebra A B] [IsScalarTower K A B] [FaithfulSMul A B]
    {ι : Type*} [Finite ι] (genB : ι → B) (hgenB : Algebra.adjoin K (Set.range genB) = ⊤)
    {n : ℕ} (htrB_toNat : (Algebra.trdeg K B).toNat = n) :
    let K_A := FractionRing A
    let B_η := Localization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
    ∃ (d : ℕ) (u : Fin d → B) (ψ' : MvPolynomial (Fin d) K_A →ₐ[K_A] B_η),
      ψ'.toRingHom.IsIntegral ∧
      (∀ i : Fin d, ψ' (MvPolynomial.X i) = algebraMap B B_η (u i)) ∧
      (d : WithBot ℕ∞) + ringKrullDim A = (n : WithBot ℕ∞) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let K_A := FractionRing A
  let M_B : Submonoid B := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  let B_η := Localization M_B
  have hAB_inj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hMB_nzd : M_B ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    exact nonZeroDivisors.ne_zero ha (hAB_inj (h0.trans (map_zero (algebraMap A B)).symm))
  have : IsDomain B_η := IsLocalization.isDomain_of_le_nonZeroDivisors B_η hMB_nzd
  have hBη_inj : Function.Injective (algebraMap B B_η) := IsLocalization.injective B_η hMB_nzd
  have : FaithfulSMul B B_η := (faithfulSMul_iff_algebraMap_injective B B_η).2 hBη_inj
  have hKA_Bη_inj : Function.Injective (algebraMap K_A B_η) :=
    localizationAlgebra_injective K_A B_η hAB_inj
  have : FaithfulSMul K_A B_η := (faithfulSMul_iff_algebraMap_injective K_A B_η).2 hKA_Bη_inj
  have : IsScalarTower K K_A B_η := by
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    rw [IsScalarTower.algebraMap_apply K B B_η,
      IsScalarTower.algebraMap_apply K A B c, ← IsScalarTower.algebraMap_apply A B B_η,
      IsScalarTower.algebraMap_apply A K_A B_η, ← IsScalarTower.algebraMap_apply K A K_A]
  have hb_mem (b : B) : algebraMap B B_η b ∈
      Algebra.adjoin K_A (Set.range fun i : ι ↦ algebraMap B B_η (genB i)) := by
    have hb0 : b ∈ Algebra.adjoin K (Set.range genB) := by
      simp_all
    induction hb0 using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply K B B_η, IsScalarTower.algebraMap_apply K K_A B_η]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  have hBη_adjoin :
      Algebra.adjoin K_A (Set.range fun i : ι ↦ algebraMap B B_η (genB i)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨b, m⟩, hz⟩ := IsLocalization.surj M_B z
    obtain ⟨a, ha, ham⟩ := m.2
    have hmk :
        z = algebraMap K_A B_η (IsLocalization.mk' K_A 1 ⟨a, ha⟩) * algebraMap B B_η b := by
      apply (IsLocalization.map_units B_η m).mul_right_cancel
      have hm_eq : (m : B) = algebraMap A B a := ham.symm
      have hspec : algebraMap K_A B_η (IsLocalization.mk' K_A 1 ⟨a, ha⟩) *
          algebraMap B B_η (algebraMap A B a) = 1 := by
        have h1 : algebraMap A K_A a * IsLocalization.mk' K_A (1 : A) ⟨a, ha⟩ = 1 := by
          simpa using IsLocalization.mk'_spec' K_A (1 : A) ⟨a, ha⟩
        rw [← IsScalarTower.algebraMap_apply A B B_η,
          IsScalarTower.algebraMap_apply A K_A B_η, ← map_mul, mul_comm, h1, map_one]
      rw [hz, hm_eq]
      linear_combination (-algebraMap B B_η b) * hspec
    rw [hmk]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hb_mem b)
  have : Algebra.FiniteType K_A B_η := by
    refine ⟨⟨Finset.univ.image (fun i : ι ↦ algebraMap B B_η (genB i)), ?_⟩⟩
    simpa using hBη_adjoin
  obtain ⟨d, ψ, hψ_inj, hψ_int⟩ := exists_integral_inj_algHom_of_fg K_A B_η
  have hd_eq : d = (Algebra.trdeg K_A B_η).toNat := by
    have h1 := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      (k := K_A) ψ.toRingHom hψ_inj hψ_int
    have h2 := TauCeti.ringKrullDim_eq_toNat_trdeg K_A B_η
    rw [h1, Nat.card_fin] at h2
    exact_mod_cast h2
  have htr_sum : (Algebra.trdeg K A).toNat + (Algebra.trdeg K_A B_η).toNat = n := by
    have htr_B : Algebra.trdeg K B = (n : Cardinal) := by
      have hlt : Algebra.trdeg K B < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
      rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt, htrB_toNat]
    have htr_BBη : Algebra.IsAlgebraic B B_η := IsLocalization.isAlgebraic B_η M_B
    have htr_Bη_eq := lift_trdeg_add_eq K B B_η
    rw [trdeg_eq_zero (R := B) (A := B_η), Cardinal.lift_zero, add_zero] at htr_Bη_eq
    have htr_Bη : Algebra.trdeg K B_η = (n : Cardinal) := by
      rw [← Cardinal.lift_inj.1 htr_Bη_eq, htr_B]
    have htr_AKA : Algebra.IsAlgebraic A K_A := IsLocalization.isAlgebraic K_A (nonZeroDivisors A)
    have htr_KA_eq := lift_trdeg_add_eq K A K_A
    rw [trdeg_eq_zero (R := A) (A := K_A), Cardinal.lift_zero, add_zero] at htr_KA_eq
    have htr_add := lift_trdeg_add_eq K K_A B_η
    rw [← Cardinal.lift_inj.1 htr_KA_eq, htr_Bη] at htr_add
    have hlt_A : Algebra.trdeg K A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
    have hlt_Bη : Algebra.trdeg K_A B_η < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt_A,
      ← Cardinal.cast_toNat_of_lt_aleph0 hlt_Bη] at htr_add
    simp only [Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_inj] at htr_add
    exact htr_add
  have hdim_sum : (d : WithBot ℕ∞) + ringKrullDim A = (n : WithBot ℕ∞) := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, hd_eq]
    exact_mod_cast (add_comm (Algebra.trdeg K A).toNat (Algebra.trdeg K_A B_η).toNat ▸ htr_sum)
  have hsurj_X : ∀ i : Fin d, ∃ (u : B) (a : nonZeroDivisors A),
      ψ (MvPolynomial.X i) * algebraMap B B_η (algebraMap A B a.1) = algebraMap B B_η u := by
    intro i
    obtain ⟨⟨u, m⟩, hua⟩ := IsLocalization.surj M_B (ψ (MvPolynomial.X i))
    obtain ⟨a, ha, ham⟩ := m.2
    exact ⟨u, ⟨a, ha⟩, by rw [ham]; exact hua⟩
  choose u a hua using hsurj_X
  let scaleHom : MvPolynomial (Fin d) K_A →ₐ[K_A] MvPolynomial (Fin d) K_A :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (algebraMap A K_A (a i).1) * MvPolynomial.X i)
  let invScaleHom : MvPolynomial (Fin d) K_A →ₐ[K_A] MvPolynomial (Fin d) K_A :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (algebraMap A K_A (a i).1)⁻¹ * MvPolynomial.X i)
  have ha_ne (i : Fin d) : algebraMap A K_A (a i).1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (a i).2
  have hcomp2 : scaleHom.comp invScaleHom = AlgHom.id K_A _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (ha_ne i), map_one, one_mul]
  have hscale_surj : Function.Surjective scaleHom :=
    Function.HasRightInverse.surjective ⟨invScaleHom, fun x ↦ DFunLike.congr_fun hcomp2 x⟩
  let ψ' : MvPolynomial (Fin d) K_A →ₐ[K_A] B_η := ψ.comp scaleHom
  have hψ'_int : ψ'.toRingHom.IsIntegral :=
    (RingHom.isIntegral_of_surjective _ hscale_surj).trans _ _ hψ_int
  have hψ'_X (i : Fin d) : ψ' (MvPolynomial.X i) = algebraMap B B_η (u i) := by
    dsimp only [ψ', scaleHom]
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply A K_A B_η,
      IsScalarTower.algebraMap_apply A B B_η, mul_comm]
    exact hua i
  exact ⟨d, u, ψ', hψ'_int, hψ'_X, hdim_sum⟩

private lemma injective_of_away {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] (s : R) [IsLocalization.Away s S] (j : S →+* T)
    (hj : Function.Injective (j.comp (algebraMap R S))) : Function.Injective j := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  obtain ⟨n, a, hxa⟩ := IsLocalization.Away.surj s x
  have ha : a = 0 := hj (by simp [← hxa, hx])
  rw [ha, map_zero] at hxa
  exact (IsLocalization.Away.algebraMap_pow_isUnit s n).mul_left_eq_zero.1 hxa

private lemma exists_away_integral_of_scaled {K A B : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [CommRing B] [IsDomain B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [FaithfulSMul A B] {ι : Type*} [Finite ι] (genB : ι → B)
    (hgenB : Algebra.adjoin K (Set.range genB) = ⊤) {d : ℕ} (u : Fin d → B)
    (ψ' : MvPolynomial (Fin d) (FractionRing A) →ₐ[FractionRing A]
      Localization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)))
    (hψ'_int : ψ'.toRingHom.IsIntegral)
    (hψ'_X : ∀ i : Fin d, ψ' (MvPolynomial.X i) =
      algebraMap B (Localization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))) (u i)) :
    ∃ (s₀ : A), s₀ ≠ 0 ∧
      ∃ θ : MvPolynomial (Fin d) (Localization.Away s₀) →+*
          Localization.Away (algebraMap A B s₀),
        θ.IsIntegral ∧
        ∀ a : A, θ (MvPolynomial.C (algebraMap A (Localization.Away s₀) a)) =
          algebraMap B (Localization.Away (algebraMap A B s₀)) (algebraMap A B a) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let K_A := FractionRing A
  let M_B : Submonoid B := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  let B_η := Localization M_B
  have hAB_inj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  have hMB_nzd : M_B ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    exact nonZeroDivisors.ne_zero ha (hAB_inj (h0.trans (map_zero (algebraMap A B)).symm))
  have hBη_inj : Function.Injective (algebraMap B B_η) := IsLocalization.injective B_η hMB_nzd
  have hpoly : ∀ i : ι, ∃ p : Polynomial (MvPolynomial (Fin d) K_A),
      p.Monic ∧ p.eval₂ ψ'.toRingHom (algebraMap B B_η (genB i)) = 0 :=
    fun i ↦ hψ'_int (algebraMap B B_η (genB i))
  choose Q₀ hQ₀_monic hQ₀_eval using hpoly
  let den (i : ι) (k : ℕ) (μ : Fin d →₀ ℕ) : nonZeroDivisors A :=
    (IsLocalization.sec (nonZeroDivisors A) (((Q₀ i).coeff k).coeff μ)).2
  let s₀Sub : nonZeroDivisors A :=
    ∏ i : ι, ∏ k ∈ (Q₀ i).support, ∏ μ ∈ ((Q₀ i).coeff k).support, den i k μ
  let s₀ : A := s₀Sub.1
  have hs₀_nzd : s₀ ∈ nonZeroDivisors A := s₀Sub.2
  have hs₀_ne : s₀ ≠ 0 := nonZeroDivisors.ne_zero hs₀_nzd
  have hdvd (i : ι) (k : ℕ) (hk : k ∈ (Q₀ i).support)
      (μ : Fin d →₀ ℕ) (hμ : μ ∈ ((Q₀ i).coeff k).support) :
      (den i k μ).1 ∣ s₀ := by
    have hdvd_sub : den i k μ ∣ s₀Sub := by
      refine dvd_trans (Finset.dvd_prod_of_mem (den i k) hμ) ?_
      refine dvd_trans
        (Finset.dvd_prod_of_mem (fun j ↦ ∏ μ ∈ ((Q₀ i).coeff j).support, den i j μ) hk) ?_
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := hdvd_sub
    exact ⟨c.1, congrArg Subtype.val hc⟩
  let A₀ := Localization.Away s₀
  let ιA : A₀ →+* K_A :=
    IsLocalization.Away.lift s₀ (IsLocalization.map_units K_A ⟨s₀, hs₀_nzd⟩)
  have hιA_comp : ιA.comp (algebraMap A A₀) = algebraMap A K_A :=
    IsLocalization.Away.lift_comp _ _
  have hιA_inj : Function.Injective ιA :=
    injective_of_away s₀ ιA (hιA_comp ▸ IsFractionRing.injective A K_A)
  have hQ₁ : ∀ i : ι, ∃ q : Polynomial (MvPolynomial (Fin d) A₀),
      q.Monic ∧ q.map (MvPolynomial.map ιA) = Q₀ i := fun i ↦
    exists_monic_polynomial_away_lift hs₀_nzd ιA hιA_inj hιA_comp (Q₀ i) (hQ₀_monic i)
      (fun k hk μ hμ ↦ hdvd i k hk μ hμ)
  choose Q₁ hQ₁_monic hQ₁_map using hQ₁
  let B₁ := Localization.Away (algebraMap A B s₀)
  let θ₀ : A₀ →+* B₁ := IsLocalization.Away.map A₀ B₁ (algebraMap A B) s₀
  let θ : MvPolynomial (Fin d) A₀ →+* B₁ :=
    MvPolynomial.eval₂Hom θ₀ (fun i ↦ algebraMap B B₁ (u i))
  let jB : B₁ →+* B_η :=
    IsLocalization.Away.lift (algebraMap A B s₀)
      (IsLocalization.map_units B_η (⟨algebraMap A B s₀, ⟨s₀, hs₀_nzd, rfl⟩⟩ : M_B))
  have hjB_inj : Function.Injective jB :=
    injective_of_away (algebraMap A B s₀) jB
      (by simpa [jB] using hBη_inj)
  have hjB_θ₀ : jB.comp θ₀ = (algebraMap K_A B_η).comp ιA := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s₀)
    ext x
    simp only [RingHom.comp_apply, θ₀, IsLocalization.Away.map, IsLocalization.map_eq]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      ← IsScalarTower.algebraMap_apply A B B_η, IsScalarTower.algebraMap_apply A K_A B_η]
  have hjB_θ : jB.comp θ = ψ'.toRingHom.comp (MvPolynomial.map ιA) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, θ, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      change jB (θ₀ r) = ψ' (MvPolynomial.C (ιA r))
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact RingHom.congr_fun hjB_θ₀ r
    · intro i
      simp only [RingHom.comp_apply, θ, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ'_X i]
      exact IsLocalization.Away.lift_eq _ _ _
  have hθ_gen (i : ι) : θ.IsIntegralElem (algebraMap B B₁ (genB i)) := by
    refine ⟨Q₁ i, hQ₁_monic i, ?_⟩
    apply hjB_inj
    rw [map_zero, Polynomial.hom_eval₂, hjB_θ, IsLocalization.Away.lift_eq,
      ← Polynomial.eval₂_map, hQ₁_map i]
    exact hQ₀_eval i
  have hθ_compat (a' : A) :
      θ (MvPolynomial.C (algebraMap A A₀ a')) = algebraMap B B₁ (algebraMap A B a') := by
    dsimp only [θ]
    rw [MvPolynomial.eval₂Hom_C]
    dsimp only [θ₀, IsLocalization.Away.map]
    rw [IsLocalization.map_eq]
  have hθ_int : θ.IsIntegral := by
    let _ : Algebra (MvPolynomial (Fin d) A₀) B₁ := θ.toAlgebra
    have hinv_int : IsIntegral (MvPolynomial (Fin d) A₀)
        (IsLocalization.Away.invSelf (S := B₁) (algebraMap A B s₀)) := by
      have heq : θ (MvPolynomial.C (IsLocalization.Away.invSelf (S := A₀) s₀)) =
          IsLocalization.Away.invSelf (S := B₁) (algebraMap A B s₀) := by
        apply (IsLocalization.Away.algebraMap_isUnit (algebraMap A B s₀)).mul_left_cancel
        rw [IsLocalization.Away.mul_invSelf]
        rw [← hθ_compat s₀, ← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
      rw [← heq]
      exact isIntegral_algebraMap
    have hb_int (x : B) : IsIntegral (MvPolynomial (Fin d) A₀) (algebraMap B B₁ x) := by
      have hx0 : x ∈ Algebra.adjoin K (Set.range genB) := by
        simp_all
      induction hx0 using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hθ_gen i
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply K A B c, ← hθ_compat]
        exact isIntegral_algebraMap
      | add y z _ _ hy hz => rw [map_add]; exact hy.add hz
      | mul y z _ _ hy hz => rw [map_mul]; exact hy.mul hz
    intro z
    change IsIntegral (MvPolynomial (Fin d) A₀) z
    obtain ⟨n, b, hzb⟩ := IsLocalization.Away.surj (algebraMap A B s₀) z
    have hz_eq : z =
        algebraMap B B₁ b * IsLocalization.Away.invSelf (algebraMap A B s₀) ^ n := by
      rw [← hzb, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [hz_eq]
    exact (hb_int b).mul (hinv_int.pow n)
  exact ⟨s₀, hs₀_ne, θ, hθ_int, hθ_compat⟩

private lemma exists_integral_away_model {K σ τ : Type*} [Field K] [Infinite K] [Finite σ]
    [Finite τ] (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) :
    let I := MvPolynomial.vanishingIdeal K
      ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
        {x : σ → K | MvPolynomial.aeval x h ≠ 0})
    let A := MvPolynomial τ K ⧸ I
    let B := Localization.Away h
    ∃ (φ : A →ₐ[K] B),
      (∀ q : MvPolynomial τ K,
        φ (Ideal.Quotient.mk I q) = algebraMap (MvPolynomial σ K) B (MvPolynomial.aeval P q)) ∧
      ∃ (d : ℕ) (s₀ : A), s₀ ≠ 0 ∧ (d : WithBot ℕ∞) + ringKrullDim A = (Nat.card σ : WithBot ℕ∞) ∧
        ∃ θ : MvPolynomial (Fin d) (Localization.Away s₀) →+* Localization.Away (φ s₀),
          θ.IsIntegral ∧
            ∀ a : A, θ (MvPolynomial.C (algebraMap A (Localization.Away s₀) a)) =
              algebraMap B (Localization.Away (φ s₀)) (φ a) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let U : Set (σ → K) := {x : σ → K | MvPolynomial.aeval x h ≠ 0}
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  let I : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K (f '' U)
  have hU_open : IsOpen U := isOpen_affineZariski_basicOpen h
  have hU_ne : U.Nonempty := by
    by_contra hne
    refine hh (MvPolynomial.funext fun x ↦ ?_)
    by_contra hx
    exact hne ⟨x, by simpa [U] using hx⟩
  have hU_irr : IsIrreducible U := isIrreducible_affineZariski_open_nonempty hU_open hU_ne
  have hU_van : MvPolynomial.vanishingIdeal K U = ⊥ := by
    have : PreirreducibleSpace (σ → K) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
    exact dense_affineZariski_iff_vanishingIdeal_eq_bot.1 (hU_open.dense hU_ne)
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducible_affineZariski_image_poly P hU_irr)
  let A := MvPolynomial τ K ⧸ I
  have : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  let B := Localization.Away h
  have hh_nzd : h ∈ nonZeroDivisors (MvPolynomial σ K) := mem_nonZeroDivisors_of_ne_zero hh
  have hpow_nzd : Submonoid.powers h ≤ nonZeroDivisors (MvPolynomial σ K) :=
    Submonoid.powers_le.2 hh_nzd
  have : IsDomain B := IsLocalization.isDomain_localization hpow_nzd
  have hB_inj : Function.Injective (algebraMap (MvPolynomial σ K) B) :=
    IsLocalization.injective B hpow_nzd
  let genB : Option σ → B := fun o ↦ match o with
    | none => IsLocalization.Away.invSelf h
    | some s => algebraMap (MvPolynomial σ K) B (MvPolynomial.X s)
  have hgenB : Algebra.adjoin K (Set.range genB) = ⊤ := by
    have hp_mem (q : MvPolynomial σ K) :
        algebraMap (MvPolynomial σ K) B q ∈ Algebra.adjoin K (Set.range genB) := by
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (MvPolynomial σ K) B]
        exact Subalgebra.algebraMap_mem _ c
      | add p q hp hq =>
        rw [map_add]
        exact Subalgebra.add_mem _ hp hq
      | mul_X p s hp =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨some s, rfl⟩)
    rw [eq_top_iff]
    intro b _
    obtain ⟨n, p, hnp⟩ := IsLocalization.Away.surj h b
    have hb_eq : b = algebraMap (MvPolynomial σ K) B p * IsLocalization.Away.invSelf h ^ n := by
      rw [← hnp, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [hb_eq]
    have hinv_mem : IsLocalization.Away.invSelf h ^ n ∈ Algebra.adjoin K (Set.range genB) :=
      Subalgebra.pow_mem (Algebra.adjoin K (Set.range genB))
        (Algebra.subset_adjoin ⟨none, rfl⟩) n
    exact Subalgebra.mul_mem _ (hp_mem p) hinv_mem
  have : Algebra.FiniteType K B := by
    refine ⟨⟨Finset.univ.image genB, ?_⟩⟩
    simpa using hgenB
  let loc : MvPolynomial σ K →ₐ[K] B := IsScalarTower.toAlgHom K (MvPolynomial σ K) B
  let φ₀ : MvPolynomial τ K →ₐ[K] B := loc.comp (MvPolynomial.aeval P)
  have hφ₀_ker (q : MvPolynomial τ K) : φ₀ q = 0 ↔ q ∈ I := by
    change algebraMap (MvPolynomial σ K) B (MvPolynomial.aeval P q) = 0 ↔ q ∈ I
    rw [map_eq_zero_iff _ hB_inj, ← Ideal.mem_bot, ← hU_van, MvPolynomial.mem_vanishingIdeal_iff]
    simp only [I, MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ ↦ ?_
    rw [aeval_aeval_eq]
  let φ : A →ₐ[K] B := Ideal.Quotient.liftₐ I φ₀ fun q hq ↦ (hφ₀_ker q).2 hq
  have hφ_mk (q : MvPolynomial τ K) :
      φ (Ideal.Quotient.mk I q) = algebraMap (MvPolynomial σ K) B (MvPolynomial.aeval P q) := by
    change φ₀ q = _
    rfl
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change φ (Ideal.Quotient.mk I q) = 0 at ha
    rw [Ideal.Quotient.liftₐ_apply] at ha
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hφ₀_ker q).1 ha)
  have htrB_toNat : (Algebra.trdeg K B).toNat = Nat.card σ := by
    have h1 := TauCeti.ringKrullDim_eq_toNat_trdeg K B
    have h2 := TauCeti.ringKrullDim_localization_away K hh B
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add] at h2
    rw [h2] at h1
    exact_mod_cast h1.symm
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hφ_inj
  obtain ⟨d, u, ψ', hψ'_int, hψ'_X, hdim_sum⟩ :=
    exists_scaled_noether_norm (A := A) (B := B) genB hgenB htrB_toNat
  obtain ⟨s₀, hs₀_ne, θ, hθ_int, hθ_compat⟩ :=
    exists_away_integral_of_scaled (A := A) (B := B) genB hgenB u ψ' hψ'_int hψ'_X
  exact ⟨φ, hφ_mk, d, s₀, hs₀_ne, hdim_sum, θ, hθ_int, hθ_compat⟩

private lemma ringKrullDim_quotient_le_of_baseChange_integral {K τ B B₁ : Type*}
    [Field K] [CommRing B] [Algebra K B] [CommRing B₁] [Algebra B B₁]
    {I : Ideal (MvPolynomial τ K)}
    {φ : MvPolynomial τ K ⧸ I →ₐ[K] B} {s₀ : MvPolynomial τ K ⧸ I} {d : ℕ}
    [IsLocalization.Away s₀ (Localization.Away s₀)]
    (θ : MvPolynomial (Fin d) (Localization.Away s₀) →+* B₁) (hθ_int : θ.IsIntegral)
    (hθ_compat : ∀ a, θ (MvPolynomial.C (algebraMap _ (Localization.Away s₀) a)) =
      algebraMap B B₁ (φ a))
    {y : τ → K} (hyI : ∀ q ∈ I, MvPolynomial.aeval y q = 0)
    (hyg : (Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI) s₀ ≠ 0) :
    let ev_y : MvPolynomial τ K ⧸ I →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
    let J_y : Ideal B₁ := (RingHom.ker ev_y.toRingHom).map ((algebraMap B B₁).comp φ.toRingHom)
    ringKrullDim (B₁ ⧸ J_y) ≤ (d : WithBot ℕ∞) := by
  classical
  let ev_y : MvPolynomial τ K ⧸ I →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
  let A₀ := Localization.Away s₀
  let ev_y₀ : A₀ →+* K := IsLocalization.Away.lift s₀ (isUnit_iff_ne_zero.2 hyg)
  have hev_surj : Function.Surjective ev_y₀ := fun c ↦
    ⟨algebraMap _ A₀ (algebraMap K _ c), by
      rw [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩
  let J_y : Ideal B₁ := (RingHom.ker ev_y.toRingHom).map ((algebraMap B B₁).comp φ.toRingHom)
  let q_y : B₁ →+* B₁ ⧸ J_y := Ideal.Quotient.mk J_y
  let π : MvPolynomial (Fin d) A₀ →+* MvPolynomial (Fin d) K := MvPolynomial.map ev_y₀
  have hπ_surj : Function.Surjective π := MvPolynomial.map_surjective _ hev_surj
  have hker : RingHom.ker π ≤ RingHom.ker (q_y.comp θ) := by
    intro r hr
    rw [RingHom.mem_ker] at hr ⊢
    have hcoeff (μ : Fin d →₀ ℕ) : q_y (θ (MvPolynomial.C (r.coeff μ))) = 0 := by
      have h0 : ev_y₀ (r.coeff μ) = 0 := by
        simpa [π, MvPolynomial.coeff_map] using
          congrArg (fun p : MvPolynomial (Fin d) K ↦ p.coeff μ) hr
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s₀ (r.coeff μ)
      have ha_ker : a ∈ RingHom.ker ev_y.toRingHom := by
        rw [RingHom.mem_ker]
        have hev := congrArg ev_y₀ ha
        rw [map_mul, map_pow, h0, zero_mul, IsLocalization.Away.lift_eq] at hev
        exact hev.symm
      have hreq : r.coeff μ = algebraMap _ A₀ a * IsLocalization.Away.invSelf s₀ ^ n := by
        rw [← ha, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      rw [hreq, map_mul, map_mul, map_mul, hθ_compat a]
      have hmem : algebraMap B B₁ (φ a) ∈ J_y := Ideal.mem_map_of_mem _ ha_ker
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, zero_mul]
    have hr_sum : r = ∑ μ ∈ r.support, MvPolynomial.C (r.coeff μ) * MvPolynomial.monomial μ 1 := by
      conv_lhs => rw [r.as_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    conv_lhs => rw [hr_sum, map_sum]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [map_mul]
    change q_y (θ (MvPolynomial.C (r.coeff μ))) * (q_y.comp θ) (MvPolynomial.monomial μ 1) = 0
    rw [hcoeff μ, zero_mul]
  let liftKer : (MvPolynomial (Fin d) A₀ ⧸ RingHom.ker π) →+* B₁ ⧸ J_y :=
    Ideal.Quotient.lift (RingHom.ker π) (q_y.comp θ) hker
  let θ_y : MvPolynomial (Fin d) K →+* B₁ ⧸ J_y :=
    liftKer.comp (RingHom.quotientKerEquivOfSurjective hπ_surj).symm.toRingHom
  have hθ_y_comp : θ_y.comp π = q_y.comp θ := by
    refine RingHom.ext fun r ↦ ?_
    simp only [RingHom.comp_apply, θ_y, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hsub : (RingHom.quotientKerEquivOfSurjective hπ_surj).symm (π r) =
        Ideal.Quotient.mk (RingHom.ker π) r := by
      simp_all
    rw [hsub]
    rfl
  have hθ_y_int : θ_y.IsIntegral := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, hp_monic, hp_eval⟩ := hθ_int w
    refine ⟨p.map π, hp_monic.map π, ?_⟩
    rw [Polynomial.eval₂_map, hθ_y_comp, ← Polynomial.hom_eval₂ p θ q_y, hp_eval, map_zero]
  let _ : Algebra (MvPolynomial (Fin d) K) (B₁ ⧸ J_y) := θ_y.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin d) K) (B₁ ⧸ J_y) := ⟨hθ_y_int⟩
  calc
    ringKrullDim (B₁ ⧸ J_y)
        ≤ ringKrullDim (MvPolynomial (Fin d) K) := TauCeti.ringKrullDim_le_of_isIntegral
    _ = (d : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]

private lemma fiber_topologicalKrullDim_le_ringKrullDim_quotient {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (h : MvPolynomial σ K) (g : MvPolynomial τ K)
    {I : Ideal (MvPolynomial τ K)} {B B₁ : Type*} [CommRing B] [Algebra K B] [CommRing B₁]
    [Algebra (MvPolynomial σ K) B] [Algebra B B₁]
    {y : τ → K} (hyI : ∀ q ∈ I, MvPolynomial.aeval y q = 0)
    (hyg : MvPolynomial.aeval y g ≠ 0)
    (φ : MvPolynomial τ K ⧸ I →ₐ[K] B)
    (hφ_mk : ∀ q : MvPolynomial τ K,
      φ (Ideal.Quotient.mk I q) = algebraMap (MvPolynomial σ K) B (MvPolynomial.aeval P q))
    {s₀ : MvPolynomial τ K ⧸ I} (hs₀ : Ideal.Quotient.mk I g = s₀)
    [IsLocalization.Away h B] [IsLocalization.Away (φ s₀) B₁] :
    let ev_y : MvPolynomial τ K ⧸ I →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
    let J_y : Ideal B₁ := (RingHom.ker ev_y.toRingHom).map ((algebraMap B B₁).comp φ.toRingHom)
    @topologicalKrullDim
        {x : σ → K // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
          (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) ≤
      ringKrullDim (B₁ ⧸ J_y) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let U : Set (σ → K) := {x : σ → K | MvPolynomial.aeval x h ≠ 0}
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  let F_y : Set (σ → K) := {x : σ → K | x ∈ U ∧ f x = y}
  let ev_y : MvPolynomial τ K ⧸ I →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
  let J_y : Ideal B₁ := (RingHom.ker ev_y.toRingHom).map ((algebraMap B B₁).comp φ.toRingHom)
  let ρB : MvPolynomial σ K →+* B := algebraMap (MvPolynomial σ K) B
  let ρ₁ : B →+* B₁ := algebraMap B B₁
  let q_y : B₁ →+* B₁ ⧸ J_y := Ideal.Quotient.mk J_y
  let ρ : MvPolynomial σ K →+* B₁ ⧸ J_y := q_y.comp (ρ₁.comp ρB)
  have hsub_cl (W : TopologicalSpace.IrreducibleCloseds F_y) :
      (W : Set F_y) =
        Subtype.val ⁻¹' MvPolynomial.zariskiClosure K (Subtype.val '' (W : Set F_y)) := by
    rw [← closure_affineZariski_eq_zariskiClosure,
      ← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, W.isClosed.closure_eq]
  have hirr_img (W : TopologicalSpace.IrreducibleCloseds F_y) :
      IsIrreducible (Subtype.val '' (W : Set F_y)) :=
    W.isIrreducible.image Subtype.val continuous_subtype_val.continuousOn
  have hQ_prime (W : TopologicalSpace.IrreducibleCloseds F_y) :
      (MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (hirr_img W)
  have hdisj_B (W : TopologicalSpace.IrreducibleCloseds F_y) :
      Disjoint (Submonoid.powers h : Set (MvPolynomial σ K))
        (MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))) := by
    rw [Set.disjoint_left]
    rintro p ⟨n, rfl⟩ hpW
    obtain ⟨_, ⟨x, hxW, rfl⟩⟩ := (hirr_img W).nonempty
    have hxU : x.1 ∈ U := x.2.1
    have hpow0 : MvPolynomial.aeval x.1 (h ^ n) = 0 := hpW x.1 ⟨x, hxW, rfl⟩
    rw [map_pow, pow_eq_zero_iff'] at hpow0
    exact hxU hpow0.1
  have hQ_B_prime (W : TopologicalSpace.IrreducibleCloseds F_y) :
      ((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).IsPrime := by
    have := hQ_prime W
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) B _ inferInstance
      (hdisj_B W)
  have hcomap_B (W : TopologicalSpace.IrreducibleCloseds F_y) :
      ((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).comap ρB =
        MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y)) := by
    have := hQ_prime W
    rw [← Ideal.under_def]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) B inferInstance
      (hdisj_B W)
  have hdisj_B₁ (W : TopologicalSpace.IrreducibleCloseds F_y) :
      Disjoint (Submonoid.powers (φ s₀) : Set B)
        ((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB) := by
    rw [Set.disjoint_left]
    rintro b ⟨n, rfl⟩ hbW
    have hb_pow : φ s₀ ∈
        ((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB) :=
      (hQ_B_prime W).mem_of_pow_mem n hbW
    have hg_mem : MvPolynomial.aeval P g ∈
        MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y)) := by
      rw [← hcomap_B W, Ideal.mem_comap]
      change ρB (MvPolynomial.aeval P g) ∈ _
      rw [← hφ_mk g, hs₀]
      exact hb_pow
    obtain ⟨_, ⟨x, hxW, rfl⟩⟩ := (hirr_img W).nonempty
    have heval := hg_mem x.1 ⟨x, hxW, rfl⟩
    rw [aeval_aeval_eq, show (fun j ↦ MvPolynomial.aeval x.1 (P j)) = y from x.2.2] at heval
    exact hyg heval
  have hQ_B₁_prime (W : TopologicalSpace.IrreducibleCloseds F_y) :
      (((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).map ρ₁).IsPrime := by
    have := hQ_B_prime W
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (φ s₀)) B₁ _
      inferInstance (hdisj_B₁ W)
  have hcomap_B₁ (W : TopologicalSpace.IrreducibleCloseds F_y) :
      (((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).map ρ₁).comap ρ₁ =
        (MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB := by
    have := hQ_B_prime W
    rw [← Ideal.under_def]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (φ s₀)) B₁ inferInstance
      (hdisj_B₁ W)
  have hJy_le (W : TopologicalSpace.IrreducibleCloseds F_y) :
      J_y ≤ ((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).map ρ₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.liftₐ_apply] at ha
    have hq_mem : MvPolynomial.aeval P q ∈
        MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y)) := by
      rintro z ⟨x, hxW, rfl⟩
      rw [aeval_aeval_eq, show (fun j ↦ MvPolynomial.aeval x.1 (P j)) = y from x.2.2]
      exact ha
    rw [Ideal.mem_comap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ_mk q]
    exact Ideal.mem_map_of_mem ρ₁ (Ideal.mem_map_of_mem ρB hq_mem)
  let emb : TopologicalSpace.IrreducibleCloseds F_y → (PrimeSpectrum (B₁ ⧸ J_y))ᵒᵈ := fun W ↦
    OrderDual.toDual
      ⟨(((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).map ρ₁).map q_y,
        have := hQ_B₁_prime W
        Ideal.isPrime_map_quotientMk_of_isPrime (hJy_le W)⟩
  have hemb : StrictMono emb := by
    intro W₁ W₂ hlt
    have hvan_le :
        MvPolynomial.vanishingIdeal K (Subtype.val '' (W₂ : Set F_y)) ≤
          MvPolynomial.vanishingIdeal K (Subtype.val '' (W₁ : Set F_y)) :=
      MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono hlt.le)
    refine lt_of_le_of_ne (Ideal.map_mono (Ideal.map_mono (Ideal.map_mono hvan_le)))
      fun heq ↦ hlt.ne ?_
    have hcomap (W : TopologicalSpace.IrreducibleCloseds F_y) :
        (((((MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y))).map ρB).map ρ₁).map
          q_y).comap q_y |>.comap ρ₁).comap ρB =
          MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set F_y)) := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (hJy_le W),
        hcomap_B₁ W, hcomap_B W]
    have hpre := congrArg
      (fun p : (PrimeSpectrum (B₁ ⧸ J_y))ᵒᵈ ↦
        ((p.ofDual.asIdeal.comap q_y).comap ρ₁).comap ρB) heq
    dsimp only [emb, OrderDual.ofDual_toDual] at hpre
    rw [hcomap W₂, hcomap W₁] at hpre
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [hsub_cl W₁, hsub_cl W₂, MvPolynomial.zariskiClosure_apply,
      MvPolynomial.zariskiClosure_apply, hpre]
  rw [topologicalKrullDim]
  calc
    Order.krullDim (TopologicalSpace.IrreducibleCloseds F_y)
        ≤ Order.krullDim (PrimeSpectrum (B₁ ⧸ J_y))ᵒᵈ :=
      Order.krullDim_le_of_strictMono emb hemb
    _ = Order.krullDim (PrimeSpectrum (B₁ ⧸ J_y)) := Order.krullDim_orderDual
    _ = ringKrullDim (B₁ ⧸ J_y) := rfl

/-- **Theorem on Dimension of Fibers for Polynomial Maps on Basic Opens**: given `[Finite σ]`,
`[Finite τ]`, `[Infinite K]`, a polynomial map `f(x) = (aeval x (P j))`, and `h ≠ 0`, there
exists `g ∉ MvPolynomial.vanishingIdeal K (f '' U)` (where `U = {x | aeval x h ≠ 0}`) such that
every nonempty fiber over `y ∈ f '' U` with `aeval y g ≠ 0` satisfies
`dim (f⁻¹(y) ∩ U) + ringKrullDim (K[Y] / vanishingIdeal K (f '' U)) ≤ Nat.card σ`. -/
theorem exists_poly_notMem_vanishingIdeal_forall_topologicalKrullDim_fiber_le
    {K σ τ : Type*} [Field K] [Infinite K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) :
    ∃ g : MvPolynomial τ K,
      g ∉ MvPolynomial.vanishingIdeal K
        ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
          {x : σ → K | MvPolynomial.aeval x h ≠ 0}) ∧
      ∀ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
          {x : σ → K | MvPolynomial.aeval x h ≠ 0},
        MvPolynomial.aeval y g ≠ 0 →
        @topologicalKrullDim
            {x : σ → K // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
              (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
            (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
          ringKrullDim (MvPolynomial τ K ⧸
            MvPolynomial.vanishingIdeal K
              ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
                {x : σ → K | MvPolynomial.aeval x h ≠ 0})) ≤
          (Nat.card σ : WithBot ℕ∞) := by
  let U : Set (σ → K) := {x : σ → K | MvPolynomial.aeval x h ≠ 0}
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  let I : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K (f '' U)
  obtain ⟨φ, hφ_mk, d, s₀, hs₀_ne, hdim_sum, θ, hθ_int, hθ_compat⟩ :=
    exists_integral_away_model P hh
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective s₀
  refine ⟨g, fun hgI ↦ hs₀_ne (hg ▸ (Ideal.Quotient.eq_zero_iff_mem).2 hgI), fun y hy hyg ↦ ?_⟩
  have hyI : ∀ q ∈ I, MvPolynomial.aeval y q = 0 := fun q hq ↦ hq y hy
  let ev_y : (MvPolynomial τ K ⧸ I) →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y) hyI
  have hev_s₀ : ev_y s₀ ≠ 0 := by
    rw [← hg]
    dsimp only [ev_y]
    rw [Ideal.Quotient.liftₐ_apply]
    exact hyg
  let J_y : Ideal (Localization.Away (φ s₀)) :=
    (RingHom.ker ev_y.toRingHom).map
      ((algebraMap (Localization.Away h) (Localization.Away (φ s₀))).comp φ.toRingHom)
  have hfiber_le := fiber_topologicalKrullDim_le_ringKrullDim_quotient
    (B₁ := Localization.Away (φ s₀)) P h g hyI hyg φ hφ_mk hg
  have hdim_le := ringKrullDim_quotient_le_of_baseChange_integral
    (B₁ := Localization.Away (φ s₀)) θ hθ_int hθ_compat hyI hev_s₀
  calc
    @topologicalKrullDim {x : σ → K // x ∈ U ∧ f x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
        ringKrullDim (MvPolynomial τ K ⧸ I)
        ≤ ringKrullDim (Localization.Away (φ s₀) ⧸ J_y) + ringKrullDim (MvPolynomial τ K ⧸ I) :=
      add_le_add_left hfiber_le _
    _ ≤ (d : WithBot ℕ∞) + ringKrullDim (MvPolynomial τ K ⧸ I) :=
      add_le_add_left hdim_le _
    _ = (Nat.card σ : WithBot ℕ∞) := hdim_sum

/-- If every nonempty fiber of `P` on `{x | aeval x h ≠ 0}` has topological Krull dimension at
least `c`, then the coordinate ring of the image has Krull dimension at most `Nat.card σ - c`
(stated additively as `dim + c ≤ Nat.card σ`). -/
theorem ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge
    {K σ τ : Type*} [Field K] [Infinite K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) {c : ℕ}
    (hc : ∀ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
        {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (c : WithBot ℕ∞) ≤
        @topologicalKrullDim
          {x : σ → K // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
            (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) :
    ringKrullDim (MvPolynomial τ K ⧸
      MvPolynomial.vanishingIdeal K
        ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
          {x : σ → K | MvPolynomial.aeval x h ≠ 0})) + (c : WithBot ℕ∞) ≤
      (Nat.card σ : WithBot ℕ∞) := by
  obtain ⟨g, hg_not, hle⟩ :=
    exists_poly_notMem_vanishingIdeal_forall_topologicalKrullDim_fiber_le P hh
  have hex : ∃ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
      {x : σ → K | MvPolynomial.aeval x h ≠ 0}, MvPolynomial.aeval y g ≠ 0 := by
    simp_all
  obtain ⟨y, hy, hyg⟩ := hex
  calc
    ringKrullDim _ + (c : WithBot ℕ∞)
        = (c : WithBot ℕ∞) + ringKrullDim _ := add_comm _ _
    _ ≤ @topologicalKrullDim
          {x : σ → K // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
            (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
        ringKrullDim _ := add_le_add_left (hc y hy) _
    _ ≤ (Nat.card σ : WithBot ℕ∞) := hle y hy hyg

/-- Topological Krull dimension version of
`ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge` for the image `f '' U`. -/
theorem topologicalKrullDim_image_poly_basicOpen_add_le_of_fiber_ge
    {K σ τ : Type*} [Field K] [Infinite K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) {c : ℕ}
    (hc : ∀ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
        {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (c : WithBot ℕ∞) ≤
        @topologicalKrullDim
          {x : σ → K // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
            (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) :
    @topologicalKrullDim
        {y // y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
          {x : σ → K | MvPolynomial.aeval x h ≠ 0}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) + (c : WithBot ℕ∞) ≤
      (Nat.card σ : WithBot ℕ∞) :=
  (add_le_add_left (topologicalKrullDim_subspace_le_ringKrullDim_quotient _) _).trans
    (ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge P hh hc)

/-- Topological Krull dimension version of
`ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge` for the Zariski closure
`MvPolynomial.zariskiClosure K (f '' U)`. -/
theorem topologicalKrullDim_zariskiClosure_image_poly_basicOpen_add_le_of_fiber_ge
    {K σ τ : Type*} [Field K] [Infinite K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) {c : ℕ}
    (hc : ∀ y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
        {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (c : WithBot ℕ∞) ≤
        @topologicalKrullDim
          {x : σ → K // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
            (fun x j ↦ MvPolynomial.aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K
          ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
            {x : σ → K | MvPolynomial.aeval x h ≠ 0})}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) + (c : WithBot ℕ∞) ≤
      (Nat.card σ : WithBot ℕ∞) := by
  have hle := add_le_add_left (topologicalKrullDim_subspace_le_ringKrullDim_quotient
    (MvPolynomial.zariskiClosure K ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
      {x : σ → K | MvPolynomial.aeval x h ≠ 0}))) (c : WithBot ℕ∞)
  rw [MvPolynomial.vanishingIdeal_zariskiClosure] at hle
  exact hle.trans (ringKrullDim_quotient_image_poly_basicOpen_add_le_of_fiber_ge P hh hc)

end FiberDimension

end AlgebraicGeometry
