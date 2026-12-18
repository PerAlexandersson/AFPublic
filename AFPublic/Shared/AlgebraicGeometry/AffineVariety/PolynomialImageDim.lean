/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import AFPublic.Shared.RingTheory.MvPolynomial.Generically

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.ClosedCover
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.GenericSequence
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit

/-!
# Topological Krull Dimension of Polynomial Images and Jacobian Lower Bounds

This module develops dimension upper and lower bounds for subsets and polynomial images in the
classical affine Zariski topology `AlgebraicGeometry.affineZariskiTopology K σ` over an arbitrary
ground field `K`:

1. **Topological Krull dimension of subspaces and finite closed covers**: monotonicity of
   `topologicalKrullDim` along subspace inclusions and a finite-closed-cover upper bound for
   arbitrary topological spaces.
2. **Coordinate-ring and polynomial-image upper bounds**: any subset `Z ⊆ τ → K` has subspace
   Zariski dimension at most the Krull dimension of its coordinate ring
   `MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K Z`. Consequently, the polynomial image
   `P(S)` of any Zariski-irreducible subset `S ⊆ σ → K` (and its Zariski closure) has dimension
   at most `Nat.card σ`, including over `Set.univ` and nonempty basic open sets `{x | h(x) ≠ 0}`
   over infinite fields.
3. **Exact Zariski dimension of affine space and non-density criterion**: over an infinite field `K`
   and finite coordinate index `σ`, `topologicalKrullDim (σ → K) = Nat.card σ`, and any subset
   whose Zariski closure has strictly smaller dimension is not Zariski dense.
4. **Jacobian minor lower bound**: any invertible `d × d` matrix over a field admits a column
   permutation making every leading `i × i` principal minor (`0 ≤ i ≤ d`) nonzero. Applying this
   to a `d × d` nonvanishing Jacobian minor of a polynomial map `P` at a point `v` of a
   Zariski-open set `U` yields a strict chain of Zariski-irreducible closed subsets of length `d`
   inside both `P(U)` and its Zariski closure, proving `(d : WithBot ℕ∞) ≤ topologicalKrullDim`.

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/PolynomialImageDim.lean`,
commit `73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
witnesses removed, `omega` replaced by `lia`, and `[CharZero K]` added to the Jacobian
lower bounds and their slice helper to use the AF characteristic-zero algebraic independence
criterion. Upper bounds retain their original generality. This supplies the affine dimension
layer for the companion's §prelim and DW Theorems 2.7 and 2.19 (arXiv v2).

## Main declarations

* `AlgebraicGeometry.topologicalKrullDim_subspace_mono`,
  `AlgebraicGeometry.topologicalKrullDim_iUnion_le`: subspace monotonicity and finite closed-cover
  upper bound for `topologicalKrullDim`.
* `AlgebraicGeometry.topologicalKrullDim_subspace_le_ringKrullDim_quotient`,
  `AlgebraicGeometry.ringKrullDim_quotient_vanishingIdeal_image_poly_le`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_image_poly_le`,
  `AlgebraicGeometry.topologicalKrullDim_image_poly_le`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_range_poly_le`,
  `AlgebraicGeometry.topologicalKrullDim_range_poly_le`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_image_poly_basicOpen_le`,
  `AlgebraicGeometry.topologicalKrullDim_image_poly_basicOpen_le`: coordinate-ring and
  polynomial-image upper bounds.
* `AlgebraicGeometry.isOpen_affineZariski_basicOpen`,
  `AlgebraicGeometry.topologicalKrullDim_affineZariski_eq`,
  `AlgebraicGeometry.not_dense_affineZariski_of_topologicalKrullDim_zariskiClosure_lt`: basic-open
  Zariski openness, exact affine dimension, and non-density criterion.
* `Matrix.exists_perm_forall_leading_det_ne_zero`,
  `AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero`,
  `AlgebraicGeometry.le_topologicalKrullDim_zariskiClosure_image_poly_of_det_submatrix_ne_zero`:
  column-permutation leading-minor theorem and Jacobian minor dimension lower bounds.
-/

public section

open Order Set TopologicalSpace Topology

/-! ### Leading-minor permutation lemma for invertible matrices -/

namespace Matrix

/-- Any invertible `d × d` matrix `A` over a field `K` admits a column permutation `π` such that
every leading `i × i` principal minor (`0 ≤ i ≤ d`) of `A.submatrix id π` is nonzero. -/
theorem exists_perm_forall_leading_det_ne_zero {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) K) (hA : A.det ≠ 0) :
    ∃ π : Equiv.Perm (Fin d), ∀ (i : ℕ) (hi : i ≤ d),
      ((A.submatrix id π).submatrix (Fin.castLE hi) (Fin.castLE hi)).det ≠ 0 := by
  induction d with
  | zero =>
    refine ⟨1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by lia
    simp
  | succ d ih =>
    have hsum : A.det = ∑ j : Fin (d + 1), (-1 : K) ^ ((Fin.last d : ℕ) + (j : ℕ)) *
        A (Fin.last d) j * (A.submatrix (Fin.last d).succAbove j.succAbove).det :=
      Matrix.det_succ_row A (Fin.last d)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d + 1),
        (A.submatrix (Fin.last d).succAbove j₀.succAbove).det ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA (hsum.trans (Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]))
    have hsucc : (Fin.last d).succAbove = Fin.castSucc := by
      simp_all
    rw [hsucc] at hj₀
    obtain ⟨π₀, hπ₀⟩ := ih (A.submatrix Fin.castSucc j₀.succAbove) hj₀
    let f : Fin (d + 1) → Fin (d + 1) := Fin.snoc (j₀.succAbove ∘ π₀) j₀
    have hf_inj : Function.Injective f := by
      intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b' =>
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at hab
          exact absurd hab.symm (Fin.succAbove_ne j₀ (π₀ b'))
      | cast a' =>
        induction b using Fin.lastCases with
        | last =>
          simp only [f, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at hab
          exact absurd hab (Fin.succAbove_ne j₀ (π₀ a'))
        | cast b' =>
          simp only [f, Fin.snoc_castSucc, Function.comp_apply] at hab
          exact congrArg Fin.castSucc (π₀.injective (Fin.succAbove_right_injective hab))
    let π : Equiv.Perm (Fin (d + 1)) :=
      Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hf_inj)
    refine ⟨π, fun i hi ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hcast : (Fin.castLE (le_refl (d + 1))) = id := by
        simp_all
      rw [hcast, submatrix_id_id, det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign <;> simp [hsign, hA]
    · have hid : i ≤ d := Nat.lt_succ_iff.1 hlt
      have hsub :
          (A.submatrix id π).submatrix (Fin.castLE hi) (Fin.castLE hi) =
            ((A.submatrix Fin.castSucc j₀.succAbove).submatrix id π₀).submatrix
              (Fin.castLE hid) (Fin.castLE hid) := by
        ext a b
        have hcast_a : Fin.castLE hi a = (Fin.castLE hid a).castSucc := by
          ext; rfl
        have hcast_b : Fin.castLE hi b = (Fin.castLE hid b).castSucc := by
          ext; rfl
        simp only [submatrix_apply, id_eq, hcast_a, hcast_b]
        congr 1
        dsimp only [π]
        rw [Equiv.ofBijective_apply]
        dsimp only [f]
        rw [Fin.snoc_castSucc]
        rfl
      rw [hsub]
      exact hπ₀ i hid

end Matrix

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Subspace Krull dimension monotonicity and finite closed covers -/

section TopologicalSubspace

/-- Topological Krull dimension is monotone under subspace inclusion. -/
theorem topologicalKrullDim_subspace_mono {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hST : S ⊆ T) :
    @topologicalKrullDim {x // x ∈ S} _ ≤ @topologicalKrullDim {x // x ∈ T} _ :=
  (IsEmbedding.inclusion hST).isInducing.topologicalKrullDim_le

/-- If `S` is covered by finitely many closed subsets `Z a`, then the topological Krull dimension
of `S` is at most the supremum of the topological Krull dimensions of the `Z a`. -/
theorem topologicalKrullDim_iUnion_le {X α : Type*} [TopologicalSpace X] [Finite α]
    {Z : α → Set X} (hZ : ∀ a, IsClosed (Z a)) {S : Set X} (hS : S ⊆ ⋃ a, Z a) :
    @topologicalKrullDim {x // x ∈ S} _ ≤ ⨆ a, @topologicalKrullDim {x // x ∈ Z a} _ := by
  refine (topologicalKrullDim_subspace_mono hS).trans ?_
  let U := {x : X // x ∈ ⋃ a, Z a}
  let W : α → Set U := fun a ↦ ((↑) : U → X) ⁻¹' Z a
  have hW_closed (a : α) : IsClosed (W a) := (hZ a).preimage continuous_subtype_val
  have hW_cover (y : U) : ∃ a, y ∈ W a := by
    simpa [W] using Set.mem_iUnion.1 y.2
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed W hW_closed hW_cover]
  refine iSup_le fun a ↦ le_iSup_of_le a ?_
  rw [IsEmbedding.subtypeVal.topologicalKrullDim_preimage (Z a)]
  exact topologicalKrullDim_subspace_mono Set.inter_subset_left

end TopologicalSubspace

/-! ### Basic opens, coordinate-ring bounds, and polynomial-image upper bounds -/

section PolynomialImageUpper

/-- Every principal nonvanishing locus `{x : σ → K | MvPolynomial.aeval x h ≠ 0}` is open in
`affineZariskiTopology K σ`. -/
theorem isOpen_affineZariski_basicOpen {K σ : Type*} [Field K] (h : MvPolynomial σ K) :
    @IsOpen (σ → K) (affineZariskiTopology K σ) {x : σ → K | MvPolynomial.aeval x h ≠ 0} := by
  rw [isOpen_affineZariski_iff]
  refine ⟨Ideal.span {h}, ?_⟩
  ext x
  simp [MvPolynomial.zeroLocus_span]

lemma nonempty_affineZariski_basicOpen {K σ : Type*} [Field K] [Infinite K]
    {h : MvPolynomial σ K} (hh : h ≠ 0) :
    {x : σ → K | MvPolynomial.aeval x h ≠ 0}.Nonempty := by
  obtain ⟨x, hx⟩ := MvPolynomial.Generically.exists_point ⟨h, hh, fun _ hx ↦ hx⟩
  exact ⟨x, by simpa only [Set.mem_ofPred_eq, MvPolynomial.aeval_eq_eval] using hx⟩

/-- Over an infinite field `K`, every nonempty basic open `{x : σ → K | MvPolynomial.aeval x h ≠ 0}`
(`h ≠ 0`) is Zariski irreducible. -/
private lemma isIrreducible_affineZariski_basicOpen {K σ : Type*} [Field K] [Infinite K]
    {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ)
      {x : σ → K | MvPolynomial.aeval x h ≠ 0} :=
  isIrreducible_affineZariski_open_nonempty (isOpen_affineZariski_basicOpen h)
    (nonempty_affineZariski_basicOpen hh)

/-- The Zariski subspace Krull dimension of any subset `Z ⊆ τ → K` is at most the Krull dimension
of its coordinate ring `MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K Z`. -/
theorem topologicalKrullDim_subspace_le_ringKrullDim_quotient {K τ : Type*} [Field K]
    (Z : Set (τ → K)) :
    @topologicalKrullDim {y // y ∈ Z}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K Z) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let I : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K Z
  have hsub_cl (W : IrreducibleCloseds {y // y ∈ Z}) :
      (W : Set {y // y ∈ Z}) =
        Subtype.val ⁻¹' MvPolynomial.zariskiClosure K (Subtype.val '' (W : Set {y // y ∈ Z})) := by
    rw [← closure_affineZariski_eq_zariskiClosure,
      ← IsInducing.subtypeVal.closure_eq_preimage_closure_image, W.isClosed.closure_eq]
  have hirr_img (W : IrreducibleCloseds {y // y ∈ Z}) :
      IsIrreducible (Subtype.val '' (W : Set {y // y ∈ Z})) :=
    W.isIrreducible.image Subtype.val continuous_subtype_val.continuousOn
  have hle (W : IrreducibleCloseds {y // y ∈ Z}) :
      I ≤ MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set {y // y ∈ Z})) :=
    MvPolynomial.vanishingIdeal_anti_mono (Subtype.coe_image_subset Z W)
  let emb : IrreducibleCloseds {y // y ∈ Z} → (PrimeSpectrum (MvPolynomial τ K ⧸ I))ᵒᵈ :=
    fun W ↦ OrderDual.toDual
      ⟨(MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set {y // y ∈ Z}))).map
          (Ideal.Quotient.mk I),
        have : (MvPolynomial.vanishingIdeal K (Subtype.val '' (W : Set {y // y ∈ Z}))).IsPrime :=
          isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (hirr_img W)
        Ideal.isPrime_map_quotientMk_of_isPrime (hle W)⟩
  have hemb : StrictMono emb := by
    intro W₁ W₂ hlt
    change ((MvPolynomial.vanishingIdeal K (Subtype.val '' (W₂ : Set {y // y ∈ Z}))).map
        (Ideal.Quotient.mk I) : Ideal (MvPolynomial τ K ⧸ I)) <
      (MvPolynomial.vanishingIdeal K (Subtype.val '' (W₁ : Set {y // y ∈ Z}))).map
        (Ideal.Quotient.mk I)
    have hvan_le :
        MvPolynomial.vanishingIdeal K (Subtype.val '' (W₂ : Set {y // y ∈ Z})) ≤
          MvPolynomial.vanishingIdeal K (Subtype.val '' (W₁ : Set {y // y ∈ Z})) :=
      MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono hlt.le)
    refine lt_of_le_of_ne (Ideal.map_mono hvan_le) fun heq ↦ hlt.ne ?_
    have hpre := congrArg (Ideal.comap (Ideal.Quotient.mk I)) heq
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (hle W₂), sup_eq_left.2 (hle W₁)] at hpre
    apply IrreducibleCloseds.ext
    rw [hsub_cl W₁, hsub_cl W₂, MvPolynomial.zariskiClosure_apply,
      MvPolynomial.zariskiClosure_apply, hpre]
  rw [topologicalKrullDim]
  calc
    Order.krullDim (IrreducibleCloseds {y // y ∈ Z})
        ≤ Order.krullDim (PrimeSpectrum (MvPolynomial τ K ⧸ I))ᵒᵈ :=
      Order.krullDim_le_of_strictMono emb hemb
    _ = Order.krullDim (PrimeSpectrum (MvPolynomial τ K ⧸ I)) := Order.krullDim_orderDual
    _ = ringKrullDim (MvPolynomial τ K ⧸ I) := rfl

private lemma aeval_aeval_eq {K σ τ : Type*} [CommRing K] (P : τ → MvPolynomial σ K)
    (x : σ → K) (q : MvPolynomial τ K) : MvPolynomial.aeval x (MvPolynomial.aeval P q) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval x (P j)) q :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) P (MvPolynomial.aeval x)) q

/-- For `[Finite σ] [Finite τ]`, a Zariski-irreducible subset `S ⊆ σ → K`, and a polynomial map
`P : τ → MvPolynomial σ K`, the coordinate ring of the image `P(S)` has Krull dimension at most
`Nat.card σ`. -/
theorem ringKrullDim_quotient_vanishingIdeal_image_poly_le {K σ τ : Type*} [Field K]
    [Finite σ] [Finite τ] {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S)
    (P : τ → MvPolynomial σ K) :
    ringKrullDim
        (MvPolynomial τ K ⧸
          MvPolynomial.vanishingIdeal K ((fun x j ↦ MvPolynomial.aeval x (P j)) '' S)) ≤
      (Nat.card σ : WithBot ℕ∞) := by
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  let I : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K (f '' S)
  let J : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K S
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducible_affineZariski_image_poly P hS)
  have hJ_prime : J.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hS
  let _ : IsDomain (MvPolynomial τ K ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let _ : IsDomain (MvPolynomial σ K ⧸ J) := (Ideal.Quotient.isDomain_iff_prime J).2 hJ_prime
  have hfg_A : Algebra.FiniteType K (MvPolynomial τ K ⧸ I) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have hfg_B : Algebra.FiniteType K (MvPolynomial σ K ⧸ J) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K J)
  let g : MvPolynomial τ K →ₐ[K] MvPolynomial σ K ⧸ J :=
    (Ideal.Quotient.mkₐ K J).comp (MvPolynomial.aeval P)
  have hg_ker (q : MvPolynomial τ K) : g q = 0 ↔ q ∈ I := by
    change Ideal.Quotient.mk J (MvPolynomial.aeval P q) = 0 ↔ q ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simp only [I, J, MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ ↦ ?_
    rw [aeval_aeval_eq]
  let ψ : (MvPolynomial τ K ⧸ I) →ₐ[K] (MvPolynomial σ K ⧸ J) :=
    Ideal.Quotient.liftₐ I g fun q hq ↦ (hg_ker q).2 hq
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change ψ (Ideal.Quotient.mk I q) = 0 at ha
    rw [Ideal.Quotient.liftₐ_apply] at ha
    exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hg_ker q).1 ha)
  have htrdeg :
      Cardinal.lift (Algebra.trdeg K (MvPolynomial τ K ⧸ I)) ≤
        Cardinal.lift (Algebra.trdeg K (MvPolynomial σ K ⧸ J)) :=
    lift_trdeg_le_of_injective ψ hψ_inj
  have htrdeg_fin :
      Cardinal.lift (Algebra.trdeg K (MvPolynomial σ K ⧸ J)) < Cardinal.aleph0 := by
    rw [Cardinal.lift_lt_aleph0]
    exact trdeg_lt_aleph0_of_finiteType (R := K) (S := MvPolynomial σ K ⧸ J)
  have hkrull_AB :
      ringKrullDim (MvPolynomial τ K ⧸ I) ≤ ringKrullDim (MvPolynomial σ K ⧸ J) := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg K, TauCeti.ringKrullDim_eq_toNat_trdeg K]
    have htoNat := Cardinal.toNat_le_toNat htrdeg htrdeg_fin
    simp only [Cardinal.toNat_lift] at htoNat
    exact_mod_cast htoNat
  have hkrull_B : ringKrullDim (MvPolynomial σ K ⧸ J) ≤ ringKrullDim (MvPolynomial σ K) := by
    rw [← Ideal.topologicalKrullDim_zeroLocus (I := J),
      ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact topologicalKrullDim_subspace_le _ _
  refine hkrull_AB.trans (hkrull_B.trans ?_)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field K,
    zero_add]

/-- The Zariski closure of the image of a Zariski-irreducible set `S ⊆ σ → K` under a polynomial
map `P : τ → MvPolynomial σ K` has topological Krull dimension at most `Nat.card σ`. -/
theorem topologicalKrullDim_zariskiClosure_image_poly_le {K σ τ : Type*} [Field K]
    [Finite σ] [Finite τ] {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S)
    (P : τ → MvPolynomial σ K) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K ((fun x j ↦ MvPolynomial.aeval x (P j)) '' S)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (Nat.card σ : WithBot ℕ∞) := by
  refine (topologicalKrullDim_subspace_le_ringKrullDim_quotient _).trans ?_
  rw [MvPolynomial.vanishingIdeal_zariskiClosure]
  exact ringKrullDim_quotient_vanishingIdeal_image_poly_le hS P

/-- The image of a Zariski-irreducible set `S ⊆ σ → K` under a polynomial map
`P : τ → MvPolynomial σ K` has topological Krull dimension at most `Nat.card σ`. -/
theorem topologicalKrullDim_image_poly_le {K σ τ : Type*} [Field K]
    [Finite σ] [Finite τ] {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S)
    (P : τ → MvPolynomial σ K) :
    @topologicalKrullDim {y // y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) '' S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (Nat.card σ : WithBot ℕ∞) :=
  (topologicalKrullDim_subspace_le_ringKrullDim_quotient _).trans
    (ringKrullDim_quotient_vanishingIdeal_image_poly_le hS P)

/-- Over an infinite field `K`, the Zariski closure of the full range of a polynomial map
`P : τ → MvPolynomial σ K` has topological Krull dimension at most `Nat.card σ`. -/
theorem topologicalKrullDim_zariskiClosure_range_poly_le {K σ τ : Type*} [Field K] [Infinite K]
    [Finite σ] [Finite τ] (P : τ → MvPolynomial σ K) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K (Set.range fun x j ↦ MvPolynomial.aeval x (P j))}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (Nat.card σ : WithBot ℕ∞) := by
  rw [← Set.image_univ]
  exact topologicalKrullDim_zariskiClosure_image_poly_le isIrreducible_affineZariski_univ P

/-- Over an infinite field `K`, the full range of a polynomial map `P : τ → MvPolynomial σ K`
has topological Krull dimension at most `Nat.card σ`. -/
theorem topologicalKrullDim_range_poly_le {K σ τ : Type*} [Field K] [Infinite K]
    [Finite σ] [Finite τ] (P : τ → MvPolynomial σ K) :
    @topologicalKrullDim {y // y ∈ Set.range fun x j ↦ MvPolynomial.aeval x (P j)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (Nat.card σ : WithBot ℕ∞) := by
  rw [← Set.image_univ]
  exact topologicalKrullDim_image_poly_le isIrreducible_affineZariski_univ P

/-- Over an infinite field `K`, for any nonzero `h : MvPolynomial σ K`, the Zariski closure of
the image of `{x | MvPolynomial.aeval x h ≠ 0}` under `P` has dimension at most `Nat.card σ`. -/
theorem topologicalKrullDim_zariskiClosure_image_poly_basicOpen_le {K σ τ : Type*} [Field K]
    [Infinite K] [Finite σ] [Finite τ] {h : MvPolynomial σ K} (hh : h ≠ 0)
    (P : τ → MvPolynomial σ K) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K
          ((fun x j ↦ MvPolynomial.aeval x (P j)) ''
            {x : σ → K | MvPolynomial.aeval x h ≠ 0})}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (Nat.card σ : WithBot ℕ∞) :=
  topologicalKrullDim_zariskiClosure_image_poly_le (isIrreducible_affineZariski_basicOpen hh) P

/-- Over an infinite field `K`, for any nonzero `h : MvPolynomial σ K`, the image of
`{x | MvPolynomial.aeval x h ≠ 0}` under `P` has dimension at most `Nat.card σ`. -/
theorem topologicalKrullDim_image_poly_basicOpen_le {K σ τ : Type*} [Field K]
    [Infinite K] [Finite σ] [Finite τ] {h : MvPolynomial σ K} (hh : h ≠ 0)
    (P : τ → MvPolynomial σ K) :
    @topologicalKrullDim
        {y // y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) ''
          {x : σ → K | MvPolynomial.aeval x h ≠ 0}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) ≤
      (Nat.card σ : WithBot ℕ∞) :=
  topologicalKrullDim_image_poly_le (isIrreducible_affineZariski_basicOpen hh) P

end PolynomialImageUpper

/-! ### Exact Zariski dimension of affine space and non-density criterion -/

section AffineSpaceDimension

/-- Over an infinite field `K` and finite coordinate type `σ`, the topological Krull dimension of
`affineZariskiTopology K σ` is exactly `Nat.card σ`. -/
theorem topologicalKrullDim_affineZariski_eq {K σ : Type*} [Field K] [Finite σ] [Infinite K] :
    @topologicalKrullDim (σ → K) (affineZariskiTopology K σ) = (Nat.card σ : WithBot ℕ∞) := by
  classical
  refine le_antisymm topologicalKrullDim_affineZariski_le ?_
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : Fintype σ := Fintype.ofFinite σ
  let n : ℕ := Nat.card σ
  let e : Fin n ≃ σ := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := σ)).symm).symm
  let W : Fin (n + 1) → Submodule K (σ → K) := fun k ↦
    { carrier := {x : σ → K | ∀ i : Fin n, (k : ℕ) ≤ (i : ℕ) → x (e i) = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun c x hx i hi ↦ by simp [hx i hi] }
  let chainFun : Fin (n + 1) → IrreducibleCloseds (σ → K) := fun k ↦
    ⟨(W k : Set (σ → K)), isIrreducible_affineZariski_submodule (W k),
      isClosed_affineZariski_submodule (W k)⟩
  have hchain : StrictMono chainFun := by
    intro k l hkl
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · exact fun x hx i hi ↦ hx i (le_trans (Nat.le_of_lt hkl) hi)
    · let k₀ : Fin n := ⟨(k : ℕ), Nat.lt_of_lt_of_le hkl (Nat.lt_succ_iff.1 l.2)⟩
      let pt : σ → K := Pi.single (e k₀) 1
      have hpt_l : pt ∈ W l := by
        intro i hi
        have hlt_i : (k₀ : ℕ) < (i : ℕ) := Nat.lt_of_lt_of_le hkl hi
        have hne : e i ≠ e k₀ := e.injective.ne (Fin.ne_of_gt hlt_i)
        simp [pt, hne]
      have hpt_k : pt ∈ W k := by
        have hmem : pt ∈ (chainFun l : Set (σ → K)) := hpt_l
        rwa [← heq] at hmem
      have h1 : pt (e k₀) = 0 := hpt_k k₀ le_rfl
      simp [pt] at h1
  let c : LTSeries (IrreducibleCloseds (σ → K)) :=
    ⟨n, fun k ↦ chainFun k, fun _ ↦ hchain Fin.castSucc_lt_succ⟩
  rw [topologicalKrullDim]
  exact Order.LTSeries.length_le_krullDim c

/-- Over an infinite field `K` and finite coordinate type `σ`, if the Zariski closure of
`S ⊆ σ → K` has topological Krull dimension strictly less than `Nat.card σ`, then `S` is not
Zariski dense in `σ → K`. -/
theorem not_dense_affineZariski_of_topologicalKrullDim_zariskiClosure_lt
    {K σ : Type*} [Field K] [Finite σ] [Infinite K] {S : Set (σ → K)}
    (hdim : @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) <
      (Nat.card σ : WithBot ℕ∞)) :
    ¬ @Dense (σ → K) (affineZariskiTopology K σ) S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  intro hdense
  have huniv : MvPolynomial.zariskiClosure K S = Set.univ :=
    dense_affineZariski_iff_zariskiClosure_eq_univ.1 hdense
  have heq_dim :
      @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
        (Nat.card σ : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_affineZariski_eq (K := K) (σ := σ)]
    exact ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ (σ → K))).isHomeomorph
      |>.topologicalKrullDim_eq
  exact (ne_of_lt hdim) heq_dim

end AffineSpaceDimension

/-! ### Jacobian minor dimension lower bound -/

section JacobianLowerBound

private lemma ringKrullDim_quotient_vanishingIdeal_slice_ge
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Finite τ] [Infinite K]
    (P : τ → MvPolynomial σ K) {U : Set (σ → K)} {v : σ → K} {d i : ℕ} (hi : i ≤ d)
    (rIdx : Fin d ↪ τ) (cSlice : Fin i ↪ σ)
    (L : σ → MvPolynomial (Fin i) K)
    (hL_cSlice : ∀ k : Fin i, L (cSlice k) = MvPolynomial.X k)
    (hL_not : ∀ s : σ, (¬ ∃ k : Fin i, cSlice k = s) → L s = MvPolynomial.C (v s))
    (hι_t₀ : (fun s ↦ MvPolynomial.aeval (fun k : Fin i ↦ v (cSlice k)) (L s)) = v)
    (hUslice_open : @IsOpen (Fin i → K) (affineZariskiTopology K (Fin i))
      ((fun t s ↦ MvPolynomial.aeval t (L s)) ⁻¹' U))
    (hUslice_ne : ((fun t s ↦ MvPolynomial.aeval t (L s)) ⁻¹' U).Nonempty)
    (hUslice_irr : @IsIrreducible (Fin i → K) (affineZariskiTopology K (Fin i))
      ((fun t s ↦ MvPolynomial.aeval t (L s)) ⁻¹' U))
    (hjac_det :
      ((TauCeti.jacobiMatrixAt P v).submatrix (fun a ↦ rIdx (Fin.castLE hi a)) cSlice).det ≠ 0) :
    (i : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial τ K ⧸
        MvPolynomial.vanishingIdeal K
          ((fun t j ↦ MvPolynomial.aeval t (MvPolynomial.aeval L (P j))) ''
            ((fun t s ↦ MvPolynomial.aeval t (L s)) ⁻¹' U))) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let ιMap (t : Fin i → K) (s : σ) : K := MvPolynomial.aeval t (L s)
  let t₀ : Fin i → K := fun k ↦ v (cSlice k)
  let Uslice : Set (Fin i → K) := ιMap ⁻¹' U
  let Pslice (j : τ) : MvPolynomial (Fin i) K := MvPolynomial.aeval L (P j)
  let fSlice (t : Fin i → K) (j : τ) : K := MvPolynomial.aeval t (Pslice j)
  let Psub : Fin i → MvPolynomial (Fin i) K := fun a ↦ Pslice (rIdx (Fin.castLE hi a))
  have hjac :
      TauCeti.jacobiMatrixAt Psub t₀ =
        (TauCeti.jacobiMatrixAt P v).submatrix (fun a ↦ rIdx (Fin.castLE hi a)) cSlice := by
    ext a b
    rw [TauCeti.jacobiMatrixAt_apply, Matrix.submatrix_apply, TauCeti.jacobiMatrixAt_apply]
    have hpd : MvPolynomial.pderiv b (Psub a) =
        MvPolynomial.aeval L (MvPolynomial.pderiv (cSlice b) (P (rIdx (Fin.castLE hi a)))) := by
      dsimp only [Psub, Pslice]
      rw [MvPolynomial.pderiv_aeval]
      refine (Finset.sum_eq_single (cSlice b) ?_ ?_).trans ?_
      · intro s _ hs
        have hzero : MvPolynomial.pderiv b (L s) = 0 := by
          by_cases hsex : ∃ k : Fin i, cSlice k = s
          · obtain ⟨k, rfl⟩ := hsex
            rw [hL_cSlice]
            exact MvPolynomial.pderiv_X_of_ne (fun hbk ↦ hs (congrArg cSlice hbk))
          · rw [hL_not s hsex]; simp
        simp [hzero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [hL_cSlice, MvPolynomial.pderiv_X_self, mul_one]
    rw [← MvPolynomial.aeval_eq_eval, hpd]
    rw [aeval_aeval_eq]; dsimp only [ιMap, t₀]; rw [hι_t₀, MvPolynomial.aeval_eq_eval]
  have hjac_surj : (TauCeti.jacobiMatrixAt Psub t₀).mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hjac ▸ hjac_det)))
  have halg_ind : AlgebraicIndependent K Psub :=
    MvPolynomial.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hjac_surj
  let I := MvPolynomial.vanishingIdeal K (fSlice '' Uslice)
  have hI_prime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
      (isIrreducible_affineZariski_image_poly Pslice hUslice_irr)
  let _ : IsDomain (MvPolynomial τ K ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  have hUslice_van : MvPolynomial.vanishingIdeal K Uslice = ⊥ := by
    let _ : TopologicalSpace (Fin i → K) := affineZariskiTopology K (Fin i)
    have : PreirreducibleSpace (Fin i → K) := ⟨isIrreducible_affineZariski_univ.isPreirreducible⟩
    exact dense_affineZariski_iff_vanishingIdeal_eq_bot.1 (hUslice_open.dense hUslice_ne)
  let φ : (MvPolynomial τ K ⧸ I) →ₐ[K] MvPolynomial (Fin i) K :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval Pslice) fun q hq ↦ by
      change MvPolynomial.aeval Pslice q = 0
      rw [← Ideal.mem_bot, ← hUslice_van, MvPolynomial.mem_vanishingIdeal_iff]
      intro t ht
      rw [aeval_aeval_eq]
      exact hq (fSlice t) ⟨t, ht, rfl⟩
  let ψ : MvPolynomial (Fin i) K →ₐ[K] (MvPolynomial τ K ⧸ I) :=
    MvPolynomial.aeval (fun a ↦ Ideal.Quotient.mk I (MvPolynomial.X (rIdx (Fin.castLE hi a))))
  have hcomp_id : φ.comp ψ = MvPolynomial.aeval Psub := by
    apply MvPolynomial.algHom_ext; intro a
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, φ, ψ, Psub, Ideal.Quotient.liftₐ_apply]
    simp
  have hψ_inj : Function.Injective ψ :=
    Function.Injective.of_comp (show Function.Injective (φ.comp ψ) by rw [hcomp_id]; exact halg_ind)
  have hfg : Algebra.FiniteType K (MvPolynomial τ K ⧸ I) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have htrdeg :
      Cardinal.lift (Algebra.trdeg K (MvPolynomial (Fin i) K)) ≤
        Cardinal.lift (Algebra.trdeg K (MvPolynomial τ K ⧸ I)) :=
    lift_trdeg_le_of_injective ψ hψ_inj
  have htrdeg_fin :
      Cardinal.lift (Algebra.trdeg K (MvPolynomial τ K ⧸ I)) < Cardinal.aleph0 := by
    rw [Cardinal.lift_lt_aleph0]
    exact trdeg_lt_aleph0_of_finiteType (R := K) (S := MvPolynomial τ K ⧸ I)
  have htoNat : i ≤ (Algebra.trdeg K (MvPolynomial τ K ⧸ I)).toNat := by
    have h := Cardinal.toNat_le_toNat htrdeg htrdeg_fin
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin] at h
    simpa [Cardinal.toNat_lift] using h
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial τ K ⧸ I)]
  exact_mod_cast htoNat

private lemma isIrreducible_subtype_zariskiClosure_image {K τ : Type*} [Field K]
    {Z A : Set (τ → K)} (hAZ : A ⊆ Z)
    (hA_irr : @IsIrreducible (τ → K) (affineZariskiTopology K τ) A) :
    @IsIrreducible {y // y ∈ Z} (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ))
      (Subtype.val ⁻¹' MvPolynomial.zariskiClosure K A) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let C : Set {y // y ∈ Z} := Subtype.val ⁻¹' MvPolynomial.zariskiClosure K A
  have hval : Subtype.val '' C = Z ∩ MvPolynomial.zariskiClosure K A := by
    ext y; simp [C]
  have hA_sub : A ⊆ Subtype.val '' C := by
    rw [hval]; exact Set.subset_inter hAZ ((MvPolynomial.zariskiClosure K).le_closure A)
  have hval_sub : Subtype.val '' C ⊆ closure A := by
    rw [hval, closure_affineZariski_eq_zariskiClosure]; exact Set.inter_subset_right
  have hval_irr : IsIrreducible (Subtype.val '' C) := by
    refine ⟨?_, fun W₁ W₂ hW₁ hW₂ h1 h2 ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hA_irr.nonempty; exact ⟨y, hA_sub hy⟩
    · obtain ⟨y₁, hy₁, hyW₁⟩ := h1; obtain ⟨y₂, hy₂, hyW₂⟩ := h2
      have hW₁_A : (A ∩ W₁).Nonempty :=
        (mem_closure_iff.1 (hval_sub hy₁) W₁ hW₁ hyW₁).imp fun z hz ↦ ⟨hz.2, hz.1⟩
      have hW₂_A : (A ∩ W₂).Nonempty :=
        (mem_closure_iff.1 (hval_sub hy₂) W₂ hW₂ hyW₂).imp fun z hz ↦ ⟨hz.2, hz.1⟩
      obtain ⟨z, hzA, hz1, hz2⟩ := hA_irr.isPreirreducible W₁ W₂ hW₁ hW₂ hW₁_A hW₂_A
      exact ⟨z, hA_sub hzA, hz1, hz2⟩
  refine ⟨?_, fun W₁ W₂ hW₁ hW₂ h1 h2 ↦ ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩⟩ := hval_irr.nonempty; exact ⟨y, hy⟩
  · obtain ⟨W₁', hW₁', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW₁
    obtain ⟨W₂', hW₂', rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hW₂
    obtain ⟨x₁, hx₁, hxW₁⟩ := h1; obtain ⟨x₂, hx₂, hxW₂⟩ := h2
    obtain ⟨z, ⟨w, hw, rfl⟩, hz1, hz2⟩ := hval_irr.isPreirreducible W₁' W₂' hW₁' hW₂'
      ⟨x₁.1, ⟨x₁, hx₁, rfl⟩, hxW₁⟩ ⟨x₂.1, ⟨x₂, hx₂, rfl⟩, hxW₂⟩
    exact ⟨w, hw, hz1, hz2⟩

/-- If a polynomial map `P : τ → MvPolynomial σ K` has a nonvanishing `d × d` Jacobian minor at
a point `v` of a Zariski-open set `U ⊆ σ → K` (over an infinite field `K` with `[Finite σ]` and
`[Finite τ]` and characteristic zero), then the image `P(U)` has subspace Zariski Krull
dimension at least `d`. -/
theorem le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Finite τ] [Infinite K]
    (P : τ → MvPolynomial σ K) {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U)
    {v : σ → K} (hv : v ∈ U) {d : ℕ} (rIdx : Fin d ↪ τ) (cIdx : Fin d ↪ σ)
    (hdet : ((TauCeti.jacobiMatrixAt P v).submatrix rIdx cIdx).det ≠ 0) :
    (d : WithBot ℕ∞) ≤
      @topologicalKrullDim {y // y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) '' U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (P j)
  obtain ⟨π, hπ⟩ := Matrix.exists_perm_forall_leading_det_ne_zero
    ((TauCeti.jacobiMatrixAt P v).submatrix rIdx cIdx) hdet
  let cSlice (i : ℕ) (hi : i ≤ d) : Fin i ↪ σ := (Fin.castLEEmb hi).trans (π.toEmbedding.trans cIdx)
  let L (i : ℕ) (hi : i ≤ d) (s : σ) : MvPolynomial (Fin i) K :=
    if h : ∃ k : Fin i, cSlice i hi k = s then MvPolynomial.X (Classical.choose h)
    else MvPolynomial.C (v s)
  let ιMap (i : ℕ) (hi : i ≤ d) (t : Fin i → K) (s : σ) : K := MvPolynomial.aeval t (L i hi s)
  let t₀ (i : ℕ) (hi : i ≤ d) : Fin i → K := fun k ↦ v (cSlice i hi k)
  let Uslice (i : ℕ) (hi : i ≤ d) : Set (Fin i → K) := ιMap i hi ⁻¹' U
  let Pslice (i : ℕ) (hi : i ≤ d) (j : τ) : MvPolynomial (Fin i) K :=
    MvPolynomial.aeval (L i hi) (P j)
  let fSlice (i : ℕ) (hi : i ≤ d) (t : Fin i → K) (j : τ) : K :=
    MvPolynomial.aeval t (Pslice i hi j)
  have hL_cSlice (i : ℕ) (hi : i ≤ d) (k : Fin i) : L i hi (cSlice i hi k) = MvPolynomial.X k := by
    dsimp only [L]; split_ifs
    · exact congrArg MvPolynomial.X ((cSlice i hi).injective (Classical.choose_spec ‹_›))
    · exact absurd (⟨k, rfl⟩ : ∃ k' : Fin i, cSlice i hi k' = cSlice i hi k) ‹_›
  have hL_not (i : ℕ) (hi : i ≤ d) (s : σ) (hs : ¬ ∃ k : Fin i, cSlice i hi k = s) :
      L i hi s = MvPolynomial.C (v s) := by simp [L, hs]
  have hι_t₀ (i : ℕ) (hi : i ≤ d) : ιMap i hi (t₀ i hi) = v := by
    ext s; by_cases hs : ∃ k : Fin i, cSlice i hi k = s
    · obtain ⟨k, rfl⟩ := hs; simp [ιMap, hL_cSlice, t₀]
    · dsimp only [ιMap, L]; split_ifs; simp
  have hfSlice_eq (i : ℕ) (hi : i ≤ d) (t : Fin i → K) : fSlice i hi t = f (ιMap i hi t) := by
    ext j; exact aeval_aeval_eq (L i hi) t (P j)
  have hUslice_open (i : ℕ) (hi : i ≤ d) :
      @IsOpen (Fin i → K) (affineZariskiTopology K (Fin i)) (Uslice i hi) := by
    let _ : TopologicalSpace (Fin i → K) := affineZariskiTopology K (Fin i)
    exact hU.preimage (continuous_affineZariski_poly (L i hi))
  have hUslice_ne (i : ℕ) (hi : i ≤ d) : (Uslice i hi).Nonempty :=
    ⟨t₀ i hi, by simpa [Uslice, hι_t₀] using hv⟩
  have hUslice_irr (i : ℕ) (hi : i ≤ d) :
      @IsIrreducible (Fin i → K) (affineZariskiTopology K (Fin i)) (Uslice i hi) :=
    isIrreducible_affineZariski_open_nonempty (hUslice_open i hi) (hUslice_ne i hi)
  have himg_mono {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (hij : i ≤ j) :
      fSlice i hi '' Uslice i hi ⊆ fSlice j hj '' Uslice j hj := by
    rintro _ ⟨t, ht, rfl⟩
    let t' : Fin j → K := fun k ↦ if hk : (k : ℕ) < i then t ⟨k, hk⟩ else v (cSlice j hj k)
    have hι_eq : ιMap j hj t' = ιMap i hi t := by
      ext s; by_cases hs_i : ∃ k : Fin i, cSlice i hi k = s
      · obtain ⟨k, rfl⟩ := hs_i
        have hcs : cSlice j hj (Fin.castLE hij k) = cSlice i hi k := rfl
        dsimp only [ιMap]
        conv_rhs => rw [hL_cSlice, MvPolynomial.aeval_X]
        conv_lhs => rw [← hcs, hL_cSlice, MvPolynomial.aeval_X]
        dsimp only [t']; split_ifs
        · rfl
        · exact absurd k.2 ‹_›
      · by_cases hs_j : ∃ k : Fin j, cSlice j hj k = s
        · obtain ⟨k, rfl⟩ := hs_j
          have hnot : ¬ (k : ℕ) < i := fun hk ↦ hs_i ⟨⟨k, hk⟩, rfl⟩
          dsimp only [ιMap]; rw [hL_cSlice, MvPolynomial.aeval_X]
          dsimp only [L, t']; split_ifs; simp
        · dsimp only [ιMap, L]; split_ifs; simp
    refine ⟨t', by simpa [Uslice, hι_eq] using ht, by rw [hfSlice_eq, hfSlice_eq, hι_eq]⟩
  have himg_sub (i : ℕ) (hi : i ≤ d) : fSlice i hi '' Uslice i hi ⊆ f '' U := by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨ιMap i hi t, ht, (hfSlice_eq i hi t).symm⟩
  have hring_ge (i : ℕ) (hi : i ≤ d) :
      (i : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial τ K ⧸
        MvPolynomial.vanishingIdeal K (fSlice i hi '' Uslice i hi)) :=
    ringKrullDim_quotient_vanishingIdeal_slice_ge P hi rIdx (cSlice i hi) (L i hi)
      (hL_cSlice i hi) (hL_not i hi) (hι_t₀ i hi) (hUslice_open i hi) (hUslice_ne i hi)
      (hUslice_irr i hi) (hπ i hi)
  let Y := {y // y ∈ f '' U}
  let Cset (k : Fin (d + 1)) : Set Y :=
    Subtype.val ⁻¹' MvPolynomial.zariskiClosure K (fSlice k.1 (Nat.lt_succ_iff.1 k.2) ''
      Uslice k.1 (Nat.lt_succ_iff.1 k.2))
  have hC_closed (k : Fin (d + 1)) : IsClosed (Cset k) := IsClosed.preimage continuous_subtype_val
    (by rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure)
  have hC_irr (k : Fin (d + 1)) : IsIrreducible (Cset k) :=
    isIrreducible_subtype_zariskiClosure_image (himg_sub k.1 (Nat.lt_succ_iff.1 k.2))
      (isIrreducible_affineZariski_image_poly (Pslice k.1 _) (hUslice_irr k.1 _))
  let chainFun : Fin (d + 1) → IrreducibleCloseds Y := fun k ↦ ⟨Cset k, hC_irr k, hC_closed k⟩
  have hchain : StrictMono chainFun := by
    intro a b hab
    let ha := Nat.lt_succ_iff.1 a.2; let hb := Nat.lt_succ_iff.1 b.2
    refine lt_of_le_of_ne (fun y hy ↦
      (MvPolynomial.zariskiClosure K).monotone (himg_mono ha hb hab.le) hy) fun heq ↦ ?_
    have hsub_eq : fSlice b.1 hb '' Uslice b.1 hb ⊆
        MvPolynomial.zariskiClosure K (fSlice a.1 ha '' Uslice a.1 ha) := fun y hy ↦
      (Set.ext_iff.1 (congrArg (fun C : IrreducibleCloseds Y ↦ (C : Set Y)) heq)
        ⟨y, himg_sub b.1 hb hy⟩).2
        ((MvPolynomial.zariskiClosure K).le_closure _ hy)
    have hvan_eq : MvPolynomial.vanishingIdeal K (fSlice a.1 ha '' Uslice a.1 ha) =
        MvPolynomial.vanishingIdeal K (fSlice b.1 hb '' Uslice b.1 hb) := by
      refine le_antisymm ?_ (MvPolynomial.vanishingIdeal_anti_mono (himg_mono ha hb hab.le))
      rw [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K) (fSlice a.1 ha '' Uslice a.1 ha)]
      exact MvPolynomial.vanishingIdeal_anti_mono hsub_eq
    have hup : ringKrullDim (MvPolynomial τ K ⧸
        MvPolynomial.vanishingIdeal K (fSlice a.1 ha '' Uslice a.1 ha)) ≤ (a.1 : WithBot ℕ∞) := by
      have hf_eq : fSlice a.1 ha = fun x j ↦ MvPolynomial.aeval x (Pslice a.1 ha j) := rfl
      rw [hf_eq]
      simpa using ringKrullDim_quotient_vanishingIdeal_image_poly_le
        (hUslice_irr a.1 ha) (Pslice a.1 ha)
    have hlo : (b.1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial τ K ⧸
        MvPolynomial.vanishingIdeal K (fSlice b.1 hb '' Uslice b.1 hb)) := hring_ge b.1 hb
    rw [← hvan_eq] at hlo
    exact absurd (hlo.trans hup) (not_le.2 (by exact_mod_cast hab))
  rw [topologicalKrullDim]
  exact Order.LTSeries.length_le_krullDim
    ⟨d, fun k ↦ chainFun k, fun _ ↦ hchain Fin.castSucc_lt_succ⟩

/-- Corollary of `le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero` for the Zariski
closure of `P(U)`. -/
theorem le_topologicalKrullDim_zariskiClosure_image_poly_of_det_submatrix_ne_zero
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Finite τ] [Infinite K]
    (P : τ → MvPolynomial σ K) {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U)
    {v : σ → K} (hv : v ∈ U) {d : ℕ} (rIdx : Fin d ↪ τ) (cIdx : Fin d ↪ σ)
    (hdet : ((TauCeti.jacobiMatrixAt P v).submatrix rIdx cIdx).det ≠ 0) :
    (d : WithBot ℕ∞) ≤
      @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K ((fun x j ↦ MvPolynomial.aeval x (P j)) '' U)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) :=
  (le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero P hU hv rIdx cIdx hdet).trans <| by
    let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
    exact topologicalKrullDim_subspace_mono ((MvPolynomial.zariskiClosure K).le_closure _)

end JacobianLowerBound

end AlgebraicGeometry
