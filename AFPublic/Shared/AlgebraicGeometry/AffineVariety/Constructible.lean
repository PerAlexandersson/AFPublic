/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.NoetherianSpace

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.Topology.Constructible.Jacobson
import TauCeti.Topology.NoetherianSpace.Decomposition
public import Mathlib.Basic.Complex.Basic

/-!
# Affine Zariski constructible sets, Chevalley's theorem, and nested intersections

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/Constructible.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten,
positive/sharpness witness section removed, and the linear arithmetic tactic replaced
by `lia`. This is the affine constructibility layer for companion §prelim and
DW Theorems 2.7 and 2.19.

## Main declarations

* `AlgebraicGeometry.isConstructible_affineZariski_image_polynomialMap`: affine Chevalley.
* `AlgebraicGeometry.affineZariskiTopology_eq_induced_pointToPoint`: closed-point bridge.
* `AlgebraicGeometry.nonempty_iInter_of_antitone_isConstructible_affineZariski`:
  nested constructible intersections over uncountable algebraically closed fields.
* `AlgebraicGeometry.exists_compatible_seq_of_isConstructible_affineZariski`:
  compatible threads in countable inverse systems.

This module develops Zariski-constructible subsets of classical affine space `σ → K` equipped with
`AlgebraicGeometry.affineZariskiTopology K σ`: the topological embedding into
`PrimeSpectrum (MvPolynomial σ K)` (Noetherianity and closed-point identification under
`[IsAlgClosed K] [Finite σ]`), classical affine Chevalley's theorem for polynomial maps and
coordinate restrictions, the nested constructible intersection theorem over uncountable
algebraically closed fields (with countable inverse-system thread lifting),
with positive/sharpness witness sections removed.
-/

@[expose] public section

open Set TopologicalSpace Topology
open scoped Cardinal

namespace AlgebraicGeometry

/-! ### Noetherianity and closed-point bridge to `PrimeSpectrum` -/

section Bridge

variable {K σ : Type*} [Field K]

private lemma preimage_pointToPoint_zeroLocus_ideal (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' PrimeSpectrum.zeroLocus (I : Set _) =
      MvPolynomial.zeroLocus K I := by
  ext x
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    MvPolynomial.pointToPoint, MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1 (h hp),
    fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).2 (h p hp)⟩

/-- The classical affine Zariski topology on `σ → K` coincides with the topology induced by
`MvPolynomial.pointToPoint : (σ → K) → PrimeSpectrum (MvPolynomial σ K)`. -/
theorem affineZariskiTopology_eq_induced_pointToPoint :
    affineZariskiTopology K σ =
      TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K) (K := K)) inferInstance := by
  refine TopologicalSpace.ext_iff.2 fun U ↦ ?_
  rw [← @isClosed_compl_iff _ (affineZariskiTopology K σ),
    ← @isClosed_compl_iff _ (TopologicalSpace.induced _ inferInstance),
    isClosed_affineZariski_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨PrimeSpectrum.zeroLocus (I : Set _), PrimeSpectrum.isClosed_zeroLocus _,
      (preimage_pointToPoint_zeroLocus_ideal I).trans hI⟩
  · rintro ⟨T, hT, hTU⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal T).1 hT
    exact ⟨I, (preimage_pointToPoint_zeroLocus_ideal I).symm.trans hTU⟩

/-- `MvPolynomial.pointToPoint` induces the classical affine Zariski topology on `σ → K`. -/
theorem isInducing_pointToPoint_affineZariski :
    @Topology.IsInducing (σ → K) (PrimeSpectrum (MvPolynomial σ K))
      (affineZariskiTopology K σ) inferInstance (MvPolynomial.pointToPoint (k := K) (K := K)) :=
  @Topology.IsInducing.mk _ _ (affineZariskiTopology K σ) inferInstance _
    affineZariskiTopology_eq_induced_pointToPoint

/-- `MvPolynomial.pointToPoint` is continuous from `(σ → K, affineZariskiTopology K σ)` into
`PrimeSpectrum (MvPolynomial σ K)`. -/
theorem continuous_pointToPoint_affineZariski :
    @Continuous (σ → K) (PrimeSpectrum (MvPolynomial σ K))
      (affineZariskiTopology K σ) inferInstance (MvPolynomial.pointToPoint (k := K) (K := K)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact isInducing_pointToPoint_affineZariski.continuous

/-- `MvPolynomial.pointToPoint (k := K) (K := K)` is injective on `σ → K` over any field `K` and
arbitrary coordinate index type `σ`. -/
theorem injective_pointToPoint :
    Function.Injective (MvPolynomial.pointToPoint (k := K) (K := K) (σ := σ)) := fun x y hxy ↦
  funext fun s ↦ by
    have hmem : MvPolynomial.X s - MvPolynomial.C (x s) ∈
        (MvPolynomial.pointToPoint (k := K) (K := K) x).asIdeal := by
      rw [MvPolynomial.pointToPoint, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
    rw [hxy, MvPolynomial.pointToPoint, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    exact (sub_eq_zero.1 (by simpa using hmem)).symm

/-- `MvPolynomial.pointToPoint` is a topological embedding of `(σ → K, affineZariskiTopology K σ)`
into `PrimeSpectrum (MvPolynomial σ K)` over any field `K` and arbitrary index type `σ`. -/
theorem isEmbedding_pointToPoint_affineZariski :
    @Topology.IsEmbedding (σ → K) (PrimeSpectrum (MvPolynomial σ K))
      (affineZariskiTopology K σ) inferInstance (MvPolynomial.pointToPoint (k := K) (K := K)) :=
  @Topology.IsEmbedding.mk _ _ (affineZariskiTopology K σ) inferInstance _
    isInducing_pointToPoint_affineZariski injective_pointToPoint

/-- For finitely many coordinates `σ`, classical affine space `(σ → K, affineZariskiTopology K σ)`
is a Noetherian topological space. -/
instance instNoetherianSpaceAffineZariski [Finite σ] :
    @NoetherianSpace (σ → K) (affineZariskiTopology K σ) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact isInducing_pointToPoint_affineZariski.noetherianSpace

/-- Over an algebraically closed field `K` and finite `σ`, the range of
`MvPolynomial.pointToPoint : (σ → K) → PrimeSpectrum (MvPolynomial σ K)` is precisely the set of
closed points of `PrimeSpectrum (MvPolynomial σ K)`. -/
theorem range_pointToPoint_eq_closedPoints [IsAlgClosed K] [Finite σ] :
    Set.range (MvPolynomial.pointToPoint (k := K) (K := K) (σ := σ)) =
      closedPoints (PrimeSpectrum (MvPolynomial σ K)) := by
  ext p
  rw [Set.mem_range, mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal,
    MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [← hx]; rfl⟩, fun ⟨x, hx⟩ ↦ ⟨x, PrimeSpectrum.ext hx.symm⟩⟩

lemma isRetrocompact_of_noetherianSpace {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] (s : Set X) : IsRetrocompact s :=
  fun _ _ _ ↦ NoetherianSpace.isCompact _

/-- Every Zariski-open subset of `σ → K` (for finite `σ`) is Zariski-constructible. -/
theorem isConstructible_affineZariski_of_isOpen [Finite σ] {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) :
    @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) U := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact (isRetrocompact_of_noetherianSpace U).isConstructible hU

/-- Every Zariski-closed subset of `σ → K` (for finite `σ`) is Zariski-constructible. -/
theorem isConstructible_affineZariski_of_isClosed [Finite σ] {Z : Set (σ → K)}
    (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z) :
    @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) Z := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact (isConstructible_affineZariski_of_isOpen hZ.isOpen_compl).of_compl

/-- Every singleton `{x}` in `σ → K` (for finite `σ`) is Zariski-constructible. -/
theorem isConstructible_affineZariski_singleton [Finite σ] (x : σ → K) :
    @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) ({x} : Set (σ → K)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have _ : T1Space (σ → K) := t1Space_affineZariski
  exact isConstructible_affineZariski_of_isClosed isClosed_singleton

/-- For any field `K` and finite coordinate type `σ`, a subset `S ⊆ σ → K` is constructible in
`affineZariskiTopology K σ` if and only if it is the preimage under `MvPolynomial.pointToPoint` of
a constructible subset of `PrimeSpectrum (MvPolynomial σ K)`. -/
theorem isConstructible_affineZariski_iff_exists_primeSpectrum [Finite σ] {S : Set (σ → K)} :
    @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S ↔
      ∃ T : Set (PrimeSpectrum (MvPolynomial σ K)),
        Topology.IsConstructible T ∧ S = MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' T := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine ⟨fun hS ↦ ?_, fun ⟨T, hT, hEq⟩ ↦ hEq ▸ hT.preimage continuous_pointToPoint_affineZariski
    fun _ _ _ ↦ isRetrocompact_of_noetherianSpace _⟩
  induction hS using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    obtain ⟨V, hV, hVU⟩ := isInducing_pointToPoint_affineZariski.isOpen_iff.1 hU
    exact ⟨V, (isRetrocompact_of_noetherianSpace V).isConstructible hV, hVU.symm⟩
  | union s _ t _ hs ht =>
    obtain ⟨Ts, hTs, rfl⟩ := hs; obtain ⟨Tt, hTt, rfl⟩ := ht
    exact ⟨Ts ∪ Tt, hTs.union hTt, (Set.preimage_union).symm⟩
  | compl s _ hs =>
    obtain ⟨T, hT, rfl⟩ := hs; exact ⟨Tᶜ, hT.compl, (Set.preimage_compl).symm⟩

end Bridge

/-! ### Polynomial maps and classical affine Chevalley's theorem -/

section Chevalley

variable {K σ τ : Type*} [Field K]

/-- Compatibility of `MvPolynomial.pointToPoint` with the comap of a polynomial substitution
`MvPolynomial.aeval p`. -/
theorem comap_aeval_pointToPoint (p : τ → MvPolynomial σ K) (x : σ → K) :
    PrimeSpectrum.comap (MvPolynomial.aeval p).toRingHom
        (MvPolynomial.pointToPoint (k := K) (K := K) x) =
      MvPolynomial.pointToPoint (k := K) (K := K) (fun j ↦ MvPolynomial.aeval x (p j)) := by
  ext q
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.pointToPoint, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have hcomp := congrArg (· q) (MvPolynomial.comp_aeval (R := K) p (MvPolynomial.aeval (R := K) x))
  simp only [AlgHom.comp_apply] at hcomp; rw [hcomp]

/-- Every polynomial map `x ↦ (fun j ↦ MvPolynomial.aeval x (p j))` is continuous for the
classical affine Zariski topologies. -/
theorem continuous_polynomialMap_affineZariski (p : τ → MvPolynomial σ K) :
    @Continuous (σ → K) (τ → K) (affineZariskiTopology K σ) (affineZariskiTopology K τ)
      (fun x j ↦ MvPolynomial.aeval x (p j)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  rw [isInducing_pointToPoint_affineZariski.continuous_iff]
  have hcomp :
      (MvPolynomial.pointToPoint (k := K) (K := K) (σ := τ)) ∘
          (fun x j ↦ MvPolynomial.aeval x (p j)) =
        PrimeSpectrum.comap (MvPolynomial.aeval p).toRingHom ∘
          MvPolynomial.pointToPoint (k := K) (K := K) :=
    funext fun x ↦ (comap_aeval_pointToPoint p x).symm
  rw [hcomp]; exact (PrimeSpectrum.continuous_comap _).comp continuous_pointToPoint_affineZariski

/-- Preimages of Zariski-constructible sets under polynomial maps are Zariski-constructible. -/
theorem isConstructible_affineZariski_preimage_polynomialMap [Finite σ]
    (p : τ → MvPolynomial σ K) {T : Set (τ → K)}
    (hT : @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ) T) :
    @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ)
      ((fun x j ↦ MvPolynomial.aeval x (p j)) ⁻¹' T) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  exact hT.preimage (continuous_polynomialMap_affineZariski p)
    fun _ _ _ ↦ isRetrocompact_of_noetherianSpace _

/-- **Classical Affine Chevalley's Theorem**: Over an algebraically closed field `K` and finite
coordinate index types `σ` and `τ`, the image of a Zariski-constructible subset of `σ → K` under a
polynomial map `x ↦ (fun j ↦ MvPolynomial.aeval x (p j))` is Zariski-constructible in `τ → K`. -/
theorem isConstructible_affineZariski_image_polynomialMap [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S) :
    @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (p j)) '' S) := by
  let φ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K := MvPolynomial.aeval p
  obtain ⟨T, hT, rfl⟩ := isConstructible_affineZariski_iff_exists_primeSpectrum.1 hS
  have hfp_comp :
      (φ.toRingHom.comp (MvPolynomial.C : K →+* MvPolynomial τ K)).FinitePresentation := by
    have hC : φ.toRingHom.comp (MvPolynomial.C : K →+* MvPolynomial τ K) =
        algebraMap K (MvPolynomial σ K) := by ext c; simp [φ]
    rw [hC, RingHom.finitePresentation_algebraMap]; infer_instance
  have hft_C : (MvPolynomial.C : K →+* MvPolynomial τ K).FiniteType := by
    change (algebraMap K (MvPolynomial τ K)).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  have hfp : φ.toRingHom.FinitePresentation :=
    RingHom.FinitePresentation.of_comp_finiteType (MvPolynomial.C : K →+* MvPolynomial τ K)
      hfp_comp hft_C
  refine isConstructible_affineZariski_iff_exists_primeSpectrum.2
    ⟨PrimeSpectrum.comap φ.toRingHom '' T, PrimeSpectrum.isConstructible_comap_image hfp hT, ?_⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨MvPolynomial.pointToPoint (k := K) (K := K) x, hx, comap_aeval_pointToPoint p x⟩
  · rintro ⟨q₀, hq₀T, hq₀y⟩
    have hclosed_pt : IsClosed ({MvPolynomial.pointToPoint (k := K) (K := K) y} :
        Set (PrimeSpectrum (MvPolynomial τ K))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
        (inferInstance : (MvPolynomial.vanishingIdeal K {y}).IsMaximal)
    have hfiber_closed : IsClosed (PrimeSpectrum.comap φ.toRingHom ⁻¹'
        {MvPolynomial.pointToPoint (k := K) (K := K) y}) :=
      hclosed_pt.preimage (PrimeSpectrum.continuous_comap _)
    have hfiber_cons : Topology.IsConstructible (T ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹'
        {MvPolynomial.pointToPoint (k := K) (K := K) y}) :=
      hT.inter ((isRetrocompact_of_noetherianSpace _).isConstructible
        hfiber_closed.isOpen_compl).of_compl
    obtain ⟨q, ⟨hqT, hqy⟩, hqclosed⟩ :=
      hfiber_cons.nonempty_inter_closedPoints ⟨q₀, hq₀T, hq₀y⟩
    rw [← range_pointToPoint_eq_closedPoints (K := K) (σ := σ)] at hqclosed
    obtain ⟨x, rfl⟩ := hqclosed
    refine ⟨x, hqT, injective_pointToPoint ?_⟩
    rw [← comap_aeval_pointToPoint p x]; exact hqy

private lemma precomp_eq_polynomialMap (ι : τ → σ) :
    (fun x : σ → K ↦ x ∘ ι) = fun x j ↦ MvPolynomial.aeval x (MvPolynomial.X (R := K) (ι j)) := by
  funext x j; simp

/-- Coordinate restriction `x ↦ x ∘ ι` is continuous for the classical affine Zariski topologies. -/
theorem continuous_precomp_affineZariski (ι : τ → σ) :
    @Continuous (σ → K) (τ → K) (affineZariskiTopology K σ) (affineZariskiTopology K τ)
      (fun x ↦ x ∘ ι) :=
  precomp_eq_polynomialMap (K := K) ι ▸
    continuous_polynomialMap_affineZariski (fun j ↦ MvPolynomial.X (ι j))

/-- Preimages of Zariski-constructible sets under coordinate restriction `x ↦ x ∘ ι` are
Zariski-constructible. -/
theorem isConstructible_affineZariski_preimage_precomp [Finite σ] (ι : τ → σ) {T : Set (τ → K)}
    (hT : @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ) T) :
    @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ)
      ((fun x : σ → K ↦ x ∘ ι) ⁻¹' T) :=
  precomp_eq_polynomialMap (K := K) ι ▸
    isConstructible_affineZariski_preimage_polynomialMap (fun j ↦ MvPolynomial.X (ι j)) hT

/-- Images of Zariski-constructible sets under coordinate restriction `x ↦ x ∘ ι` are
Zariski-constructible over an algebraically closed field `K` and finite coordinate types. -/
theorem isConstructible_affineZariski_image_precomp [IsAlgClosed K] [Finite σ] [Finite τ]
    (ι : τ → σ) {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S) :
    @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ)
      ((fun x : σ → K ↦ x ∘ ι) '' S) :=
  precomp_eq_polynomialMap (K := K) ι ▸
    isConstructible_affineZariski_image_polynomialMap (fun j ↦ MvPolynomial.X (ι j)) hS

end Chevalley

/-! ### Countable-subfield specialization and nested constructible intersections -/

section NestedIntersection

private lemma countable_subfield_closure {K : Type*} [Field K] {C : Set K} (hC : C.Countable) :
    Countable (Subfield.closure C) := by
  let step : Set K → Set K := fun A ↦
    A ∪ (fun p : K × K ↦ p.1 + p.2) '' (A ×ˢ A) ∪
      (fun p : K × K ↦ p.1 * p.2) '' (A ×ˢ A) ∪ Neg.neg '' A ∪ Inv.inv '' A
  let A : ℕ → Set K := Nat.rec (C ∪ {0, 1}) (fun _ s ↦ step s)
  have hmono : Monotone A := monotone_nat_of_le_succ fun _ _ hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hA_count : ∀ n, (A n).Countable := fun n ↦ by
    induction n with
    | zero => exact hC.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ _ ih =>
      exact (((ih.union ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union
        (ih.image _)).union (ih.image _)
  let U : Subfield K :=
    { carrier := ⋃ n, A n
      zero_mem' := Set.mem_iUnion.2 ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.2 ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := fun ha hb ↦ let ⟨m, hm⟩ := Set.mem_iUnion.1 ha; let ⟨n, hn⟩ := Set.mem_iUnion.1 hb
        Set.mem_iUnion.2 ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr
          ⟨(_, _), ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩)))⟩
      mul_mem' := fun ha hb ↦ let ⟨m, hm⟩ := Set.mem_iUnion.1 ha; let ⟨n, hn⟩ := Set.mem_iUnion.1 hb
        Set.mem_iUnion.2 ⟨max m n + 1, Or.inl (Or.inl (Or.inr
          ⟨(_, _), ⟨hmono (le_max_left m n) hm, hmono (le_max_right m n) hn⟩, rfl⟩))⟩
      neg_mem' := fun ha ↦ let ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        Set.mem_iUnion.2 ⟨m + 1, Or.inl (Or.inr ⟨_, hm, rfl⟩)⟩
      inv_mem' := fun _ ha ↦ let ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        Set.mem_iUnion.2 ⟨m + 1, Or.inr ⟨_, hm, rfl⟩⟩ }
  have hCU : (Subfield.closure C : Set K) ⊆ ⋃ n, A n :=
    Subfield.closure_le (t := U) |>.2 fun _ hx ↦ Set.mem_iUnion.2 ⟨0, Or.inl hx⟩
  exact ((Set.countable_iUnion hA_count).mono hCU).to_subtype

private lemma exists_map_subfield_eq {K σ : Type*} [Field K] (F : Subfield K)
    (p : MvPolynomial σ K) (hp : ∀ d ∈ p.support, p.coeff d ∈ F) :
    ∃ q : MvPolynomial σ F, MvPolynomial.map F.subtype q = p := by
  classical
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial d ⟨p.coeff d, if hd : d ∈ p.support then hp d hd
      else by rw [MvPolynomial.notMem_support_iff.1 hd]; exact F.zero_mem⟩, ?_⟩
  rw [map_sum]; conv_rhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [MvPolynomial.map_monomial]; simp

private lemma nonempty_algHom_of_countable_of_uncountable_isAlgClosed.{u, v, w}
    {F : Type u} {L : Type v} {K : Type w} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] [IsAlgClosed K] [Countable L] [Uncountable K] :
    Nonempty (L →ₐ[F] K) := by
  have _ : Countable F := Function.Injective.countable (algebraMap F L).injective
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' F L
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' F K
  have _ : Countable κ := Function.Injective.countable hw.1.injective
  have hF_card : #F ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hK_card : ℵ₀ < #K := Cardinal.aleph0_lt_mk_iff.2 ‹Uncountable K›
  have hι_card : Cardinal.lift.{w} #K = Cardinal.lift.{w} #ι :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt v hv hF_card hK_card
  have hκ_le_ι : Cardinal.lift.{w} #κ ≤ Cardinal.lift.{v} #ι := by
    have h1 : Cardinal.lift.{w} #κ ≤ ℵ₀ := by simp
    have h2 : ℵ₀ < Cardinal.lift.{v} #ι := by
      rw [← Cardinal.lift_injective hι_card]
      simp [hK_card]
    exact h1.trans h2.le
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 hκ_le_ι
  have hve : AlgebraicIndependent F (v ∘ e) := hv.1.comp e e.injective
  let A : Subalgebra F L := Algebra.adjoin F (Set.range w)
  let ψ : A →ₐ[F] K := (MvPolynomial.aeval (v ∘ e)).comp hw.1.aevalEquiv.symm.toAlgHom
  have hψ_inj : Function.Injective ψ :=
    (show Function.Injective (MvPolynomial.aeval (R := F) (v ∘ e)) from hve).comp
      hw.1.aevalEquiv.symm.injective
  let _ : Algebra A K := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower F A K := IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  have _ : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 hψ_inj
  have _ : Algebra.IsAlgebraic A L := hw.isAlgebraic
  exact ⟨(IsAlgClosed.lift : L →ₐ[A] K).restrictScalars F⟩

private lemma exists_nonvanishing_poly_of_dense_isConstructible {K σ : Type*} [Field K] [Finite σ]
    {Z W D : Set (σ → K)} (hWsub : W ⊆ Z)
    (hWopen_in : ∃ V : Set (σ → K),
      @IsOpen (σ → K) (affineZariskiTopology K σ) V ∧ (V ∩ Z).Nonempty ∧ V ∩ Z ⊆ W)
    (hDsub : D ⊆ Z) (hDdense : @closure (σ → K) (affineZariskiTopology K σ) D = Z)
    (hDcons : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) D) :
    ∃ g : MvPolynomial σ K, g ∉ MvPolynomial.vanishingIdeal K W ∧
      ∀ x ∈ W, MvPolynomial.aeval x g ≠ 0 → x ∈ D := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hrel_cons : Topology.IsConstructible (Subtype.val ⁻¹' D : Set Z) :=
    hDcons.preimage continuous_subtype_val fun _ _ _ ↦ isRetrocompact_of_noetherianSpace _
  have hrel_dense : Dense (Subtype.val ⁻¹' D : Set Z) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hDsub, hDdense]
  obtain ⟨U, hUopen, hUeq⟩ :=
    isOpen_induced_iff.1 (isOpen_interior (s := (Subtype.val ⁻¹' D : Set Z)))
  obtain ⟨V, hVopen, ⟨x₀, hx₀V, hx₀Z⟩, hVZ_sub⟩ := hWopen_in
  obtain ⟨⟨x, hxZ⟩, hxV, hx_int⟩ := (hrel_cons.dense_interior hrel_dense).inter_open_nonempty
    (Subtype.val ⁻¹' V) (hVopen.preimage continuous_subtype_val) ⟨⟨x₀, hx₀Z⟩, hx₀V⟩
  have hxU : x ∈ U := show (⟨x, hxZ⟩ : Z) ∈ Subtype.val ⁻¹' U from hUeq.symm ▸ hx_int
  obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.1 hUopen
  have hx_not_zero : x ∉ MvPolynomial.zeroLocus K I := by rw [hI]; exact not_not.2 hxU
  rw [MvPolynomial.mem_zeroLocus_iff] at hx_not_zero
  push Not at hx_not_zero
  obtain ⟨g, hgI, hgx⟩ := hx_not_zero
  refine ⟨g, fun hgW ↦ hgx (hgW x (hVZ_sub ⟨hxV, hxZ⟩)), fun y hyW hgy ↦ ?_⟩
  have hyU : y ∈ U := by
    by_contra hy_notU
    exact hgy ((hI.symm ▸ hy_notU : y ∈ MvPolynomial.zeroLocus K I) g hgI)
  have hy_int : (⟨y, hWsub hyW⟩ : Z) ∈ interior (Subtype.val ⁻¹' D : Set Z) := by
    rw [← hUeq]; exact hyU
  exact interior_subset (s := (Subtype.val ⁻¹' D : Set Z)) hy_int

private lemma exists_irreducible_component_open_cut {K σ : Type*} [Field K] [Finite σ]
    {Z₀ : Set (σ → K)} (hZclosed : @IsClosed (σ → K) (affineZariskiTopology K σ) Z₀)
    (hZne : Z₀.Nonempty) :
    ∃ W : Set (σ → K), @IsClosed (σ → K) (affineZariskiTopology K σ) W ∧
      @IsIrreducible (σ → K) (affineZariskiTopology K σ) W ∧ W ⊆ Z₀ ∧
      ∃ V : Set (σ → K), @IsOpen (σ → K) (affineZariskiTopology K σ) V ∧
        (V ∩ Z₀).Nonempty ∧ V ∩ Z₀ ⊆ W := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  obtain ⟨S, hSfin, hSclosed, hSirr, hSanti, hZ₀_eq⟩ :=
    TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace hZclosed
  obtain ⟨x, hx⟩ := hZne
  obtain ⟨W, hWS, _⟩ := Set.mem_sUnion.1 (hZ₀_eq ▸ hx)
  have hWsub : W ⊆ Z₀ := by rw [hZ₀_eq]; exact Set.subset_sUnion_of_mem hWS
  have hrest_fin : (S \ {W}).Finite := hSfin.subset (Set.sdiff_subset (t := {W}))
  let restF : Finset (Set (σ → K)) := hrest_fin.toFinset
  have hrestF : (restF : Set (Set (σ → K))) = S \ {W} := hrest_fin.coe_toFinset
  have hrest_closed : IsClosed (⋃₀ (restF : Set (Set (σ → K)))) :=
    restF.finite_toSet.isClosed_sUnion fun T hT ↦ hSclosed T ((hrestF ▸ hT).1)
  refine ⟨W, hSclosed W hWS, hSirr W hWS, hWsub,
    (⋃₀ (restF : Set (Set (σ → K))))ᶜ, hrest_closed.isOpen_compl, ?_, ?_⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hWcov : W ⊆ ⋃₀ (restF : Set (Set (σ → K))) := fun x hxW ↦ by
      by_contra hxrest
      have : x ∈ (⋃₀ (restF : Set (Set (σ → K))))ᶜ ∩ Z₀ := ⟨hxrest, hWsub hxW⟩
      rw [hempty] at this; exact this
    obtain ⟨T, hTrest, hWT⟩ := isIrreducible_iff_sUnion_isClosed.1 (hSirr W hWS) restF
      (fun T hT ↦ hSclosed T ((by rwa [← hrestF] : T ∈ S \ {W}).1)) hWcov
    have hTmem : T ∈ S \ {W} := by rwa [← hrestF]
    exact hTmem.2 (hSanti.eq hWS hTmem.1 hWT).symm
  · grind

private lemma exists_injective_algHom_of_countable.{u, v, w}
    {F : Type u} {R₀ : Type v} {K : Type w} [Field F] [CommRing R₀] [IsDomain R₀] [Algebra F R₀]
    [Countable R₀] [Field K] [Algebra F K] [IsAlgClosed K] [Uncountable K] :
    ∃ φ : R₀ →ₐ[F] K, Function.Injective φ := by
  let L := FractionRing R₀
  have _ : Countable L :=
    (show Function.Surjective (fun p : R₀ × nonZeroDivisors R₀ ↦ IsLocalization.mk' L p.1 p.2) from
      fun z ↦ let ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) z
        ⟨(a, b), h⟩).countable
  obtain ⟨φ⟩ := nonempty_algHom_of_countable_of_uncountable_isAlgClosed (F := F) (L := L) (K := K)
  exact ⟨φ.comp (IsScalarTower.toAlgHom F R₀ L), φ.injective.comp (IsFractionRing.injective R₀ L)⟩

private lemma exists_point_zeroLocus_nonvanishing_of_subfield {K σ : Type*} [Field K]
    [IsAlgClosed K] [Uncountable K] [Finite σ] (F : Subfield K) [Countable F]
    (P : Ideal (MvPolynomial σ K)) (hP : P.IsPrime)
    (S_P : Finset (MvPolynomial σ K)) (hSP : Ideal.span (S_P : Set _) = P)
    (hp_pull : ∀ p ∈ S_P, ∃ p₀ : MvPolynomial σ F, MvPolynomial.map F.subtype p₀ = p)
    (g : ℕ → MvPolynomial σ K) (hg : ∀ k, g k ∉ P)
    (hg_pull : ∀ k, ∃ g₀ : MvPolynomial σ F, MvPolynomial.map F.subtype g₀ = g k) :
    ∃ x ∈ MvPolynomial.zeroLocus K P, ∀ k, MvPolynomial.aeval x (g k) ≠ 0 := by
  let ιF : MvPolynomial σ F →+* MvPolynomial σ K := MvPolynomial.map F.subtype
  let P₀ : Ideal (MvPolynomial σ F) := P.comap ιF
  have _ : P₀.IsPrime := hP.comap ιF
  have _ : Countable (MvPolynomial σ F) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max_lift.trans (max_le (max_le (by simp) (by simp)) le_rfl)
  have _ : Countable (MvPolynomial σ F ⧸ P₀) :=
    Function.Surjective.countable Ideal.Quotient.mk_surjective
  obtain ⟨φ, hφ_inj⟩ := exists_injective_algHom_of_countable
    (F := F) (R₀ := MvPolynomial σ F ⧸ P₀) (K := K)
  let ψ : MvPolynomial σ F →ₐ[F] K := φ.comp (Ideal.Quotient.mkₐ F P₀)
  let x : σ → K := fun i ↦ ψ (MvPolynomial.X i)
  have haeval_map : ∀ q : MvPolynomial σ F, MvPolynomial.aeval x (ιF q) = ψ q := fun q ↦ by
    let lhs : MvPolynomial σ F →ₐ[F] K :=
      ((MvPolynomial.aeval (R := K) x).restrictScalars F).comp
        (MvPolynomial.mapAlgHom (Algebra.ofId F K))
    exact congrArg (· q) (show lhs = ψ by ext i; simp [lhs, x])
  refine ⟨x, ?_, fun j ↦ ?_⟩
  · rw [← hSP, MvPolynomial.zeroLocus_span]
    intro p hp
    obtain ⟨p₀, rfl⟩ := hp_pull p hp
    rw [haeval_map]
    have hp₀ : p₀ ∈ P₀ := by change ιF p₀ ∈ P; rw [← hSP]; exact Ideal.subset_span hp
    simp only [ψ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      (Ideal.Quotient.eq_zero_iff_mem).2 hp₀, map_zero]
  · obtain ⟨g₀, hg₀⟩ := hg_pull j
    rw [← hg₀, haeval_map]
    simp only [ψ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hmk_ne : Ideal.Quotient.mk P₀ g₀ ≠ 0 :=
      fun h ↦ hg j (hg₀ ▸ ((Ideal.Quotient.eq_zero_iff_mem).1 h : g₀ ∈ P₀))
    exact fun h ↦ hmk_ne (hφ_inj (h.trans (map_zero φ).symm))

private lemma exists_point_zeroLocus_nonvanishing_seq {K σ : Type*} [Field K] [IsAlgClosed K]
    [Uncountable K] [Finite σ] (P : Ideal (MvPolynomial σ K)) (hP : P.IsPrime)
    (g : ℕ → MvPolynomial σ K) (hg : ∀ k, g k ∉ P) :
    ∃ x ∈ MvPolynomial.zeroLocus K P, ∀ k, MvPolynomial.aeval x (g k) ≠ 0 := by
  obtain ⟨S_P, hSP⟩ := IsNoetherian.noetherian P
  let C : Set K :=
    (⋃ p ∈ (S_P : Set (MvPolynomial σ K)), (fun d ↦ p.coeff d) '' (p.support : Set (σ →₀ ℕ))) ∪
      (⋃ k : ℕ, (fun d ↦ (g k).coeff d) '' ((g k).support : Set (σ →₀ ℕ)))
  have hC_count : C.Countable :=
    (S_P.finite_toSet.countable.biUnion fun p _ ↦ (p.support.finite_toSet.image _).countable).union
      (Set.countable_iUnion fun k ↦ ((g k).support.finite_toSet.image _).countable)
  have _ : Countable (Subfield.closure C) := countable_subfield_closure hC_count
  exact exists_point_zeroLocus_nonvanishing_of_subfield (Subfield.closure C) P hP S_P hSP
    (fun p hp ↦ exists_map_subfield_eq _ p fun d hd ↦
      Subfield.subset_closure (Or.inl (Set.mem_biUnion hp ⟨d, hd, rfl⟩)))
    g hg
    (fun k ↦ exists_map_subfield_eq _ (g k) fun d hd ↦
      Subfield.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨k, d, hd, rfl⟩)))

/-- **Nested Constructible Intersection Theorem**: Let `K` be an uncountable algebraically closed
field and `σ` a finite coordinate index type. Every antitone sequence `D : ℕ → Set (σ → K)` of
nonempty Zariski-constructible sets has nonempty intersection `⋂ j, D j`. -/
theorem nonempty_iInter_of_antitone_isConstructible_affineZariski
    {K σ : Type*} [Field K] [IsAlgClosed K] [Uncountable K] [Finite σ]
    {D : ℕ → Set (σ → K)} (hanti : Antitone D) (hne : ∀ j, (D j).Nonempty)
    (hcons : ∀ j, @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) (D j)) :
    (⋂ j, D j).Nonempty := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let Zseq : ℕ → Closeds (σ → K) := fun j ↦ ⟨closure (D j), isClosed_closure⟩
  have hZanti : Antitone Zseq := fun _ _ hij ↦ closure_mono (hanti hij)
  obtain ⟨_, ⟨j₀, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range Zseq) ⟨Zseq 0, 0, rfl⟩
  let Z₀ : Set (σ → K) := closure (D j₀)
  have hZstab : ∀ j, j₀ ≤ j → closure (D j) = Z₀ := fun j hj ↦
    congrArg SetLike.coe (eq_of_le_of_not_lt (hZanti hj) (hmin (Zseq j) ⟨j, rfl⟩))
  obtain ⟨W, hWclosed, hWirr, hWsub, hWopen_in⟩ := exists_irreducible_component_open_cut
    (isClosed_closure (s := D j₀)) ((hne j₀).mono subset_closure)
  let P : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K W
  have hW_eq_zero : MvPolynomial.zeroLocus K P = W := by
    rw [← MvPolynomial.zariskiClosure_apply, isClosed_affineZariski_iff_zariskiClosure.1 hWclosed]
  choose g hg_notP hg_mem using fun k : ℕ ↦
    exists_nonvanishing_poly_of_dense_isConstructible hWsub hWopen_in
      ((hanti (Nat.le_add_right j₀ k)).trans subset_closure)
      (hZstab (j₀ + k) (Nat.le_add_right j₀ k)) (hcons (j₀ + k))
  obtain ⟨x, hxP, hxg⟩ := exists_point_zeroLocus_nonvanishing_seq P
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hWirr) g hg_notP
  exact ⟨x, Set.mem_iInter.2 fun j ↦
    hanti (Nat.le_add_left j j₀) (hg_mem j x (hW_eq_zero ▸ hxP) (hxg j))⟩

end NestedIntersection

/-! ### Countable inverse systems of Zariski-constructible affine sets -/

section InverseSystem

variable {ι : ℕ → Type*}

/-- Composed index transition map `ι i → ι j` for `i ≤ j`, obtained by iterating a step family
`f : ∀ i, ι i → ι (i + 1)`. -/
def affineTransitionIndex (f : ∀ i, ι i → ι (i + 1)) : ∀ {i j : ℕ}, i ≤ j → ι i → ι j
  | i, j, h =>
    if hEq : i = j then hEq ▸ id
    else match j, h, hEq with
      | 0, h, hEq => absurd (Nat.eq_zero_of_le_zero h) hEq
      | j + 1, h, hEq =>
        f j ∘ affineTransitionIndex f (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hEq))

@[simp]
theorem affineTransitionIndex_refl (f : ∀ i, ι i → ι (i + 1)) (i : ℕ) :
    affineTransitionIndex f (le_refl i) = id := by simp [affineTransitionIndex]

theorem affineTransitionIndex_succ_right (f : ∀ i, ι i → ι (i + 1)) {i j : ℕ} (h : i ≤ j) :
    affineTransitionIndex f (Nat.le_succ_of_le h) = f j ∘ affineTransitionIndex f h := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  rw [affineTransitionIndex]; simp [hne]

@[simp]
theorem affineTransitionIndex_succ (f : ∀ i, ι i → ι (i + 1)) (i : ℕ) :
    affineTransitionIndex f (Nat.le_succ i) = f i := by
  rw [affineTransitionIndex_succ_right f (le_refl i), affineTransitionIndex_refl]; rfl

theorem affineTransitionIndex_trans (f : ∀ i, ι i → ι (i + 1)) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    affineTransitionIndex f (hij.trans hjk) =
      affineTransitionIndex f hjk ∘ affineTransitionIndex f hij := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hjk; obtain rfl := Nat.eq_zero_of_le_zero hij; simp
  | succ k ih =>
    by_cases hjk_eq : j = k + 1
    · subst hjk_eq; simp
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjk hjk_eq)
      rw [affineTransitionIndex_succ_right f (hij.trans hjk'),
        affineTransitionIndex_succ_right f hjk', ih hjk']; rfl

variable (K : Type*)

/-- Coordinate projection `(ι j → K) → (ι i → K)` induced by `affineTransitionIndex f h` for
`i ≤ j`. -/
def affineTransition (f : ∀ i, ι i → ι (i + 1)) {i j : ℕ} (h : i ≤ j) : (ι j → K) → (ι i → K) :=
  fun x ↦ x ∘ affineTransitionIndex f h

@[simp, grind =]
theorem affineTransition_apply (f : ∀ i, ι i → ι (i + 1)) {i j : ℕ} (h : i ≤ j)
    (x : ι j → K) (a : ι i) : affineTransition K f h x a = x (affineTransitionIndex f h a) := rfl

@[simp]
theorem affineTransition_refl (f : ∀ i, ι i → ι (i + 1)) (i : ℕ) (x : ι i → K) :
    affineTransition K f (le_refl i) x = x := by ext a; simp

@[simp]
theorem affineTransition_succ (f : ∀ i, ι i → ι (i + 1)) (i : ℕ) (x : ι (i + 1) → K) :
    affineTransition K f (Nat.le_succ i) x = x ∘ f i := by ext a; simp

theorem affineTransition_trans (f : ∀ i, ι i → ι (i + 1)) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (x : ι k → K) :
    affineTransition K f (hij.trans hjk) x =
      affineTransition K f hij (affineTransition K f hjk x) := by
  ext a; simp [affineTransitionIndex_trans f hij hjk]

/-- The stabilized image `Z^{∞, i} = ⋂_{j ≥ i} π_{j, i}(Z_j)` at level `i` of a countable inverse
system of subsets `Z i ⊆ ι i → K` under coordinate projections induced by `f`. -/
def stabilizedAffineImage (f : ∀ i, ι i → ι (i + 1)) (Z : ∀ i, Set (ι i → K)) (i : ℕ) :
    Set (ι i → K) :=
  ⋂ (j : ℕ) (h : i ≤ j), affineTransition K f h '' Z j

@[simp, grind =]
theorem mem_stabilizedAffineImage_iff {f : ∀ i, ι i → ι (i + 1)} {Z : ∀ i, Set (ι i → K)}
    {i : ℕ} {x : ι i → K} :
    x ∈ stabilizedAffineImage K f Z i ↔ ∀ j (h : i ≤ j), x ∈ affineTransition K f h '' Z j := by
  simp [stabilizedAffineImage]

theorem stabilizedAffineImage_subset (f : ∀ i, ι i → ι (i + 1)) (Z : ∀ i, Set (ι i → K)) (i : ℕ) :
    stabilizedAffineImage K f Z i ⊆ Z i := fun _ hx ↦ by
  simpa using (mem_stabilizedAffineImage_iff (K := K)).1 hx i (le_refl i)

private lemma affineTransition_image_subset_of_compat {f : ∀ i, ι i → ι (i + 1)}
    {Z : ∀ i, Set (ι i → K)}
    (hcompat : ∀ i, (fun x : ι (i + 1) → K ↦ x ∘ f i) '' Z (i + 1) ⊆ Z i)
    {i j : ℕ} (h : i ≤ j) : affineTransition K f h '' Z j ⊆ Z i := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij; simp
    · have hij' : i ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hij)
      rintro _ ⟨x, hx, rfl⟩
      rw [affineTransition_trans K f hij' (Nat.le_succ j) x, affineTransition_succ]
      exact ih hij' ⟨x ∘ f j, hcompat j ⟨x, hx, rfl⟩, rfl⟩

private lemma affineTransition_image_antitone {f : ∀ i, ι i → ι (i + 1)}
    {Z : ∀ i, Set (ι i → K)}
    (hcompat : ∀ i, (fun x : ι (i + 1) → K ↦ x ∘ f i) '' Z (i + 1) ⊆ Z i) (i : ℕ) :
    Antitone (fun k : ℕ ↦ affineTransition K f (Nat.le_add_right i k) '' Z (i + k)) := by
  intro k₁ k₂ hk _ ⟨x, hx, hEq⟩
  subst hEq
  have h12 : i + k₁ ≤ i + k₂ := Nat.add_le_add_left hk i
  rw [affineTransition_trans K f (Nat.le_add_right i k₁) h12 x]
  exact ⟨affineTransition K f h12 x,
    affineTransition_image_subset_of_compat K hcompat h12 ⟨x, hx, rfl⟩, rfl⟩

/-- Every stabilized image `stabilizedAffineImage K f Z i` in a countable inverse system of
nonempty Zariski-constructible sets over an uncountable algebraically closed field `K` is
nonempty. -/
theorem stabilizedAffineImage_nonempty [Field K] [IsAlgClosed K] [Uncountable K]
    [∀ i, Finite (ι i)] {f : ∀ i, ι i → ι (i + 1)} {Z : ∀ i, Set (ι i → K)}
    (hne : ∀ i, (Z i).Nonempty)
    (hcons : ∀ i, @Topology.IsConstructible (ι i → K) (affineZariskiTopology K (ι i)) (Z i))
    (hcompat : ∀ i, (fun x : ι (i + 1) → K ↦ x ∘ f i) '' Z (i + 1) ⊆ Z i) (i : ℕ) :
    (stabilizedAffineImage K f Z i).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_iInter_of_antitone_isConstructible_affineZariski
    (affineTransition_image_antitone K hcompat i)
    (fun k ↦ (hne (i + k)).image _)
    (fun k ↦ isConstructible_affineZariski_image_precomp
      (affineTransitionIndex f (Nat.le_add_right i k)) (hcons (i + k)))
  refine ⟨x, (mem_stabilizedAffineImage_iff (K := K)).2 fun j hij ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact Set.mem_iInter.1 hx k

/-- Surjectivity of step projections between stabilized images: over an uncountable algebraically
closed field `K`, `(fun x ↦ x ∘ f i) '' stabilizedAffineImage K f Z (i + 1) =
stabilizedAffineImage K f Z i`. -/
theorem image_precomp_stabilizedAffineImage [Field K] [IsAlgClosed K] [Uncountable K]
    [∀ i, Finite (ι i)] {f : ∀ i, ι i → ι (i + 1)} {Z : ∀ i, Set (ι i → K)}
    (hcons : ∀ i, @Topology.IsConstructible (ι i → K) (affineZariskiTopology K (ι i)) (Z i))
    (hcompat : ∀ i, (fun x : ι (i + 1) → K ↦ x ∘ f i) '' Z (i + 1) ⊆ Z i) (i : ℕ) :
    (fun x : ι (i + 1) → K ↦ x ∘ f i) '' stabilizedAffineImage K f Z (i + 1) =
      stabilizedAffineImage K f Z i := by
  let _ : TopologicalSpace (ι (i + 1) → K) := affineZariskiTopology K (ι (i + 1))
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_stabilizedAffineImage_iff]
    intro j hij
    by_cases hEq : i = j
    · subst hEq; simpa using hcompat i ⟨y, stabilizedAffineImage_subset K f Z (i + 1) hy, rfl⟩
    · have hij' : i + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hij hEq)
      obtain ⟨z, hz, rfl⟩ := (mem_stabilizedAffineImage_iff (K := K)).1 hy j hij'
      exact ⟨z, hz, by
        rw [affineTransition_trans K f (Nat.le_succ i) hij' z, affineTransition_succ]⟩
  · intro hx
    let F : ℕ → Set (ι (i + 1) → K) := fun k ↦
      ((fun y : ι (i + 1) → K ↦ y ∘ f i) ⁻¹' {x}) ∩
        (affineTransition K f (Nat.le_add_right (i + 1) k) '' Z (i + 1 + k))
    have hFanti : Antitone F := fun _ _ hk ↦
      Set.inter_subset_inter_right _ (affineTransition_image_antitone K hcompat (i + 1) hk)
    have hFne : ∀ k, (F k).Nonempty := fun k ↦ by
      obtain ⟨z, hz, hzx⟩ := (mem_stabilizedAffineImage_iff (K := K)).1 hx (i + 1 + k) (by lia)
      refine ⟨affineTransition K f (Nat.le_add_right (i + 1) k) z, ?_, ⟨z, hz, rfl⟩⟩
      change affineTransition K f (Nat.le_add_right (i + 1) k) z ∘ f i = x
      rw [← affineTransition_succ K f i,
        ← affineTransition_trans K f (Nat.le_succ i) (Nat.le_add_right (i + 1) k) z]
      exact hzx
    have hFcons : ∀ k, @Topology.IsConstructible (ι (i + 1) → K)
        (affineZariskiTopology K (ι (i + 1))) (F k) := fun k ↦
      (isConstructible_affineZariski_preimage_precomp (f i)
        (isConstructible_affineZariski_singleton x)).inter
        (isConstructible_affineZariski_image_precomp
          (affineTransitionIndex f (Nat.le_add_right (i + 1) k)) (hcons (i + 1 + k)))
    obtain ⟨y, hy⟩ :=
      nonempty_iInter_of_antitone_isConstructible_affineZariski hFanti hFne hFcons
    refine ⟨y, (mem_stabilizedAffineImage_iff (K := K)).2 fun j hij ↦ ?_, (Set.mem_iInter.1 hy 0).1⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact (Set.mem_iInter.1 hy k).2

/-- **Inverse-System Compatible-Thread Theorem**: Given a countable inverse system of nonempty
Zariski-constructible subsets `Z i ⊆ ι i → K` over an uncountable algebraically closed field `K`
(with finite `ι i`) compatible with coordinate projections `x ↦ x ∘ f i`, there exists a compatible
sequence `z : ∀ i, ι i → K` with `z i ∈ Z i` and `z (i + 1) ∘ f i = z i` for all `i`. -/
theorem exists_compatible_seq_of_isConstructible_affineZariski [Field K] [IsAlgClosed K]
    [Uncountable K] [∀ i, Finite (ι i)] {f : ∀ i, ι i → ι (i + 1)} {Z : ∀ i, Set (ι i → K)}
    (hne : ∀ i, (Z i).Nonempty)
    (hcons : ∀ i, @Topology.IsConstructible (ι i → K) (affineZariskiTopology K (ι i)) (Z i))
    (hcompat : ∀ i, (fun x : ι (i + 1) → K ↦ x ∘ f i) '' Z (i + 1) ⊆ Z i) :
    ∃ z : ∀ i, ι i → K, (∀ i, z i ∈ Z i) ∧ (∀ i, z (i + 1) ∘ f i = z i) := by
  have hne0 := stabilizedAffineImage_nonempty K hne hcons hcompat 0
  have hlift : ∀ i (x : stabilizedAffineImage K f Z i),
      ∃ y : stabilizedAffineImage K f Z (i + 1), y.1 ∘ f i = x.1 := fun i ⟨x, hx⟩ ↦ by
    rw [← image_precomp_stabilizedAffineImage K hcons hcompat i] at hx
    obtain ⟨y, hy, hyx⟩ := hx; exact ⟨⟨y, hy⟩, hyx⟩
  let seq : ∀ i, stabilizedAffineImage K f Z i :=
    Nat.rec ⟨hne0.choose, hne0.choose_spec⟩ fun i prev ↦ (hlift i prev).choose
  exact ⟨fun i ↦ (seq i).1, fun i ↦ stabilizedAffineImage_subset K f Z i (seq i).2,
    fun i ↦ (hlift i (seq i)).choose_spec⟩

end InverseSystem

end AlgebraicGeometry
