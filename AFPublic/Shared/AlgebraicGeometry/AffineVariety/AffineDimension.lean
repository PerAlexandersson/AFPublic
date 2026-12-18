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
public import Mathlib.Topology.JacobsonSpace

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.PolynomialImageDim

import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineDimensionFiber
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.KrullDimension.ClosedCover
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.BorelOrbit

/-!
# Dimension of closed and constructible affine varieties

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/AffineDimension.lean`,
commit `73c76b4` (google-deepmind/formal-papers, Apache-2.0). Imports are rewritten,
`lia` is replaced by `lia`, and unused Jacobian-smoothness, product, and witness
sections are omitted. Preimage monotonicity uses an explicit subtype inclusion.
These results supply coordinate-ring dimension and finite-fiber
invariance for the LR finiteness companion, §prelim and `local-lemma-2`.

## Main declarations

* `topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed`: coordinate-ring dimension.
* `topologicalKrullDim_zariskiClosure_of_isLocallyClosed` and
  `topologicalKrullDim_zariskiClosure_of_isConstructible`: invariance under closure.
* `topologicalKrullDim_image_eq_of_finite_fibers`: finite-fiber dimension invariance.
-/

public section

open Order Set TopologicalSpace Topology

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Jacobson closed points, coordinate rings, and locally closed invariance -/

section JacobsonAndClosedSets

/-- In any Jacobson space `X`, `closedPoints X` has the same Krull dimension as `X`. -/
theorem topologicalKrullDim_closedPoints_eq {X : Type*} [TopologicalSpace X] [JacobsonSpace X] :
    topologicalKrullDim (closedPoints X) = topologicalKrullDim X := by
  refine le_antisymm IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le ?_
  let f : IrreducibleCloseds X → IrreducibleCloseds (closedPoints X) := fun C ↦
    { carrier := Subtype.val ⁻¹' (C : Set X)
      isIrreducible' := by
        refine ⟨?_, fun U' V' hU' hV' hCU' hCV' ↦ ?_⟩
        · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hsub : (C : Set X) ∩ closedPoints X = ∅ := by
            ext x; exact ⟨fun ⟨hxC, hxc⟩ ↦ Set.notMem_empty (⟨x, hxc⟩ : closedPoints X)
              (hempty ▸ (hxC : (⟨x, hxc⟩ : closedPoints X) ∈ Subtype.val ⁻¹' (C : Set X))),
              False.elim⟩
          exact C.isIrreducible.nonempty.ne_empty
            (by rw [← JacobsonSpace.closure_inter_closedPoints C.isClosed, hsub, closure_empty])
        · obtain ⟨U, hU, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hU'
          obtain ⟨V, hV, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hV'
          obtain ⟨⟨x, _⟩, hxC, hxU⟩ := hCU'; obtain ⟨⟨y, _⟩, hyC, hyV⟩ := hCV'
          obtain ⟨z, hzC, hzU, hzV⟩ := C.isIrreducible.isPreirreducible U V hU hV
            ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
          have hz_cl : z ∈ closure ((C : Set X) ∩ closedPoints X) :=
            (JacobsonSpace.closure_inter_closedPoints C.isClosed).symm ▸ hzC
          obtain ⟨w, ⟨hwU, hwV⟩, hwC, hwc⟩ :=
            mem_closure_iff.1 hz_cl (U ∩ V) (hU.inter hV) ⟨hzU, hzV⟩
          exact ⟨⟨w, hwc⟩, hwC, hwU, hwV⟩
      isClosed' := C.isClosed.preimage continuous_subtype_val }
  refine Order.krullDim_le_of_strictMono f fun C₁ C₂ hlt ↦
    lt_of_le_of_ne (show f C₁ ≤ f C₂ from fun x hx ↦ hlt.le hx) fun heq ↦ hlt.ne ?_
  have himg (D : IrreducibleCloseds X) :
      Subtype.val '' (f D : Set (closedPoints X)) = (D : Set X) ∩ closedPoints X := by
    ext x; simp only [Set.mem_image, Subtype.exists, Set.mem_inter_iff, mem_closedPoints_iff, f]
    exact ⟨fun ⟨y, hy, hyD, hyx⟩ ↦ hyx ▸ ⟨hyD, hy⟩, fun ⟨hxD, hxc⟩ ↦ ⟨x, hxc, hxD, rfl⟩⟩
  apply IrreducibleCloseds.ext
  rw [← JacobsonSpace.closure_inter_closedPoints C₁.isClosed,
    ← JacobsonSpace.closure_inter_closedPoints C₂.isClosed, ← himg C₁, ← himg C₂, heq]

private lemma jacobsonSpace_of_isLocallyClosed {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {S : Set X} (hS : IsLocallyClosed S) : JacobsonSpace S := by
  rw [jacobsonSpace_iff_locallyClosed]; intro Z hZne hZ
  have hSrange : IsLocallyClosed (Set.range (Subtype.val : S → X)) := by
    simpa [Subtype.range_coe] using hS
  obtain ⟨_, ⟨z, hzZ, rfl⟩, hyc⟩ := nonempty_inter_closedPoints (hZne.image Subtype.val)
    (hZ.image IsEmbedding.subtypeVal.isInducing hSrange)
  refine ⟨z, hzZ, ?_⟩; rw [mem_closedPoints_iff] at hyc ⊢
  have hpre : (Subtype.val : S → X) ⁻¹' {z.1} = ({z} : Set S) := by ext w; simp [Subtype.ext_iff]
  exact hpre ▸ hyc.preimage continuous_subtype_val

private lemma preimage_closedPoints_of_isLocallyClosed {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {S : Set X} (hS : IsLocallyClosed S) :
    (Subtype.val : S → X) ⁻¹' closedPoints X = closedPoints S := by
  refine subset_antisymm (preimage_closedPoints_subset Subtype.val_injective continuous_subtype_val)
    fun x hx ↦ ?_
  rw [Set.mem_preimage, mem_closedPoints_iff]; apply isClosed_singleton_of_isLocallyClosed_singleton
  have hSrange : IsLocallyClosed (Set.range (Subtype.val : S → X)) := by
    simpa [Subtype.range_coe] using hS
  rw [← Set.image_singleton]
  exact (mem_closedPoints_iff.1 hx).isLocallyClosed.image IsEmbedding.subtypeVal.isInducing hSrange

/-- In any Jacobson space `X`, a locally closed subset `S ⊆ X` has the same topological Krull
dimension as `S ∩ closedPoints X`. -/
theorem topologicalKrullDim_inter_closedPoints_eq {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {S : Set X} (hS : IsLocallyClosed S) :
    topologicalKrullDim ↥(S ∩ closedPoints X) = topologicalKrullDim S := by
  have _ : JacobsonSpace S := jacobsonSpace_of_isLocallyClosed hS
  have hpre := IsEmbedding.subtypeVal (p := (· ∈ S)).topologicalKrullDim_preimage (closedPoints X)
  rw [Subtype.range_coe] at hpre
  have hswap :=
    (Homeomorph.setCongr (Set.inter_comm S (closedPoints X))).isHomeomorph.topologicalKrullDim_eq
  have hcp := (Homeomorph.setCongr (preimage_closedPoints_of_isLocallyClosed hS)).isHomeomorph
    |>.topologicalKrullDim_eq
  rw [hswap, ← hpre, hcp, topologicalKrullDim_closedPoints_eq]

private lemma topologicalKrullDim_closure_primeSpectrum_of_isLocallyClosed
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {S : Set (PrimeSpectrum A)} (hS : IsLocallyClosed S) :
    topologicalKrullDim (closure S) = topologicalKrullDim S := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  refine le_antisymm ?_
    (IsEmbedding.inclusion (subset_closure (s := S))).isInducing.topologicalKrullDim_le
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]; refine iSup_le fun C ↦ ?_
  let Z : Set (PrimeSpectrum A) := Subtype.val '' C.1
  have hZ : IsIrreducible Z := C.2.1.image _ continuous_subtype_val.continuousOn
  have hZc : IsClosed Z := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ C.2)
  have hd : Dense ((Subtype.val : closure S → PrimeSpectrum A) ⁻¹' S) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (subset_closure (s := S))]
  obtain ⟨V, hV, hVne, hVC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C.1 C.2
  obtain ⟨y, hyV, hyS⟩ := hd.inter_open_nonempty V hV hVne
  have hZU : (Z ∩ coborder S).Nonempty := ⟨y.1, ⟨y, hVC hyV, rfl⟩, subset_coborder hyS⟩
  have hsub : Z ∩ coborder S ⊆ S := by
    rintro x ⟨⟨z, _, rfl⟩, hx⟩
    have hz : z.1 ∈ coborder S ∩ closure S := ⟨hx, z.2⟩; rwa [coborder_inter_closure] at hz
  calc
    topologicalKrullDim C.1 = topologicalKrullDim Z :=
      IsEmbedding.subtypeVal.homeomorphImage C.1 |>.isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim ↥(Z ∩ coborder S) :=
      (TauCeti.topologicalKrullDim_inter_eq_of_finiteType K hZ hZc hS.isOpen_coborder hZU).symm
    _ ≤ topologicalKrullDim S := (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

private lemma preimage_pointToPoint_zeroLocus {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' PrimeSpectrum.zeroLocus (I : Set _) =
      MvPolynomial.zeroLocus K I := by
  ext x; simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    MvPolynomial.pointToPoint, MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1 (h hp),
    fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).2 (h p hp)⟩

private lemma topologicalKrullDim_preimage_pointToPoint_eq {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {S : Set (PrimeSpectrum (MvPolynomial σ K))}
    (hS : IsLocallyClosed S) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      topologicalKrullDim S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [isEmbedding_pointToPoint_affineZariski.topologicalKrullDim_preimage S,
    range_pointToPoint_eq_closedPoints]
  exact topologicalKrullDim_inter_closedPoints_eq hS

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, the Zariski Krull
dimension of `MvPolynomial.zeroLocus K I` equals `ringKrullDim (MvPolynomial σ K ⧸ I)`. -/
theorem topologicalKrullDim_zeroLocus_eq_ringKrullDim {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus K I}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ringKrullDim (MvPolynomial σ K ⧸ I) := by
  rw [← preimage_pointToPoint_zeroLocus I,
    topologicalKrullDim_preimage_pointToPoint_eq
      (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed,
    Ideal.topologicalKrullDim_zeroLocus]

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, the Zariski Krull
dimension of any Zariski-closed set `Z ⊆ σ → K` equals
`ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K Z)`. -/
theorem topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {Z : Set (σ → K)}
    (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z) :
    @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K Z) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hcl : MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K Z) = Z := by
    rw [← MvPolynomial.zariskiClosure_apply (K := K) Z]
    exact isClosed_affineZariski_iff_zariskiClosure.1 hZ
  rw [← (Homeomorph.setCongr hcl).isHomeomorph.topologicalKrullDim_eq]
  exact topologicalKrullDim_zeroLocus_eq_ringKrullDim (MvPolynomial.vanishingIdeal K Z)

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, every
Zariski-locally-closed subset `S ⊆ σ → K` has the same topological Krull dimension as its Zariski
closure `MvPolynomial.zariskiClosure K S`. -/
theorem topologicalKrullDim_zariskiClosure_of_isLocallyClosed {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {S : Set (σ → K)}
    (hS : @IsLocallyClosed (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  obtain ⟨U', hU', hUeq⟩ := isInducing_pointToPoint_affineZariski.isOpen_iff.1 hU
  obtain ⟨Z', hZ', hZeq⟩ := isInducing_pointToPoint_affineZariski.isClosed_iff.1 hZ
  let T : Set (PrimeSpectrum (MvPolynomial σ K)) := U' ∩ Z'
  have hT_lc : IsLocallyClosed T := hU'.isLocallyClosed.inter hZ'.isLocallyClosed
  have hpre : MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' T = U ∩ Z := by
    rw [Set.preimage_inter, hUeq, hZeq]
  have hcl_eq : MvPolynomial.zariskiClosure K (U ∩ Z) =
      MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' closure T := by
    rw [← closure_affineZariski_eq_zariskiClosure,
      isInducing_pointToPoint_affineZariski.closure_eq_preimage_closure_image, ← hpre,
      Set.image_preimage_eq_inter_range, range_pointToPoint_eq_closedPoints,
      JacobsonSpace.closure_inter_closedPoints_eq_closure hT_lc]
  rw [hcl_eq, ← hpre, topologicalKrullDim_preimage_pointToPoint_eq hT_lc,
    topologicalKrullDim_preimage_pointToPoint_eq isClosed_closure.isLocallyClosed,
    topologicalKrullDim_closure_primeSpectrum_of_isLocallyClosed (K := K) hT_lc]

private lemma exists_basicOpen_subset_inter_irreducibleComponent {K σ : Type*} [Field K]
    [Finite σ] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S)
    (C : @irreducibleComponents (@closure (σ → K) (affineZariskiTopology K σ) S)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) :
    ∃ u₀ : MvPolynomial σ K,
      ((Subtype.val '' C.1) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}).Nonempty ∧
        (Subtype.val '' C.1) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} ⊆ S ∧
        @IsClosed (σ → K) (affineZariskiTopology K σ) (Subtype.val '' C.1) ∧
        @IsIrreducible (σ → K) (affineZariskiTopology K σ) (Subtype.val '' C.1) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let C' : Set (σ → K) := Subtype.val '' C.1
  have hC'_closed : IsClosed C' := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ C.2)
  have hC'_irr : IsIrreducible C' := C.2.1.image _ continuous_subtype_val.continuousOn
  obtain ⟨V, hVopen, hVne, hVC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C.1 C.2
  obtain ⟨W₀, hW₀open, hW₀eq⟩ := isOpen_induced_iff.1 hVopen
  let V' : Set (σ → K) := Subtype.val '' V
  have hV'eq : V' = W₀ ∩ closure S := by
    ext x; simp only [V', Set.mem_image, Subtype.exists, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hy, hyV, hyx⟩ ↦ hyx ▸ ⟨by rw [← hW₀eq] at hyV; exact hyV, hy⟩,
      fun ⟨hxW, hxcl⟩ ↦ ⟨x, hxcl, by rw [← hW₀eq]; exact hxW, rfl⟩⟩
  have hV'sub : V' ⊆ C' := Set.image_mono hVC
  have hSV'_dense : C' ⊆ closure (S ∩ V') := by
    intro x hxC; rw [mem_closure_iff]; intro U hU hxU
    have hC_W₀ : (C' ∩ W₀).Nonempty := by
      obtain ⟨y, hyV⟩ := hVne.image (Subtype.val : closure S → σ → K)
      have hy_mem : y ∈ W₀ ∩ closure S := hV'eq ▸ hyV; exact ⟨y, hV'sub hyV, hy_mem.1⟩
    obtain ⟨z, hzC, hzU, hzW⟩ := hC'_irr.isPreirreducible U W₀ hU hW₀open ⟨x, hxC, hxU⟩ hC_W₀
    have hz_cl : z ∈ closure S := by
      have hzC_sub : C' ⊆ closure S := by rintro _ ⟨w, _, rfl⟩; exact w.2
      exact hzC_sub hzC
    obtain ⟨w, ⟨hwU, hwW⟩, hwS⟩ := mem_closure_iff.1 hz_cl (U ∩ W₀) (hU.inter hW₀open) ⟨hzU, hzW⟩
    exact ⟨w, hwU, hwS, by rw [hV'eq]; exact ⟨hwW, subset_closure hwS⟩⟩
  have hSV'_cons : Topology.IsConstructible (S ∩ V') := hS.inter <| hV'eq ▸
    (isConstructible_affineZariski_of_isOpen hW₀open).inter
      (isConstructible_affineZariski_of_isClosed isClosed_closure)
  have hrel_cons : Topology.IsConstructible ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V')) :=
    hSV'_cons.preimage continuous_subtype_val fun _ _ _ ↦ isRetrocompact_of_noetherianSpace _
  have hrel_dense : Dense ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V')) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (Set.inter_subset_right.trans hV'sub)]; exact hSV'_dense
  have _ : Nonempty C' := hC'_irr.nonempty.to_subtype
  obtain ⟨y, hy⟩ := (hrel_cons.dense_interior hrel_dense).nonempty
  obtain ⟨U₁, hU₁open, hU₁eq⟩ := isOpen_induced_iff.1
    (isOpen_interior : IsOpen (interior ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V'))))
  obtain ⟨K₀, hK₀⟩ := isOpen_affineZariski_iff.1 hU₁open
  have hy_U₁ : y.1 ∈ U₁ := by rw [← hU₁eq] at hy; exact hy
  have hy_notK₀ : y.1 ∉ MvPolynomial.zeroLocus K K₀ := by
    rw [hK₀]; exact Set.notMem_compl_iff.2 hy_U₁
  rw [MvPolynomial.mem_zeroLocus_iff] at hy_notK₀; push Not at hy_notK₀
  obtain ⟨u₀, hu₀K₀, hyu₀⟩ := hy_notK₀
  refine ⟨u₀, ⟨y.1, y.2, hyu₀⟩, fun z ⟨hzC, hzu₀⟩ ↦ ?_, hC'_closed, hC'_irr⟩
  have hzU₁ : z ∈ U₁ := by
    by_contra hz_not
    have hzK₀ : z ∈ MvPolynomial.zeroLocus K K₀ := by rw [hK₀]; exact hz_not
    exact hzu₀ (hzK₀ u₀ hu₀K₀)
  have hz_int : (⟨z, hzC⟩ : C') ∈ interior ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V')) := by
    rw [← hU₁eq]; exact hzU₁
  exact (interior_subset hz_int).1

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, every
Zariski-constructible subset `S ⊆ σ → K` has the same topological Krull dimension as its Zariski
closure `MvPolynomial.zariskiClosure K S`. -/
theorem topologicalKrullDim_zariskiClosure_of_isConstructible {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine le_antisymm
    (topologicalKrullDim_subspace_mono ((MvPolynomial.zariskiClosure K).le_closure S)) ?_
  rw [← closure_affineZariski_eq_zariskiClosure,
    TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine iSup_le fun C ↦ ?_
  obtain ⟨u₀, hU₀_ne, hU₀_sub, hC'_closed, hC'_irr⟩ :=
    exists_basicOpen_subset_inter_irreducibleComponent hS C
  let U₀ : Set (σ → K) := (Subtype.val '' C.1) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
  have hU₀_lc : IsLocallyClosed U₀ :=
    hC'_closed.isLocallyClosed.inter (isOpen_affineZariski_basicOpen u₀).isLocallyClosed
  have hU₀_cl : MvPolynomial.zariskiClosure K U₀ = Subtype.val '' C.1 := by
    rw [← closure_affineZariski_eq_zariskiClosure]
    refine subset_antisymm (closure_minimal Set.inter_subset_left hC'_closed) fun x hxC ↦ ?_
    by_contra hxcl
    obtain ⟨z, hzC, hzu, hzcl⟩ := hC'_irr.isPreirreducible
      {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} (closure U₀)ᶜ
      (isOpen_affineZariski_basicOpen u₀) isClosed_closure.isOpen_compl hU₀_ne ⟨x, hxC, hxcl⟩
    exact hzcl (subset_closure ⟨hzC, hzu⟩)
  calc
    topologicalKrullDim C.1 = topologicalKrullDim (Subtype.val '' C.1) :=
      IsEmbedding.subtypeVal.homeomorphImage C.1 |>.isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim U₀ :=
      hU₀_cl ▸ (topologicalKrullDim_zariskiClosure_of_isLocallyClosed hU₀_lc).symm
    _ ≤ topologicalKrullDim S := topologicalKrullDim_subspace_mono hU₀_sub

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, every nonempty
Zariski-open subset `U ⊆ σ → K` has topological Krull dimension `Nat.card σ`. -/
theorem topologicalKrullDim_of_isOpen_nonempty {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hne : U.Nonempty) :
    @topologicalKrullDim {x // x ∈ U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      (Nat.card σ : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have _ : IrreducibleSpace (σ → K) :=
    { isPreirreducible_univ := isIrreducible_affineZariski_univ.isPreirreducible
      toNonempty := isIrreducible_affineZariski_univ.nonempty.to_type }
  have hcl : MvPolynomial.zariskiClosure K U = Set.univ := by
    rw [← closure_affineZariski_eq_zariskiClosure]; exact (hU.dense hne).closure_eq
  rw [topologicalKrullDim_zariskiClosure_of_isLocallyClosed hU.isLocallyClosed,
    ((Homeomorph.setCongr hcl).trans (Homeomorph.Set.univ (σ → K))).isHomeomorph
      |>.topologicalKrullDim_eq,
    topologicalKrullDim_affineZariski_eq]

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, for any nonzero
`h : MvPolynomial σ K`, `{x : σ → K | MvPolynomial.aeval x h ≠ 0}` has Krull dimension
`Nat.card σ`. -/
theorem topologicalKrullDim_basicOpen_eq {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @topologicalKrullDim {x // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      (Nat.card σ : WithBot ℕ∞) := by
  refine topologicalKrullDim_of_isOpen_nonempty (isOpen_affineZariski_basicOpen h) ?_
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hmem : h ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (σ → K)) := fun x _ ↦ by
    by_contra hx
    exact Set.notMem_empty x (hne ▸ (hx : x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0}))
  rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hmem; exact hh hmem

/-- In any topological space, the topological Krull dimension of a finite union of closed sets
equals the supremum of their topological Krull dimensions. -/
theorem topologicalKrullDim_iUnion_of_isClosed {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {Z : ι → Set X} (hZ : ∀ i, IsClosed (Z i)) :
    @topologicalKrullDim {x // x ∈ ⋃ i, Z i} _ = ⨆ i, @topologicalKrullDim {x // x ∈ Z i} _ := by
  let U := {x : X // x ∈ ⋃ i, Z i}
  let W : ι → Set U := fun i ↦ ((↑) : U → X) ⁻¹' Z i
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed W
    (fun i ↦ (hZ i).preimage continuous_subtype_val)
    (fun y ↦ by simpa [W] using Set.mem_iUnion.1 y.2)]
  refine iSup_congr fun i ↦ ?_
  rw [IsEmbedding.subtypeVal.topologicalKrullDim_preimage (Z i), Subtype.range_val,
    Set.inter_eq_left.2 (Set.subset_iUnion Z i)]

end JacobsonAndClosedSets

section FiniteFiberAndProduct

/-- Over an algebraically closed field `K` and finite coordinate types `σ, τ`, if `Z ⊆ σ → K` is
Zariski-constructible and every fiber of `f x j := MvPolynomial.eval x (p j)` on `Z` is finite,
then `f '' Z` has the same Zariski Krull dimension as `Z`. -/
theorem topologicalKrullDim_image_eq_of_finite_fibers
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) {Z : Set (σ → K)}
    (hZ : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) Z)
    (hfin : ∀ y : τ → K, (Z ∩ (fun x j ↦ MvPolynomial.eval x (p j)) ⁻¹' {y}).Finite) :
    @topologicalKrullDim {y // y ∈ (fun x j ↦ MvPolynomial.eval x (p j)) '' Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (p j)
  have hf_eq : (fun x j ↦ MvPolynomial.eval x (p j)) = f := by
    ext x j; exact (congrFun (MvPolynomial.aeval_eq_eval x) (p j)).symm
  rw [hf_eq] at hfin ⊢
  by_cases hZne : Z.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hZne; subst hZne
    have _ : IsEmpty (IrreducibleCloseds {y // y ∈ f '' (∅ : Set (σ → K))}) :=
      ⟨fun C ↦ by obtain ⟨⟨_, hy⟩, _⟩ := C.isIrreducible.nonempty; simp at hy⟩
    have _ : IsEmpty (IrreducibleCloseds {x // x ∈ (∅ : Set (σ → K))}) :=
      ⟨fun C ↦ by obtain ⟨⟨_, hx⟩, _⟩ := C.isIrreducible.nonempty; exact hx⟩
    rw [topologicalKrullDim, topologicalKrullDim, Order.krullDim_eq_bot, Order.krullDim_eq_bot]
  have hcl_closed (S : Set (τ → K)) : IsClosed (MvPolynomial.zariskiClosure K S) :=
    isClosed_affineZariski_iff_zariskiClosure.2 ((MvPolynomial.zariskiClosure K).isClosed_iff.1
      ((MvPolynomial.zariskiClosure K).isClosed_closure S))
  refine le_antisymm ?_ ?_
  · let Z₀ : Set (σ → K) := closure Z
    let C' (C : irreducibleComponents Z₀) : Set (σ → K) := Subtype.val '' C.1
    have hC'_closed (C : irreducibleComponents Z₀) : IsClosed (C' C) :=
      isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ C.2)
    have hC'_irr (C : irreducibleComponents Z₀) : IsIrreducible (C' C) :=
      C.2.1.image _ continuous_subtype_val.continuousOn
    have hZ_sub : f '' Z ⊆ ⋃ C : irreducibleComponents Z₀,
        MvPolynomial.zariskiClosure K (f '' C' C) := by
      rintro _ ⟨x, hxZ, rfl⟩
      have hx_cl : (⟨x, subset_closure hxZ⟩ : Z₀) ∈ ⋃₀ irreducibleComponents Z₀ := by
        rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx_cl
      exact Set.mem_iUnion.2 ⟨⟨C, hC⟩, (MvPolynomial.zariskiClosure K).le_closure _
        ⟨x, ⟨⟨x, subset_closure hxZ⟩, hxC, rfl⟩, rfl⟩⟩
    have _ : Finite (irreducibleComponents Z₀) :=
      (NoetherianSpace.finite_irreducibleComponents (α := Z₀)).to_subtype
    refine (topologicalKrullDim_iUnion_le (fun C ↦ hcl_closed _) hZ_sub).trans (iSup_le fun C ↦ ?_)
    have hle_ring : ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' C' C)) ≤
        ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (C' C)) := by
      let A := MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' C' C)
      let B := MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (C' C)
      let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime _).2
        (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
          (isIrreducible_affineZariski_image_poly p (hC'_irr C)))
      let _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime _).2
        (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (hC'_irr C))
      have _ : Algebra.FiniteType K A :=
        Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
      have _ : Algebra.FiniteType K B :=
        Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
      let g_pull : MvPolynomial τ K →ₐ[K] B := (Ideal.Quotient.mkₐ K _).comp (MvPolynomial.aeval p)
      have hker (q : MvPolynomial τ K) :
          g_pull q = 0 ↔ q ∈ MvPolynomial.vanishingIdeal K (f '' C' C) := by
        change Ideal.Quotient.mk _ (MvPolynomial.aeval p q) = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem]
        simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun x _ ↦ ?_
        have hcomp :=
          DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) p (MvPolynomial.aeval x)) q
        change MvPolynomial.aeval x (MvPolynomial.aeval p q) = MvPolynomial.aeval (f x) q at hcomp
        rw [hcomp]
      let ψ : A →ₐ[K] B := Ideal.Quotient.liftₐ _ g_pull fun q hq ↦ (hker q).2 hq
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]; intro a ha
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        change ψ (Ideal.Quotient.mk _ q) = 0 at ha; rw [Ideal.Quotient.liftₐ_apply] at ha
        exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hker q).1 ha)
      have hfin_tr : Algebra.trdeg K B < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
      have hnat := Cardinal.toNat_le_toNat (lift_trdeg_le_of_injective ψ hψ_inj)
        (Cardinal.lift_lt_aleph0.2 hfin_tr)
      simp only [Cardinal.toNat_lift] at hnat
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, TauCeti.ringKrullDim_eq_toNat_trdeg K B]
      exact_mod_cast hnat
    have hcl_eq : Z₀ = MvPolynomial.zariskiClosure K Z := closure_affineZariski_eq_zariskiClosure Z
    calc
      @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (f '' C' C)} _
          = ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' C' C)) := by
            rw [topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hcl_closed _),
              MvPolynomial.vanishingIdeal_zariskiClosure]
      _ ≤ ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (C' C)) := hle_ring
      _ = @topologicalKrullDim {x // x ∈ C' C} _ :=
            (topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hC'_closed C)).symm
      _ ≤ @topologicalKrullDim {x // x ∈ Z₀} _ :=
            topologicalKrullDim_subspace_mono (by rintro _ ⟨w, _, rfl⟩; exact w.2)
      _ = @topologicalKrullDim {x // x ∈ Z} _ := by
            rw [(Homeomorph.setCongr hcl_eq).isHomeomorph.topologicalKrullDim_eq]
            exact (topologicalKrullDim_zariskiClosure_of_isConstructible hZ).symm
  · rw [topologicalKrullDim_zariskiClosure_of_isConstructible hZ,
      ← closure_affineZariski_eq_zariskiClosure,
      TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    refine iSup_le fun C ↦ ?_
    obtain ⟨u₀, hU₀_ne, hU₀_sub, hC'_closed, hC'_irr⟩ :=
      exists_basicOpen_subset_inter_irreducibleComponent hZ C
    let U₀ : Set (σ → K) := (Subtype.val '' C.1) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
    have hring_le := ringKrullDim_le_of_finite_fibers_irreducible p hC'_closed hC'_irr hU₀_ne
      fun y ↦ (hfin y).subset (Set.inter_subset_inter_left _ hU₀_sub)
    have hU₀_img_cons :
        @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ) (f '' U₀) :=
      isConstructible_affineZariski_image_polynomialMap p
        ((isConstructible_affineZariski_of_isClosed hC'_closed).inter
          (isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_basicOpen u₀)))
    calc
      topologicalKrullDim C.1 = topologicalKrullDim (Subtype.val '' C.1) :=
        IsEmbedding.subtypeVal.homeomorphImage C.1 |>.isHomeomorph.topologicalKrullDim_eq
      _ = ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (Subtype.val '' C.1)) :=
        topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed hC'_closed
      _ ≤ ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' U₀)) := hring_le
      _ = @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (f '' U₀)} _ := by
          rw [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K) (f '' U₀)]
          exact (topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hcl_closed _)).symm
      _ = @topologicalKrullDim {y // y ∈ f '' U₀} _ :=
          (topologicalKrullDim_zariskiClosure_of_isConstructible hU₀_img_cons).symm
      _ ≤ @topologicalKrullDim {y // y ∈ f '' Z} _ :=
          topologicalKrullDim_subspace_mono (Set.image_mono hU₀_sub)

/-- Zariski-closure corollary of `topologicalKrullDim_image_eq_of_finite_fibers`. -/
theorem topologicalKrullDim_zariskiClosure_image_eq_of_finite_fibers
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) {Z : Set (σ → K)}
    (hZ : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) Z)
    (hfin : ∀ y : τ → K, (Z ∩ (fun x j ↦ MvPolynomial.eval x (p j)) ⁻¹' {y}).Finite) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K ((fun x j ↦ MvPolynomial.eval x (p j)) '' Z)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (p j)
  have hf_eq : (fun x j ↦ MvPolynomial.eval x (p j)) = f := by
    ext x j; exact (congrFun (MvPolynomial.aeval_eq_eval x) (p j)).symm
  have hfZ_cons : @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.eval x (p j)) '' Z) := by
    rw [hf_eq]; exact isConstructible_affineZariski_image_polynomialMap p hZ
  rw [← topologicalKrullDim_zariskiClosure_of_isConstructible hfZ_cons]
  exact topologicalKrullDim_image_eq_of_finite_fibers p hZ hfin

end FiniteFiberAndProduct

end AlgebraicGeometry
