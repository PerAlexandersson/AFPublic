/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.LocalLemma
import all AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineDimension
-- Reuse D1's private generic upper bound; the frozen modules are not modified.
import all AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberDimensionClosed
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.FiberSemicontinuity
import Mathlib.Data.Fintype.Lattice
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Selection and spreading for local quiver counts -/

public section

open AlgebraicGeometry MvPolynomial Set Topology TopologicalSpace

namespace AlgebraicGeometry

private theorem vanishingIdeal_le_of_subset_closure
    {K σ : Type*} [Field K] {S T : Set (σ → K)}
    (hST : S ⊆ zariskiClosure K T) : vanishingIdeal K T ≤ vanishingIdeal K S := by
  intro p hp x hx
  exact mem_zariskiClosure_iff.mp (hST hx) p hp

/-- Coordinate-ring dimension is monotone under containment in a Zariski closure. -/
theorem ringKrullDim_vanishingIdeal_le_of_subset_closure
    {K σ : Type*} [Field K] {S T : Set (σ → K)}
    (hST : S ⊆ zariskiClosure K T) :
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K S) ≤
      ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K T) := by
  have hI := vanishingIdeal_le_of_subset_closure hST
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hI)
    (Ideal.Quotient.factor_surjective hI)

/-- Finite-component selection for the upper fibre estimate. The selected component
has dense image, and its dimension controls one full fibre of the original family. -/
private theorem exists_component_fiber_bounds
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (T : Set (σ → K)) {d : ℕ}
    (himage : @IsIrreducible _ (affineZariskiTopology K τ)
      ((fun x j ↦ aeval x (P j)) '' T))
    (hd : ringKrullDim (MvPolynomial τ K ⧸
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T)) = (d : WithBot ℕ∞)) :
    ∃ g : MvPolynomial τ K,
      g ∉ vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T) ∧
      ∀ y ∈ (fun x j ↦ aeval x (P j)) '' T, aeval y g ≠ 0 →
        ∃ i : @irreducibleComponents
            (@closure (σ → K) (affineZariskiTopology K σ) T)
            (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)),
          vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' (Subtype.val '' i.val)) =
            vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T) ∧
          @topologicalKrullDim
            {x : σ → K // x ∈ T ∧ (fun x j ↦ aeval x (P j)) x = y}
            (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
              (d : WithBot ℕ∞) ≤
            ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K (Subtype.val '' i.val)) := by
  classical
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : T1Space (τ → K) := t1Space_affineZariski
  let f : (σ → K) → (τ → K) := fun x j ↦ aeval x (P j)
  have hf : Continuous f := continuous_polynomialMap_affineZariski P
  let C := closure T
  let ι := irreducibleComponents C
  let Z (i : ι) : Set (σ → K) := Subtype.val '' i.val
  have hZclosed (i : ι) : IsClosed (Z i) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ i.property)
  have hZirr (i : ι) : IsIrreducible (Z i) :=
    i.property.1.image _ continuous_subtype_val.continuousOn
  have hZsub (i : ι) : Z i ⊆ closure T := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hcover (x : σ → K) (hx : x ∈ closure T) : ∃ i : ι, x ∈ Z i := by
    have hx' : (⟨x, hx⟩ : C) ∈ ⋃₀ irreducibleComponents C := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨S, hS, hxS⟩ := Set.mem_sUnion.mp hx'
    exact ⟨⟨S, hS⟩, ⟨x, hx⟩, hxS, rfl⟩
  let _ : Finite ι := (NoetherianSpace.finite_irreducibleComponents (α := C)).to_subtype
  let _ : Fintype ι := Fintype.ofFinite ι
  let I := vanishingIdeal K (f '' T)
  have hIprime : I.IsPrime :=
    isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp himage
  let _ : I.IsPrime := hIprime
  have hIZ (i : ι) : I ≤ vanishingIdeal K (f '' Z i) := by
    apply vanishingIdeal_le_of_subset_closure
    rw [← closure_affineZariski_eq_zariskiClosure]
    exact (Set.image_mono (hZsub i)).trans (image_closure_subset_closure_image hf)
  have hg (i : ι) : ∃ g : MvPolynomial τ K, g ∉ I ∧
      ∀ y ∈ f '' Z i, aeval y g ≠ 0 →
        vanishingIdeal K (f '' Z i) = I ∧
        topologicalKrullDim {x : σ → K // x ∈ Z i ∧ f x = y} +
          (d : WithBot ℕ∞) ≤
            ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K (Z i)) := by
    by_cases hdom : vanishingIdeal K (f '' Z i) = I
    · have hU : (Z i ∩ {x : σ → K | aeval x (1 : MvPolynomial σ K) ≠ 0}).Nonempty := by
        simpa using (hZirr i).nonempty
      obtain ⟨g, hg, hbound⟩ := exists_closed_fiber_bound P (hZclosed i) (hZirr i) hU
      have hUeq : Z i ∩ {x : σ → K | aeval x (1 : MvPolynomial σ K) ≠ 0} = Z i := by
        simp
      rw [hUeq] at hg hbound
      refine ⟨g, hdom ▸ hg, fun y hy hyg ↦ ?_⟩
      have hb := hbound y hy hyg
      change topologicalKrullDim {x : σ → K // x ∈ Z i ∧ f x = y} +
        ringKrullDim (MvPolynomial τ K ⧸ vanishingIdeal K (f '' Z i)) ≤ _ at hb
      rw [hdom, hd] at hb
      exact ⟨hdom, hb⟩
    · have hnot : ¬vanishingIdeal K (f '' Z i) ≤ I := by
        intro h
        exact hdom (le_antisymm h (hIZ i))
      obtain ⟨g, hgZ, hgI⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      exact ⟨g, hgI, fun y hy hyg ↦ (hyg (hgZ y hy)).elim⟩
  choose g hgI hgBound using hg
  let G := ∏ i, g i
  have hGI : G ∉ I := by
    simpa only [G, Ideal.IsPrime.prod_mem_iff, Finset.mem_univ, true_and, not_exists] using
      (show ¬∃ i : ι, g i ∈ I from fun ⟨i, hi⟩ ↦ hgI i hi)
  refine ⟨G, hGI, ?_⟩
  intro y hy hyG
  have hyg (i : ι) : aeval y (g i) ≠ 0 := by
    have hprod : ∏ i, aeval y (g i) ≠ 0 := by simpa only [G, map_prod] using hyG
    exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
  let κ := {i : ι // y ∈ f '' Z i}
  have hκ : Nonempty κ := by
    obtain ⟨x, hxT, rfl⟩ := hy
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hxT)
    exact ⟨⟨i, x, hxi, rfl⟩⟩
  let _ : Nonempty κ := hκ
  let F (i : κ) : Set (σ → K) := {x | x ∈ Z i.val ∧ f x = y}
  have hFclosed (i : κ) : IsClosed (F i) :=
    (hZclosed i.val).inter (isClosed_singleton.preimage hf)
  have hTF : {x : σ → K | x ∈ T ∧ f x = y} ⊆ ⋃ i : κ, F i := by
    intro x hx
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx.1)
    exact Set.mem_iUnion.mpr ⟨⟨i, x, hxi, hx.2⟩, hxi, hx.2⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i : κ ↦ topologicalKrullDim (F i))
  have hdim := (topologicalKrullDim_iUnion_le hFclosed hTF).trans (iSup_le hi)
  obtain ⟨hdom, hb⟩ := hgBound i.val y i.property (hyg i.val)
  exact ⟨i.val, hdom, (add_le_add hdim (le_refl (d : WithBot ℕ∞))).trans hb⟩

private theorem exists_component_fiber_bound
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (T : Set (σ → K)) {d : ℕ}
    (himage : @IsIrreducible _ (affineZariskiTopology K τ)
      ((fun x j ↦ aeval x (P j)) '' T))
    (hd : ringKrullDim (MvPolynomial τ K ⧸
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T)) = (d : WithBot ℕ∞)) :
    ∃ i : @irreducibleComponents
        (@closure (σ → K) (affineZariskiTopology K σ) T)
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)),
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' (Subtype.val '' i.val)) =
        vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T) ∧
      ∃ y ∈ (fun x j ↦ aeval x (P j)) '' T,
        @topologicalKrullDim
          {x : σ → K // x ∈ T ∧ (fun x j ↦ aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
            (d : WithBot ℕ∞) ≤
          ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K (Subtype.val '' i.val)) := by
  obtain ⟨g, hg, hbound⟩ := exists_component_fiber_bounds P T himage hd
  have hex : ∃ y ∈ (fun x j ↦ aeval x (P j)) '' T, aeval y g ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hg hnone
  obtain ⟨y, hy, hyg⟩ := hex
  obtain ⟨i, hdom, hb⟩ := hbound y hy hyg
  exact ⟨i, hdom, y, hy, hb⟩

/-- One polynomial controls the upper dimensions of all generic fibres, even when the
source family is reducible. Components with nondense image are excluded simultaneously. -/
theorem exists_poly_forall_fiber_dimension_bound_of_irreducible_image
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (T : Set (σ → K)) {d n : ℕ}
    (himage : @IsIrreducible _ (affineZariskiTopology K τ)
      ((fun x j ↦ aeval x (P j)) '' T))
    (hd : ringKrullDim (MvPolynomial τ K ⧸
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T)) = (d : WithBot ℕ∞))
    (hn : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K T) ≤ (n : WithBot ℕ∞)) :
    ∃ g : MvPolynomial τ K,
      g ∉ vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T) ∧
      ∀ y ∈ (fun x j ↦ aeval x (P j)) '' T, aeval y g ≠ 0 →
        @topologicalKrullDim
          {x : σ → K // x ∈ T ∧ (fun x j ↦ aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
            (d : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
  obtain ⟨g, hg, hbound⟩ := exists_component_fiber_bounds P T himage hd
  refine ⟨g, hg, fun y hy hyg ↦ ?_⟩
  obtain ⟨i, _, hb⟩ := hbound y hy hyg
  have hsub : Subtype.val '' i.val ⊆ zariskiClosure K T := by
    rw [← closure_affineZariski_eq_zariskiClosure]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  exact hb.trans ((ringKrullDim_vanishingIdeal_le_of_subset_closure hsub).trans hn)

/-- A fibre over a suitable point of an irreducible image has dimension at most source
closure dimension minus image dimension. The source set need not be irreducible or closed,
or even constructible. All its closure components are controlled at the same image point. -/
theorem exists_fiber_dimension_bound_of_irreducible_image
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (T : Set (σ → K)) {d n : ℕ}
    (himage : @IsIrreducible _ (affineZariskiTopology K τ)
      ((fun x j ↦ aeval x (P j)) '' T))
    (hd : ringKrullDim (MvPolynomial τ K ⧸
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T)) = (d : WithBot ℕ∞))
    (hn : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K T) ≤ (n : WithBot ℕ∞)) :
    ∃ y ∈ (fun x j ↦ aeval x (P j)) '' T,
      @topologicalKrullDim
        {x : σ → K // x ∈ T ∧ (fun x j ↦ aeval x (P j)) x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
          (d : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
  obtain ⟨i, _, y, hy, hb⟩ := exists_component_fiber_bound P T himage hd
  have hsub : Subtype.val '' i.val ⊆ zariskiClosure K T := by
    rw [← closure_affineZariski_eq_zariskiClosure]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  exact ⟨y, hy, hb.trans
    ((ringKrullDim_vanishingIdeal_le_of_subset_closure hsub).trans hn)⟩

/-- The fibre inequality for an arbitrary family with irreducible image. Unlike D1, this
statement imposes no closedness or irreducibility condition on the source family. -/
theorem image_dimension_add_le_of_fiber_ge_of_irreducible_image
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ K) (T : Set (σ → K)) {d n h : ℕ}
    (himage : @IsIrreducible _ (affineZariskiTopology K τ)
      ((fun x j ↦ aeval x (P j)) '' T))
    (hd : ringKrullDim (MvPolynomial τ K ⧸
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' T)) = (d : WithBot ℕ∞))
    (hn : ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K T) ≤ (n : WithBot ℕ∞))
    (hfiber : ∀ y ∈ (fun x j ↦ aeval x (P j)) '' T,
      (h : WithBot ℕ∞) ≤ @topologicalKrullDim
        {x : σ → K // x ∈ T ∧ (fun x j ↦ aeval x (P j)) x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) : d + h ≤ n := by
  obtain ⟨y, hy, hb⟩ :=
    exists_fiber_dimension_bound_of_irreducible_image P T himage hd hn
  have hdim := (add_le_add (hfiber y hy) (le_refl (d : WithBot ℕ∞))).trans hb
  rw [← Nat.cast_add] at hdim
  have hn' : h + d ≤ n := by exact_mod_cast hdim
  lia

/-- Uniform fibre-dimension upper bound over general sources. This is the direction of
source spreading used to deduce target-stratum codimension bounds from a product count. -/
theorem generically_source_fiber_dimension_add_le
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (S : Set ((σ ⊕ τ) → K)) {n : ℕ}
    (hdense : @Dense _ (affineZariskiTopology K σ) ((fun x ↦ x ∘ Sum.inl) '' S))
    (hn : ringKrullDim (MvPolynomial (σ ⊕ τ) K ⧸ vanishingIdeal K S) ≤ (n : WithBot ℕ∞)) :
    Generically K fun y : σ → K ↦ y ∈ (fun x ↦ x ∘ Sum.inl) '' S →
      @topologicalKrullDim
        {x : (σ ⊕ τ) → K // x ∈ S ∧ x ∘ Sum.inl = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (σ ⊕ τ))) +
          (Nat.card σ : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
  let P : σ → MvPolynomial (σ ⊕ τ) K := fun i ↦ X (Sum.inl i)
  have heval : (fun (x : (σ ⊕ τ) → K) j ↦ aeval x (P j)) =
      (fun x ↦ x ∘ Sum.inl) := by
    ext x j
    simp [P]
  have hI : vanishingIdeal K ((fun x ↦ x ∘ Sum.inl) '' S) = ⊥ :=
    dense_affineZariski_iff_vanishingIdeal_eq_bot.mp hdense
  have hi : @IsIrreducible _ (affineZariskiTopology K σ)
      ((fun x ↦ x ∘ Sum.inl) '' S) := by
    apply isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mpr
    rw [hI]
    infer_instance
  have hd : ringKrullDim (MvPolynomial σ K ⧸
      vanishingIdeal K ((fun x ↦ x ∘ Sum.inl) '' S)) = (Nat.card σ : WithBot ℕ∞) := by
    rw [hI, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
  have hex := exists_poly_forall_fiber_dimension_bound_of_irreducible_image
    P S (d := Nat.card σ) (n := n)
  rw [heval] at hex
  obtain ⟨g, hg, hbound⟩ := hex hi hd hn
  have hgne : g ≠ 0 := by
    rw [hI, Ideal.mem_bot] at hg
    exact hg
  refine ⟨g, hgne, fun y hyg hy ↦ hbound y hy ?_⟩
  simpa only [aeval_eq_eval] using hyg

/-- The product-coordinate fibre of a source projection has the same dimension as its
actual target slice. Both directions are polynomial maps, so no product-topology assumption
about affine Zariski spaces is used. -/
theorem topologicalKrullDim_source_fiber_eq_target_slice
    {K σ τ : Type*} [Field K] (S : Set ((σ ⊕ τ) → K)) (y : σ → K) :
    @topologicalKrullDim {x : (σ ⊕ τ) → K // x ∈ S ∧ x ∘ Sum.inl = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (σ ⊕ τ))) =
      @topologicalKrullDim {z : τ → K // Sum.elim y z ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) := by
  let _ : TopologicalSpace ((σ ⊕ τ) → K) := affineZariskiTopology K (σ ⊕ τ)
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let F := {x : (σ ⊕ τ) → K // x ∈ S ∧ x ∘ Sum.inl = y}
  let T := {z : τ → K // Sum.elim y z ∈ S}
  have hx (x : F) : Sum.elim y (x.val ∘ Sum.inr) = x.val := by
    funext j
    cases j with
    | inl j => exact (congrFun x.property.2 j).symm
    | inr j => rfl
  let e : F ≃ T :=
    { toFun := fun x ↦ ⟨x.val ∘ Sum.inr, hx x ▸ x.property.1⟩
      invFun := fun z ↦ ⟨Sum.elim y z.val, z.property, rfl⟩
      left_inv := fun x ↦ Subtype.ext (hx x)
      right_inv := fun z ↦ rfl }
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact (continuous_precomp_affineZariski Sum.inr).comp continuous_subtype_val
  have hinsert : @Continuous (τ → K) ((σ ⊕ τ) → K)
      (affineZariskiTopology K τ) (affineZariskiTopology K (σ ⊕ τ)) (Sum.elim y) := by
    have hp := continuous_polynomialMap_affineZariski
      (Sum.elim (fun i ↦ MvPolynomial.C (y i)) (MvPolynomial.X : τ → MvPolynomial τ K))
    convert hp using 1
    ext z j
    cases j <;> simp
  have hei : Continuous e.symm := by
    apply Continuous.subtype_mk
    exact hinsert.comp continuous_subtype_val
  exact (Homeomorph.mk e he hei).isHomeomorph.topologicalKrullDim_eq

/-- A product-stratum dimension bound gives the corresponding target-stratum bound for
general sources, expressed without truncated subtraction. -/
theorem generically_target_slice_dimension_add_le
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (S : Set ((σ ⊕ τ) → K)) {n : ℕ}
    (hdense : @Dense _ (affineZariskiTopology K σ) ((fun x ↦ x ∘ Sum.inl) '' S))
    (hn : ringKrullDim (MvPolynomial (σ ⊕ τ) K ⧸ vanishingIdeal K S) ≤ (n : WithBot ℕ∞)) :
    Generically K fun y : σ → K ↦ y ∈ (fun x ↦ x ∘ Sum.inl) '' S →
      @topologicalKrullDim {z : τ → K // Sum.elim y z ∈ S}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) +
        (Nat.card σ : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
  apply (generically_source_fiber_dimension_add_le S hdense hn).mono
  intro y hy hymem
  have hb := hy hymem
  rw [topologicalKrullDim_source_fiber_eq_target_slice S y] at hb
  exact hb

/-- A nonempty principal open of an irreducible closed source has the same polynomial-image
closure as the whole source. This does not assert anything about its fibre dimensions. -/
theorem vanishingIdeal_image_basicOpen_eq
    {K σ τ : Type*} [Field K] (P : τ → MvPolynomial σ K)
    {C : Set (σ → K)} (u₀ : MvPolynomial σ K)
    (hC : @IsClosed _ (affineZariskiTopology K σ) C)
    (hCi : @IsIrreducible _ (affineZariskiTopology K σ) C)
    (hU : (C ∩ {x | aeval x u₀ ≠ 0}).Nonempty) :
    vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' (C ∩ {x | aeval x u₀ ≠ 0})) =
      vanishingIdeal K ((fun x j ↦ aeval x (P j)) '' C) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let U := C ∩ {x | aeval x u₀ ≠ 0}
  let f : (σ → K) → (τ → K) := fun x j ↦ aeval x (P j)
  have hclU : closure U = C := by
    refine subset_antisymm (closure_minimal Set.inter_subset_left hC) fun x hx ↦ ?_
    by_contra hxcl
    obtain ⟨z, hzC, hzu, hzcl⟩ := hCi.isPreirreducible
      {x | aeval x u₀ ≠ 0} (closure U)ᶜ
      (isOpen_affineZariski_basicOpen u₀) isClosed_closure.isOpen_compl hU ⟨x, hx, hxcl⟩
    exact hzcl (subset_closure ⟨hzC, hzu⟩)
  apply le_antisymm
  · apply vanishingIdeal_le_of_subset_closure
    change f '' C ⊆ zariskiClosure K (f '' U)
    rw [← closure_affineZariski_eq_zariskiClosure]
    calc
      f '' C = f '' closure U := congrArg (Set.image f) hclU.symm
      _ ⊆ closure (f '' U) :=
        image_closure_subset_closure_image (continuous_polynomialMap_affineZariski P)
  · intro p hp y hy
    exact hp y (Set.image_mono Set.inter_subset_left hy)

/-- The remaining lower half of the generic fibre-dimension theorem, isolated precisely.
This definition records a missing input, not a theorem witness. D1 supplies the opposite
inequality; its generic upper bound alone does not give this assertion on every generic fibre. -/
@[expose] def GenericClosedFiberLowerBound (K σ τ : Type*) [Field K] : Prop :=
  ∀ (P : τ → MvPolynomial σ K) (C : Set (σ → K)) (u₀ : MvPolynomial σ K) (d h : ℕ),
    @IsClosed _ (affineZariskiTopology K σ) C →
    @IsIrreducible _ (affineZariskiTopology K σ) C →
    (C ∩ {x | aeval x u₀ ≠ 0}).Nonempty →
    ringKrullDim (MvPolynomial τ K ⧸ vanishingIdeal K
      ((fun x j ↦ aeval x (P j)) '' (C ∩ {x | aeval x u₀ ≠ 0}))) =
        (d : WithBot ℕ∞) →
    ((d + h : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K C) →
    ∃ g : MvPolynomial τ K,
      g ∉ vanishingIdeal K
        ((fun x j ↦ aeval x (P j)) '' (C ∩ {x | aeval x u₀ ≠ 0})) ∧
      ∀ y ∈ (fun x j ↦ aeval x (P j)) '' (C ∩ {x | aeval x u₀ ≠ 0}),
        aeval y g ≠ 0 → (h : WithBot ℕ∞) ≤ @topologicalKrullDim
          {x : σ → K // x ∈ C ∩ {x | aeval x u₀ ≠ 0} ∧
            (fun x j ↦ aeval x (P j)) x = y}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))

end AlgebraicGeometry

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {e γ c : Q → ℕ}

omit [IsAlgClosed k] in
private theorem marked_coordinate_ring_dim_le (T : Set (MarkedVar e γ c → k)) :
    ringKrullDim (MvPolynomial (MarkedVar e γ c) k ⧸ vanishingIdeal k T) ≤
      (Fintype.card (MarkedVar e γ c) : WithBot ℕ∞) := by
  have hb := ringKrullDim_quotient_le (vanishingIdeal k T)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at hb
  exact hb

/-- The marked-map count on an arbitrary stratum, without a closed-family certificate
or a selection hypothesis. The codimension inequality also allows source spreading to
increase the dimension of the product stratum. -/
theorem markedMap_count_on_stratum
    (T : Set (MarkedVar e γ c → k)) {d h z : ℕ}
    (hTi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c))) (markedMap '' T))
    (hd : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞))
    (hz : Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤ d + z)
    (hfiber : ∀ y ∈ markedMap '' T, (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c)))) :
    (h : ℤ) + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) ≤
      z + eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) := by
  have heval : (fun x j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hb := image_dimension_add_le_of_fiber_ge_of_irreducible_image
    (markedPoly e γ c k) T (d := d)
      (n := Fintype.card (MarkedVar e γ c)) (h := h)
  rw [heval] at hb
  have hn := hb hTi hd (marked_coordinate_ring_dim_le T) hfiber
  have hn' : (d : ℤ) + h ≤ Fintype.card (MarkedVar e γ c) := by exact_mod_cast hn
  have hz' : (Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) : ℤ) ≤ d + z := by
    exact_mod_cast hz
  have hc := card_markedVar (e := e) (γ := γ) (c := c)
  rw [Fintype.card_sum, Nat.cast_add] at hz'
  lia

/-- The companion's Hom bound on an arbitrary marked stratum. No closed-family selection
is assumed; `h` is the affine Hom-fibre dimension lower bound. -/
theorem localLemma_hom_bound_on_stratum
    (T : Set (MarkedVar e γ c → k)) {d h z : ℕ}
    (hTi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c))) (markedMap '' T))
    (hd : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞))
    (hz : Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤ d + z)
    (hfiber : ∀ y ∈ markedMap '' T, (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))))
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ))) : h ≤ z := by
  have hb := markedMap_count_on_stratum T hTi hd hz hfiber
  rw [hbalance, add_zero] at hb
  have hh : (h : ℤ) ≤ z := le_trans (le_add_of_nonneg_right hE) hb
  exact_mod_cast hh

/-- The two-step local count for arbitrary marked families with irreducible images.
Residual image dimensions are upper bounds, so passing to a dense subfamily need not
preserve them exactly. Neither family is required to be closed or irreducible itself. -/
theorem markedMap_two_step_count_on_strata
    {e' δ c' : Q → ℕ} (T : Set (MarkedVar e γ c → k))
    (S : Set (MarkedVar e' δ c' → k)) {d r h' t s z : ℕ}
    (hTi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c))) (markedMap '' T))
    (hSi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e' + δ) ⊕ RepVar (δ + c'))) (markedMap '' S))
    (hd : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞))
    (hr : ringKrullDim (MvPolynomial (RepVar (e' + δ) ⊕ RepVar (δ + c')) k ⧸
      vanishingIdeal k (markedMap '' S)) = (r : WithBot ℕ∞))
    (hresidual : ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
      vanishingIdeal k (markedResidualMap '' T)) ≤ (r : WithBot ℕ∞))
    (he : e = e' + δ) (hc : c = δ + c')
    (hz : Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤ d + z)
    (hfiber : ∀ y ∈ markedMap '' T, ((t + 1 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))))
    (hfiber' : ∀ y ∈ markedMap '' S, (h' : WithBot ℕ∞) ≤
      @topologicalKrullDim {x : MarkedVar e' δ c' → k // x ∈ S ∧ markedMap x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e' δ c'))))
    (hHom : (h' : ℤ) =
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s) :
    (t : ℤ) + 1 + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s +
        eulerForm Q (fun i ↦ (e' i : ℤ)) (fun i ↦ (c' i : ℤ)) ≤
      z + eulerForm Q (fun i ↦ ((e + γ) i : ℤ)) (fun i ↦ ((γ + c) i : ℤ)) := by
  have heval : (fun x j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have heval' : (fun x j ↦ aeval x (markedPoly e' δ c' k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hn : ringKrullDim (MvPolynomial (MarkedVar e γ c) k ⧸ vanishingIdeal k T) ≤
      ((r + Fintype.card (MarkedFreeVar e γ c) : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_add]
    exact (ringKrullDim_marked_le_residual_add T).trans
      (add_le_add hresidual le_rfl)
  have hb := image_dimension_add_le_of_fiber_ge_of_irreducible_image
    (markedPoly e γ c k) T (d := d)
      (n := r + Fintype.card (MarkedFreeVar e γ c)) (h := t + 1)
  rw [heval] at hb
  have hb' := image_dimension_add_le_of_fiber_ge_of_irreducible_image
    (markedPoly e' δ c' k) S (d := r)
      (n := Fintype.card (MarkedVar e' δ c')) (h := h')
  rw [heval'] at hb'
  have hn₁ : (d : ℤ) + (t + 1) ≤ r + Fintype.card (MarkedFreeVar e γ c) := by
    exact_mod_cast hb hTi hd hn hfiber
  have hn₂ : (r : ℤ) + h' ≤ Fintype.card (MarkedVar e' δ c') := by
    exact_mod_cast hb' hSi hr (marked_coordinate_ring_dim_le S) hfiber'
  have hz' : (Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) : ℤ) ≤ d + z := by
    exact_mod_cast hz
  have hfree : (Fintype.card (MarkedFreeVar e γ c) : ℤ) +
      (Fintype.card (RepVar e) + Fintype.card (RepVar c)) =
        Fintype.card (MarkedVar e γ c) := by
    simp only [MarkedFreeVar, MarkedVar, Fintype.card_sum, Nat.cast_add]
    lia
  have hcard := card_markedVar (e := e) (γ := γ) (c := c)
  have hcard' := card_markedVar (e := e') (γ := δ) (c := c')
  rw [← he, ← hc] at hcard'
  rw [Fintype.card_sum, Nat.cast_add] at hz'
  lia

/-- The obstructed-family bound without `MarkedFamilySelection` or either closed-family
certificate. The geometric hypotheses are directly on the two prescribed affine families. -/
theorem localLemma_obstructed_bound_on_strata
    {e' δ c' : Q → ℕ} (T : Set (MarkedVar e γ c → k))
    (S : Set (MarkedVar e' δ c' → k)) {d r h' t s z : ℕ}
    (hTi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c))) (markedMap '' T))
    (hSi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e' + δ) ⊕ RepVar (δ + c'))) (markedMap '' S))
    (hd : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞))
    (hr : ringKrullDim (MvPolynomial (RepVar (e' + δ) ⊕ RepVar (δ + c')) k ⧸
      vanishingIdeal k (markedMap '' S)) = (r : WithBot ℕ∞))
    (hresidual : ringKrullDim (MvPolynomial (RepVar e ⊕ RepVar c) k ⧸
      vanishingIdeal k (markedResidualMap '' T)) ≤ (r : WithBot ℕ∞))
    (he : e = e' + δ) (hc : c = δ + c')
    (hz : Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤ d + z)
    (hfiber : ∀ y ∈ markedMap '' T, ((t + 1 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))))
    (hfiber' : ∀ y ∈ markedMap '' S, (h' : WithBot ℕ∞) ≤
      @topologicalKrullDim {x : MarkedVar e' δ c' → k // x ∈ S ∧ markedMap x = y}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e' δ c'))))
    (hHom : (h' : ℤ) =
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s)
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)))
    (hE' : 0 ≤ eulerForm Q (fun i ↦ (e' i : ℤ)) (fun i ↦ (c' i : ℤ))) :
    (t : ℤ) + 1 + eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) + s ≤ z ∧
      0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) := by
  have hb := markedMap_two_step_count_on_strata T S hTi hSi hd hr hresidual he hc hz
    hfiber hfiber' hHom
  rw [hbalance, add_zero] at hb
  exact ⟨le_trans (le_add_of_nonneg_right hE') hb, hE⟩

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Actual Hom-space dimension bounds a saturated marked stratum fibre. The stratum can
be an arbitrary subset: closedness, component selection, and constructibility are unnecessary. -/
theorem finrank_homSpace_le_fiber_dimension_on_stratum
    (T : Set (MarkedVar e γ c → k))
    (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c))
    (hmax : ∀ f : homSpace A B, vertexRank f ≤ γ)
    (hstd : ∃ f : homSpace A B, IsStdMarked f.val)
    (hmarked : ∀ x ∈ T, eval x (markedDet e γ c k) ≠ 0)
    (hsaturated : ∀ x, eval x (markedDet e γ c k) ≠ 0 →
      markedMap x = coords A B → x ∈ T) :
    (Module.finrank k (homSpace A B) : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = coords A B}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) := by
  have hUeq : T ∩ {x | aeval x (1 : MvPolynomial (MarkedVar e γ c) k) ≠ 0} = T := by
    simp
  have hb := finrank_homSpace_le_topologicalKrullDim_fiber_markedMap_restrict
    (C := T) (u₀ := 1) A B hmax hstd
    (fun x hx ↦ hmarked x hx.1)
    (fun x hx hxy ↦ ⟨hsaturated x hx hxy, by simp⟩)
  rw [hUeq] at hb
  exact hb

/-- Hom bound with the fibre hypothesis discharged from the actual Hom spaces on a
saturated stratum. Only irreducibility of its image is required. -/
theorem localLemma_hom_bound_of_saturated_stratum
    (T : Set (MarkedVar e γ c → k)) {d h z : ℕ}
    (hTi : @IsIrreducible _
      (affineZariskiTopology k (RepVar (e + γ) ⊕ RepVar (γ + c))) (markedMap '' T))
    (hd : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞))
    (hz : Fintype.card (RepVar (e + γ) ⊕ RepVar (γ + c)) ≤ d + z)
    (hmarked : ∀ x ∈ T, eval x (markedDet e γ c k) ≠ 0)
    (hsaturated : ∀ x, eval x (markedDet e γ c k) ≠ 0 →
      markedMap x ∈ markedMap '' T → x ∈ T)
    (hmax : ∀ (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c)),
      coords A B ∈ markedMap '' T → ∀ f : homSpace A B, vertexRank f ≤ γ)
    (hHom : ∀ (A : CoordRep k Q (e + γ)) (B : CoordRep k Q (γ + c)),
      coords A B ∈ markedMap '' T → h ≤ Module.finrank k (homSpace A B))
    (hbalance : eulerForm Q (fun i ↦ ((e + γ) i : ℤ))
      (fun i ↦ ((γ + c) i : ℤ)) = 0)
    (hE : 0 ≤ eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ))) : h ≤ z := by
  apply localLemma_hom_bound_on_stratum T hTi hd hz _ hbalance hE
  intro y hy
  let A := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).1
  let B := ((pairCoordsEquiv (e + γ) (γ + c) k).symm y).2
  have hcoord : coords A B = y := coords_pairCoordsEquiv_symm y
  have hmem : coords A B ∈ markedMap '' T := hcoord.symm ▸ hy
  have hstd : ∃ f : homSpace A B, IsStdMarked f.val := by
    apply (mem_image_markedMap_iff A B).mp
    obtain ⟨x, hx, hxy⟩ := hmem
    exact ⟨x, hmarked x hx, hxy⟩
  have hb := finrank_homSpace_le_fiber_dimension_on_stratum T A B
    (hmax A B hmem) hstd hmarked (fun x hx hxy ↦ hsaturated x hx (hxy ▸ hmem))
  rw [hcoord] at hb
  have hh : (h : WithBot ℕ∞) ≤ (Module.finrank k (homSpace A B) : WithBot ℕ∞) := by
    exact_mod_cast hHom A B hmem
  exact hh.trans hb

omit [IsAlgClosed k] in
/-- Euler's identity turns the second affine map-fibre dimension into `E(e,c) + s` using
actual Hom and Ext spaces, as required by `localLemma_obstructed_bound_on_strata`. -/
theorem hom_dimension_eq_euler_add_ext (K : CoordRep k Q e) (C : CoordRep k Q c) :
    (Module.finrank k (homSpace K C) : ℤ) =
      eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) +
        Module.finrank k (extSpace K C) := by
  have he := finrank_homSpace_sub_finrank_extSpace K C
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at he
  lia

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- All component selection, constructible refinement, density, and principal-open shrinking
for the frozen `MarkedFamilySelection` proposition. The only remaining parameter is the
lower half of the generic closed-fibre theorem, separately stated for arbitrary polynomial
maps. The numerical local bounds above do not use this parameter. -/
theorem markedFamilySelection_of_genericClosedFiberLowerBound
    [∀ i j : Q, Finite (i ⟶ j)]
    (hLower : GenericClosedFiberLowerBound k (MarkedVar e γ c)
      (RepVar (e + γ) ⊕ RepVar (γ + c))) : MarkedFamilySelection (k := k) e γ c := by
  intro T d h hT hTi hmarked hd hfiber
  let P := markedPoly e γ c k
  have heval : (fun x j ↦ aeval x (P j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  have hcomp := exists_component_fiber_bound P T (d := d)
  rw [heval] at hcomp
  obtain ⟨i, hdom, y, hy, hb⟩ := hcomp hTi hd
  obtain ⟨u₀, hU, hUT, hC, hCi⟩ := exists_basicOpen_subset_inter_irreducibleComponent hT i
  let C : Set (MarkedVar e γ c → k) := Subtype.val '' i.val
  let U := C ∩ {x | aeval x u₀ ≠ 0}
  have hI : vanishingIdeal k (markedMap '' U) = vanishingIdeal k (markedMap '' T) := by
    have hi := vanishingIdeal_image_basicOpen_eq P u₀ hC hCi hU
    rw [heval] at hi
    exact hi.trans hdom
  have hdU : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' U)) = (d : WithBot ℕ∞) := by
    rw [hI, hd]
  have hthreshold : ((d + h : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (MarkedVar e γ c) k ⧸ vanishingIdeal k C) := by
    rw [Nat.cast_add, add_comm]
    exact (add_le_add (hfiber y hy) (le_refl (d : WithBot ℕ∞))).trans hb
  have hlow := hLower P C u₀ d h hC hCi hU
  rw [heval] at hlow
  obtain ⟨g, hg, hgfiber⟩ := hlow hdU hthreshold
  let u := u₀ * aeval P g
  let V := C ∩ {x | aeval x u ≠ 0}
  have hV (x : MarkedVar e γ c → k) : x ∈ V ↔ x ∈ U ∧ aeval (markedMap x) g ≠ 0 := by
    simp only [V, U, u, Set.mem_inter_iff, Set.mem_ofPred_eq, map_mul,
      mul_ne_zero_iff, comp_aeval_apply]
    rw [congrFun heval x]
    tauto
  have hVsub : V ⊆ U := fun x hx ↦ ((hV x).mp hx).1
  have hVne : V.Nonempty := by
    have hex : ∃ y ∈ markedMap '' U, aeval y g ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hg hnone
    obtain ⟨y, ⟨x, hx, rfl⟩, hxg⟩ := hex
    exact ⟨x, (hV x).mpr ⟨hx, hxg⟩⟩
  have hIV : vanishingIdeal k (markedMap '' V) = vanishingIdeal k (markedMap '' T) := by
    have hi := vanishingIdeal_image_basicOpen_eq P u hC hCi hVne
    rw [heval] at hi
    exact hi.trans hdom
  have hVDim : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' V)) = (d : WithBot ℕ∞) := by
    rw [hIV, hd]
  have hVfiber : ∀ y ∈ markedMap '' V, (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k // x ∈ V ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hyg : aeval y g ≠ 0 := hxy ▸ ((hV x).mp hx).2
    have hyU : y ∈ markedMap '' U := ⟨x, hVsub hx, hxy⟩
    have hb := hgfiber y hyU hyg
    have heq : {x : MarkedVar e γ c → k | x ∈ U ∧ markedMap x = y} =
        {x | x ∈ V ∧ markedMap x = y} := by
      ext x
      constructor
      · intro hx
        exact ⟨(hV x).mpr ⟨hx.1, hx.2 ▸ hyg⟩, hx.2⟩
      · intro hx
        exact ⟨hVsub hx.1, hx.2⟩
    change (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x // x ∈ {x : MarkedVar e γ c → k | x ∈ U ∧ markedMap x = y}}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c))) at hb
    rw [heq] at hb
    exact hb
  let F : ClosedMarkedFamily (k := k) e γ c d h :=
    { carrier := C
      isClosed := hC
      isIrreducible := hCi
      basic := u
      isMarked := fun x hx ↦ hmarked x (hUT (hVsub hx))
      image_dimension := hVDim
      fiber_dimension := hVfiber }
  refine ⟨F, ?_, ?_, hIV⟩
  · rw [← closure_affineZariski_eq_zariskiClosure]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · exact hVsub.trans hUT

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The earlier selection interface for irreducible constructible marked families.
The general lower fibre-dimension theorem supplies selection directly; we retain the
irreducible-fibre hypothesis for compatibility with the original statement. -/
theorem exists_closedMarkedFamily_of_irreducible_fibers
    [∀ i j : Q, Finite (i ⟶ j)]
    (T : Set (MarkedVar e γ c → k)) {d h : ℕ}
    (hT : @Topology.IsConstructible _ (affineZariskiTopology k (MarkedVar e γ c)) T)
    (hTirr : @IsIrreducible _ (affineZariskiTopology k (MarkedVar e γ c)) T)
    (hmarked : ∀ x ∈ T, eval x (markedDet e γ c k) ≠ 0)
    (hd : ringKrullDim (MvPolynomial (RepVar (e + γ) ⊕ RepVar (γ + c)) k ⧸
      vanishingIdeal k (markedMap '' T)) = (d : WithBot ℕ∞))
    (hFi : ∀ y ∈ markedMap '' T, @IsIrreducible _
      (affineZariskiTopology k (MarkedVar e γ c)) {x | x ∈ T ∧ markedMap x = y})
    (hfiber : ∀ y ∈ markedMap '' T, (h : WithBot ℕ∞) ≤ @topologicalKrullDim
      {x : MarkedVar e γ c → k // x ∈ T ∧ markedMap x = y}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (MarkedVar e γ c)))) :
    ∃ F : ClosedMarkedFamily (k := k) e γ c d h,
      F.carrier ⊆ zariskiClosure k T ∧
      F.carrier ∩ {x | aeval x F.basic ≠ 0} ⊆ T ∧
      vanishingIdeal k (markedMap '' (F.carrier ∩ {x | aeval x F.basic ≠ 0})) =
        vanishingIdeal k (markedMap '' T) := by
  have _ := hFi
  apply markedFamilySelection_of_genericClosedFiberLowerBound
    exists_poly_forall_fiber_dimension_ge T d h hT _ hmarked hd hfiber
  simpa only [aeval_eq_eval, eval_markedPoly] using
    isIrreducible_affineZariski_image_poly (markedPoly e γ c k) hTirr

end Quiver.RepSpace
