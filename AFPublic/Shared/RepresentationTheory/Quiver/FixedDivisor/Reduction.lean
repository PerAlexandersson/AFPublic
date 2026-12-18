/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Constructible
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ExtVanishing
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import AFPublic.Shared.RepresentationTheory.Quiver.HomologicalCores
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChartCover
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! # Fixed divisors of Schofield determinants -/

public section

namespace Quiver.RepSpace

open AlgebraicGeometry MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α β γ e : Q → ℕ}

section Semistability

variable {V W : Q → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W} {θ : Q → ℤ}

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- An injective morphism carries every subrepresentation to one of the same weight. -/
theorem IsSemistable.of_injective (hB : IsSemistable θ B) (f : homSpace A B)
    (hf : ∀ i, Function.Injective (f.val i)) : IsSemistable θ A := by
  intro K
  obtain ⟨L, hL⟩ :=
    (show HasSubrepOfDim A (fun i ↦ Module.finrank k (K.carrier i)) from
      ⟨K, fun _ ↦ rfl⟩).of_injective f hf
  simpa only [hL] using hB L

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A subrepresentation of a semistable representation satisfies the same inequalities. -/
theorem IsSemistable.restrict (hA : IsSemistable θ A) (K : Subrep A) :
    IsSemistable θ K.restrict :=
  hA.of_injective K.inclusion (fun _ ↦ Subtype.val_injective)

variable [∀ i, FiniteDimensional k (V i)]

/-- Closedness plus Schofield's Ext criterion turns a single semistable source into
vanishing of the generic Ext. The source need not be general. -/
theorem genericExt_eq_zero_of_isSemistable [IsAlgClosed k]
    (hA : IsSemistable (eulerWeightRight β) A)
    (hV : ∀ i, Module.finrank k (V i) = e i) : genericExt e β k = 0 := by
  let t : ∀ i, V i ≃ₗ[k] (Fin (e i) → k) := fun i ↦
    LinearEquiv.ofFinrankEq _ _ (by simpa using hV i)
  let C : CoordRep k Q e := transport t A
  let f : homSpace C A := ⟨fun i ↦ (t i).symm.toLinearMap, by
    apply (mem_homSpace _ _ _).mpr
    intro i j a
    ext x
    simp [C, transport]⟩
  have hC := hA.of_injective f (fun i ↦ (t i).symm.injective)
  apply genericExt_eq_zero_of_generalSub_weight_nonpos
  intro δ hδ
  obtain ⟨K, hK⟩ := hδ.forall_hasSubrepOfDim C
  have hw := hC K
  rw [weight_eulerWeightRight] at hw
  simpa only [hK] using hw

end Semistability

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The subrepresentation inequalities cut out an open subset of the representation space.
Only finitely many dimension vectors bounded by the ambient dimension occur. -/
theorem isOpen_setOf_isSemistable [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    (θ : Q → ℤ) (α : Q → ℕ) :
    @IsOpen (RepVar α → k) (affineZariskiTopology k (RepVar α))
      {y | IsSemistable θ ((arrowCoords α α k).symm y)} := by
  let _ : TopologicalSpace (RepVar α → k) := affineZariskiTopology k (RepVar α)
  let D := ∀ i, Fin (α i + 1)
  let Bad := {d : D // 0 < weight θ (fun i ↦ (d i).val)}
  let Z (d : Bad) : Set (RepVar α → k) :=
    {y | HasSubrepOfDim ((arrowCoords α α k).symm y) (fun i ↦ (d.val i).val)}
  have hZ : IsClosed (⋃ d : Bad, Z d) :=
    isClosed_iUnion_of_finite (fun d ↦ isClosed_setOf_hasSubrepOfDim _ _)
  have heq : {y | IsSemistable θ ((arrowCoords α α k).symm y)} =
      (⋃ d : Bad, Z d)ᶜ := by
    ext y
    constructor
    · intro hy
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rintro d ⟨K, hK⟩
      have hw := hy K
      have hd := d.property
      simp only [hK] at hw
      lia
    · intro hy K
      have hdim (i : Q) : Module.finrank k (K.carrier i) ≤ α i := by
        simpa using Submodule.finrank_le (K.carrier i)
      by_contra hw
      let d : Bad := ⟨fun i ↦ ⟨Module.finrank k (K.carrier i), by
        have := hdim i
        lia⟩, by exact lt_of_not_ge hw⟩
      exact hy (Set.mem_iUnion.mpr ⟨d, K, fun _ ↦ rfl⟩)
  rw [heq]
  exact hZ.isOpen_compl

/-- Nonpositive Euler pairing with the complementary quotient forces Ext zero to a
subrepresentation, provided Ext to the whole general target vanishes. -/
theorem genericExt_eq_zero_of_generalSub_of_eulerForm_le_zero [IsAlgClosed k]
    (hE : genericExt e β k = 0) (hγ : GeneralSub k γ β)
    (hle : eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ ((β - γ) i : ℤ)) ≤ 0) :
    genericExt e γ k = 0 := by
  obtain ⟨x, hx⟩ := (generically_extDimension_eq e β k).exists_point
  let A := ((pairCoordsEquiv e β k).symm x).1
  let B := ((pairCoordsEquiv e β k).symm x).2
  obtain ⟨L, hL⟩ := hγ.forall_hasSubrepOfDim B
  have hext : Module.finrank k (extSpace A B) = 0 := hx.trans hE
  have hs : Subsingleton (extSpace A B) := Module.finrank_zero_iff.mp hext
  have hq (i : Q) : Module.finrank k ((Fin (β i) → k) ⧸ L.carrier i) = (β - γ) i := by
    have hi := (L.carrier i).finrank_quotient_add_finrank
    simp only [hL, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hi
    change _ = β i - γ i
    lia
  have hle' : eulerForm Q
      (fun i ↦ (Module.finrank k (Fin (e i) → k) : ℤ))
      (fun i ↦ (Module.finrank k ((Fin (β i) → k) ⧸ L.carrier i) : ℤ)) ≤ 0 := by
    simpa only [hq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hle
  have hsmall := (subrep_quotient_vanishing L hs hle').2.2
  let := hsmall
  have hmin := genericExt_le_of_finrank (α := e) (β := γ) A L.restrict (fun i ↦ by simp) hL
  rw [Module.finrank_zero_of_subsingleton (R := k) (M := extSpace A L.restrict)] at hmin
  exact Nat.eq_zero_of_le_zero hmin

/-- A common divisor of the left Schofield polynomials gives nonzero Hom at every
point of its zero locus and for every target. -/
theorem homSpace_ne_bot_of_dvd_schofieldPolyLeft
    (τ : AIdx α β ≃ VIdx α β) {f : MvPolynomial (RepVar α) k}
    (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B)
    (A : CoordRep k Q α) (hA : eval (arrowCoords α α k A) f = 0)
    (B : CoordRep k Q β) : homSpace A B ≠ ⊥ := by
  intro hH
  have hdet := (schofieldDet_ne_zero_iff τ A B).mpr hH
  obtain ⟨g, hg⟩ := hdiv B
  exact hdet (by rw [← eval_schofieldPolyLeft, hg, map_mul, hA, zero_mul])

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The kernel dimension is the complement of the vertex-rank vector. -/
theorem finrank_ker_of_vertexRank {A : CoordRep k Q α} {B : CoordRep k Q β}
    (φ : homSpace A B) (hφ : vertexRank φ = γ) (i : Q) :
    Module.finrank k ((Subrep.ker φ).carrier i) = (α - γ) i := by
  have hi := (φ.val i).finrank_range_add_finrank_ker
  have hr := congrFun hφ i
  change Module.finrank k (LinearMap.range (φ.val i)) = γ i at hr
  simp only [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hi
  change Module.finrank k (LinearMap.ker (φ.val i)) = α i - γ i
  lia

/-- The contradiction at the end of `fixed-lemma-divisor`. A rank stratum contained
in a proper divisor cannot have a semistable source if its complementary Euler
pairing is nonpositive and its image dimension occurs generally in the target. -/
theorem not_isSemistable_of_rank_divisor [IsAlgClosed k] [CharZero k]
    {f : MvPolynomial (RepVar α) k} (hf : f ≠ 0)
    (hγ : GeneralSub k γ β)
    (hle : eulerForm Q (fun i ↦ ((α - γ) i : ℤ))
      (fun i ↦ ((β - γ) i : ℤ)) ≤ 0)
    (hcontain : ∀ (A : CoordRep k Q α) (B : CoordRep k Q β)
      (φ : homSpace A B), vertexRank φ = γ → eval (arrowCoords α α k A) f = 0)
    {A : CoordRep k Q α} {B : CoordRep k Q β} (φ : homSpace A B)
    (hφ : vertexRank φ = γ) : ¬ IsSemistable (eulerWeightRight β) A := by
  intro hA
  have hK := finrank_ker_of_vertexRank φ hφ
  have hE := genericExt_eq_zero_of_isSemistable (hA.restrict (Subrep.ker φ)) hK
  have hsmall := genericExt_eq_zero_of_generalSub_of_eulerForm_le_zero hE hγ hle
  have hγα : γ ≤ α := hφ ▸ vertexRank_le_left φ
  have ha : (fun i ↦ (α - γ) i + γ i) = α := by
    funext i
    exact Nat.sub_add_cancel (hγα i)
  have hg : GeneralSub k (α - γ) α := by
    have h : GeneralSub k (α - γ) (fun i ↦ (α - γ) i + γ i) :=
      generalSub_add_iff.mpr
        ((generalSubrep_iff_genericExt_eq_zero (α - γ) γ k).mpr hsmall)
    rwa [ha] at h
  obtain ⟨y, hy⟩ :=
    (show Generically k (fun y : RepVar α → k ↦ eval y f ≠ 0) from
      ⟨f, hf, fun _ hy ↦ hy⟩).exists_point
  let A' : CoordRep k Q α := (arrowCoords α α k).symm y
  obtain ⟨K', hK'⟩ := hg.forall_hasSubrepOfDim A'
  have hex := exists_hom_vertexRank_of_subrep A' K' hK'
    (fun i ↦ (congrFun ha i).symm) (0 : CoordRep k Q (β - γ))
  have hb : (fun i ↦ γ i + (β - γ) i) = β := add_sub_dim_eq hγ.le
  rw [hb] at hex
  obtain ⟨B', φ', hφ'⟩ := hex
  have hz := hcontain A' B' φ' hφ'
  exact hy (by simpa only [A', LinearEquiv.apply_symm_apply] using hz)

/-- Pairs of representations admitting a morphism with a specified vertex-rank vector. -/
@[expose] def rankLocus (α β γ : Q → ℕ) : Set (RepVar α ⊕ RepVar β → k) :=
  {x | ∃ φ : homSpace ((pairCoordsEquiv α β k).symm x).1
    ((pairCoordsEquiv α β k).symm x).2, vertexRank φ = γ}

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Dominance of a rank stratum over the product divisor forces its image dimension
vector to occur in every target. Closedness is essential here. -/
theorem generalSub_of_zeros_subset_closure_rankLocus [Finite Q]
    [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    {f : MvPolynomial (RepVar α) k} (hf : Irreducible f)
    (hdom : {x : RepVar α ⊕ RepVar β → k | eval (x ∘ Sum.inl) f = 0} ⊆
      @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ)) :
    GeneralSub k γ β := by
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  let _ : TopologicalSpace (RepVar β → k) := affineZariskiTopology k _
  have hc : IsClosed {x : RepVar α ⊕ RepVar β → k |
      HasSubrepOfDim ((arrowCoords β β k).symm (x ∘ Sum.inr)) γ} :=
    (isClosed_setOf_hasSubrepOfDim γ β).preimage (continuous_precomp_affineZariski Sum.inr)
  have hsub : rankLocus (k := k) α β γ ⊆
      {x | HasSubrepOfDim ((arrowCoords β β k).symm (x ∘ Sum.inr)) γ} := by
    rintro x ⟨φ, hφ⟩
    exact ⟨Subrep.range φ, fun i ↦ congrFun hφ i⟩
  have hcl := closure_minimal hsub hc
  obtain ⟨y, hy⟩ := MvPolynomial.exists_eval_eq_zero hf
  apply generalSub_iff_forall_hasSubrepOfDim.mpr
  intro B
  have hx := hcl (hdom (show eval
      ((Sum.elim y (arrowCoords β β k B)) ∘ Sum.inl) f = 0 from hy))
  change HasSubrepOfDim
    ((arrowCoords β β k).symm (arrowCoords β β k B)) γ at hx
  rwa [(arrowCoords β β k).symm_apply_apply B] at hx

/-- Once a rank incidence has exactly the product divisor as its closure and the
codimension count gives the complementary Euler bound, every zero is unstable.
This isolates the geometric part of the determinantal fixed-divisor proof. -/
theorem not_isSemistable_of_closure_rankLocus [IsAlgClosed k] [CharZero k]
    {f : MvPolynomial (RepVar α) k} (hf : Irreducible f)
    (hclosure : @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ) =
      {x : RepVar α ⊕ RepVar β → k | eval (x ∘ Sum.inl) f = 0})
    (hle : eulerForm Q (fun i ↦ ((α - γ) i : ℤ))
      (fun i ↦ ((β - γ) i : ℤ)) ≤ 0)
    (A : CoordRep k Q α) (hA : eval (arrowCoords α α k A) f = 0) :
    ¬ IsSemistable (eulerWeightRight β) A := by
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  let _ : TopologicalSpace (RepVar α → k) := affineZariskiTopology k _
  have hγ : GeneralSub k γ β := generalSub_of_zeros_subset_closure_rankLocus hf
    (fun _ hx ↦ hclosure.symm ▸ hx)
  have hcontain : ∀ (C : CoordRep k Q α) (B : CoordRep k Q β)
      (φ : homSpace C B), vertexRank φ = γ → eval (arrowCoords α α k C) f = 0 := by
    intro C B φ hφ
    have hx : coords C B ∈ rankLocus (k := k) α β γ := by
      change ∃ φ : homSpace ((pairCoordsEquiv α β k).symm (coords C B)).1
        ((pairCoordsEquiv α β k).symm (coords C B)).2, vertexRank φ = γ
      rw [← pairCoordsEquiv_apply, (pairCoordsEquiv α β k).symm_apply_apply (C, B)]
      exact ⟨φ, hφ⟩
    have hz := subset_closure hx
    rwa [hclosure] at hz
  have hc : IsClosed {x : RepVar α ⊕ RepVar β → k |
      ¬ IsSemistable (eulerWeightRight β)
        ((arrowCoords α α k).symm (x ∘ Sum.inl))} :=
    (isOpen_setOf_isSemistable (eulerWeightRight β) α).isClosed_compl.preimage
      (continuous_precomp_affineZariski Sum.inl)
  have hsub : rankLocus (k := k) α β γ ⊆
      {x | ¬ IsSemistable (eulerWeightRight β)
        ((arrowCoords α α k).symm (x ∘ Sum.inl))} := by
    rintro x ⟨φ, hφ⟩
    exact not_isSemistable_of_rank_divisor hf.ne_zero hγ hle hcontain φ hφ
  have hz : coords A (0 : CoordRep k Q β) ∈ closure (rankLocus (k := k) α β γ) := by
    rwa [hclosure]
  have hn := closure_minimal hsub hc hz
  change ¬ IsSemistable (eulerWeightRight β)
    ((arrowCoords α α k).symm (arrowCoords α α k A)) at hn
  rwa [(arrowCoords α α k).symm_apply_apply A] at hn

end Quiver.RepSpace
