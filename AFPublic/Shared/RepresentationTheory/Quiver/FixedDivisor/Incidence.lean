/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.FixedDivisor.Reduction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.HomCount
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.MarkedChart
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Hypersurface
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.Generically
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Rank incidence over a fixed divisor

## Main declarations

* `exists_rankLocus_closure_containing_zeros`: select a nonzero rank on the divisor.
* `closure_rankLocus_ne_univ`: generic Hom zero makes nonzero-rank incidence nondominant.
* `RankChartClosure`: the interface for the common closure of the rank charts.
* `exists_rankLocus_closure_eq_zeros_of_rankChartClosure`: conditional incidence assembly.

Source: companion `fixed-lemma-divisor`, the incidence and codimension count;
Derksen--Weyman, arXiv:math/0608288v2, Appendix `H(α,β)`.
`RankChartClosure` separates chart gluing from incidence selection and dimension counting.
It is proved unconditionally over infinite fields in `FixedDivisor/ChartClosure.lean`.
The existing finite permutation cover alone does not assert this equality.
-/

public section

namespace Quiver.RepSpace

open AlgebraicGeometry MvPolynomial

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α β γ : Q → ℕ}

/-- A finite rank cover of the divisor has one member whose closure contains it.
No constructibility or choice of a generic morphism is needed for this selection. -/
theorem exists_rankLocus_closure_containing_zeros [IsAlgClosed k]
    (τ : AIdx α β ≃ VIdx α β) {f : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B) :
    ∃ γ : Q → ℕ, γ ≤ α ∧ γ ≤ β ∧ γ ≠ 0 ∧
      {x : RepVar α ⊕ RepVar β → k | eval (x ∘ Sum.inl) f = 0} ⊆
        @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ) := by
  classical
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  let D : Set (RepVar α ⊕ RepVar β → k) := {x | eval (x ∘ Sum.inl) f = 0}
  have hD : IsIrreducible D := by
    simpa only [D, eval_rename] using
      isIrreducible_zeros (irreducible_rename_inl (τ := RepVar β) hf)
  let R := {r : (∀ i, Fin (α i + 1)) //
    (∀ i, (r i).val ≤ β i) ∧ (fun i ↦ (r i).val) ≠ 0}
  let Z (r : R) := closure (rankLocus (k := k) α β (fun i ↦ (r.val i).val))
  let T : Finset (Set (RepVar α ⊕ RepVar β → k)) := Finset.univ.image Z
  have hT : ∀ z ∈ T, IsClosed z := by
    intro z hz
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    exact isClosed_closure
  have hcover : D ⊆ ⋃₀ (T : Set (Set (RepVar α ⊕ RepVar β → k))) := by
    intro x hx
    let A := ((pairCoordsEquiv α β k).symm x).1
    let B := ((pairCoordsEquiv α β k).symm x).2
    have hA : eval (arrowCoords α α k A) f = 0 := by
      change eval ((arrowCoords α α k)
        ((arrowCoords α α k).symm (x ∘ Sum.inl))) f = 0
      rwa [(arrowCoords α α k).apply_symm_apply]
    obtain ⟨ψ, hψ, hψne⟩ := (homSpace A B).ne_bot_iff.mp
      (homSpace_ne_bot_of_dvd_schofieldPolyLeft τ hdiv A hA B)
    let φ : homSpace A B := ⟨ψ, hψ⟩
    have hφne : φ ≠ 0 := fun h ↦ hψne (congrArg Subtype.val h)
    have hrank : vertexRank φ ≠ 0 := (vertexRank_eq_zero_iff φ).not.mpr hφne
    let r : R := ⟨fun i ↦ ⟨vertexRank φ i, by
      have := vertexRank_le_left φ i
      lia⟩, vertexRank_le_right φ, hrank⟩
    exact Set.mem_sUnion.mpr ⟨Z r, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩), subset_closure ⟨φ, rfl⟩⟩
  obtain ⟨z, hz, hDz⟩ := isIrreducible_iff_sUnion_isClosed.mp hD T hT hcover
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨fun i ↦ (r.val i).val, fun i ↦ ?_, r.property.1, r.property.2, hDz⟩
  exact Nat.le_of_lt_succ (r.val i).isLt

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- A nonzero-rank stratum cannot be dense when generic Hom vanishes. -/
theorem closure_rankLocus_ne_univ [∀ i j : Q, Finite (i ⟶ j)] [Infinite k] (hγ : γ ≠ 0)
    (hhom : genericHom α β k = 0) :
    @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ) ≠ Set.univ := by
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  obtain ⟨p, hp, hP⟩ := generically_homDimension_eq α β k
  have hsub : rankLocus (k := k) α β γ ⊆ {x | eval x p = 0} := by
    rintro x ⟨φ, hφ⟩
    by_contra hx
    have hdim := (hP x hx).trans hhom
    change Module.finrank k (homSpace _ _) = 0 at hdim
    have := Module.finrank_zero_iff.mp hdim
    have hz : φ = 0 := Subsingleton.elim _ _
    exact hγ (hφ.symm.trans ((vertexRank_eq_zero_iff φ).mpr hz))
  have hc : IsClosed {x | eval x p = 0} := by
    simpa only [Set.compl_ofPred, not_not] using
      (isOpen_affineZariski_eval_ne_zero p).isClosed_compl
  intro hfull
  apply hp
  exact MvPolynomial.funext fun x ↦ closure_minimal hsub hc (hfull.symm ▸ Set.mem_univ x)

/-- Every rank-`γ` pair lies in the closure of the single standard marked chart.
The theorem `rankChartClosure` in `FixedDivisor/ChartClosure.lean` proves this interface
over infinite fields; the reverse inclusion follows directly from the chart rank. -/
@[expose] def RankChartClosure (k : Type u) [Field k] (Q : Type v) [Quiver.{w} Q]
    [Fintype Q] : Prop :=
  ∀ e γ c : Q → ℕ,
    @closure _ (affineZariskiTopology k _) (rankLocus (k := k) (e + γ) (γ + c) γ) =
      @closure _ (affineZariskiTopology k _)
        (markedMap '' {x : MarkedVar e γ c → k | eval x (markedDet e γ c k) ≠ 0})

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem markedOpen_nonempty (e γ c : Q → ℕ) :
    {x : MarkedVar e γ c → k | eval x (markedDet e γ c k) ≠ 0}.Nonempty := by
  let p : MarkedPt e γ c k := ⟨0, 0, fun _ ↦ 1, 0, 0, 0, 0, 0⟩
  refine ⟨markedPtEquiv.symm p, ?_⟩
  change eval (markedPtEquiv.symm p) (markedDet e γ c k) ≠ 0
  rw [eval_markedDet, markedPtEquiv.apply_symm_apply]
  simp [p]

omit [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem isIrreducible_closure_rankLocus [Infinite k]
    (hcharts : RankChartClosure k Q) (hα : γ ≤ α) (hβ : γ ≤ β) :
    @IsIrreducible _ (affineZariskiTopology k _)
      (@closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ)) := by
  let e := α - γ
  let c := β - γ
  have ha : e + γ = α := funext fun i ↦ Nat.sub_add_cancel (hα i)
  have hb : γ + c = β := add_sub_dim_eq hβ
  have hU := isIrreducible_affineZariski_open_nonempty
    (isOpen_affineZariski_eval_ne_zero (markedDet e γ c k)) (markedOpen_nonempty e γ c)
  have hi := isIrreducible_affineZariski_image_poly (markedPoly e γ c k) hU
  have heval : (fun x ↦ fun j ↦ aeval x (markedPoly e γ c k j)) = markedMap :=
    funext fun x ↦ funext (eval_markedPoly x)
  rw [heval] at hi
  let _ : TopologicalSpace (RepVar (e + γ) ⊕ RepVar (γ + c) → k) :=
    affineZariskiTopology k _
  have hirr := hi.closure
  rwa [← hcharts e γ c, ha, hb] at hirr

/-- The rank stratum selected on the divisor has precisely that divisor as closure,
conditional only on the common-closure assertion for the marked charts. -/
theorem exists_rankLocus_closure_eq_zeros_of_rankChartClosure [IsAlgClosed k]
    (hcharts : RankChartClosure k Q) (τ : AIdx α β ≃ VIdx α β)
    (hhom : genericHom α β k = 0) {f : MvPolynomial (RepVar α) k}
    (hf : Irreducible f) (hdiv : ∀ B : CoordRep k Q β, f ∣ schofieldPolyLeft τ B) :
    ∃ γ : Q → ℕ, γ ≤ α ∧ γ ≤ β ∧ γ ≠ 0 ∧
      @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ) =
        {x : RepVar α ⊕ RepVar β → k | eval (x ∘ Sum.inl) f = 0} := by
  let _ : TopologicalSpace (RepVar α ⊕ RepVar β → k) := affineZariskiTopology k _
  obtain ⟨γ, hα, hβ, hγ, hdom⟩ := exists_rankLocus_closure_containing_zeros τ hf hdiv
  have hirr := isIrreducible_closure_rankLocus hcharts hα hβ
  have hf' := irreducible_rename_inl (τ := RepVar β) hf
  have hdom' : {x : RepVar α ⊕ RepVar β → k | eval x (rename Sum.inl f) = 0} ⊆
      @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ) := by
    simpa only [eval_rename] using hdom
  have heq := eq_or_eq_univ_of_isIrreducible_of_zeros_subset hf' isClosed_closure hirr hdom'
  have hclosed := heq.resolve_right (closure_rankLocus_ne_univ hγ hhom)
  refine ⟨γ, hα, hβ, hγ, ?_⟩
  simpa only [eval_rename] using hclosed

/-- The hypersurface dimension identity and the scaling line in the marked fibre give
`⟨α-γ,β-γ⟩ ≤ 0`, without an exact Hom-dimension formula on the divisor. -/
theorem eulerForm_sub_le_zero_of_rankChartClosure [IsAlgClosed k]
    (hcharts : RankChartClosure k Q) (hα : γ ≤ α) (hβ : γ ≤ β) (hγ : γ ≠ 0)
    (hαβ : eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ)) = 0)
    {f : MvPolynomial (RepVar α) k} (hf : Irreducible f)
    (hclosure : @closure _ (affineZariskiTopology k _) (rankLocus (k := k) α β γ) =
      {x : RepVar α ⊕ RepVar β → k | eval (x ∘ Sum.inl) f = 0}) :
    eulerForm Q (fun i ↦ ((α - γ) i : ℤ)) (fun i ↦ ((β - γ) i : ℤ)) ≤ 0 := by
  let e := α - γ
  let c := β - γ
  have ha : e + γ = α := funext fun i ↦ Nat.sub_add_cancel (hα i)
  have hb : γ + c = β := add_sub_dim_eq hβ
  have hbound := ringKrullDim_quotient_image_markedMap_add_one_le
    (e := e) (c := c) (k := k) hγ
  have hI : vanishingIdeal k
      (markedMap '' {x : MarkedVar e γ c → k | eval x (markedDet e γ c k) ≠ 0}) =
      vanishingIdeal k (@closure _ (affineZariskiTopology k _)
        (rankLocus (k := k) (e + γ) (γ + c) γ)) := by
    rw [hcharts e γ c, closure_affineZariski_eq_zariskiClosure,
      vanishingIdeal_zariskiClosure]
  rw [hI, ha, hb, hclosure] at hbound
  have hf' := irreducible_rename_inl (τ := RepVar β) hf
  have hI' : vanishingIdeal k
      {x : RepVar α ⊕ RepVar β → k | eval (x ∘ Sum.inl) f = 0} =
      Ideal.span {rename Sum.inl f} := by
    simpa only [eval_rename] using vanishingIdeal_zeroLocus_span_singleton hf'
  rw [hI', ringKrullDim_quotient_span_singleton_add_one hf'.ne_zero hf'.not_isUnit,
    Nat.card_eq_fintype_card] at hbound
  have hnat : Fintype.card (RepVar α ⊕ RepVar β) ≤ Fintype.card (MarkedVar e γ c) := by
    exact_mod_cast hbound
  have hint : (Fintype.card (RepVar α ⊕ RepVar β) : ℤ) ≤
      Fintype.card (MarkedVar e γ c) := by exact_mod_cast hnat
  have hcard := card_markedVar (e := e) (γ := γ) (c := c)
  rw [ha, hb, hαβ] at hcard
  rw [Fintype.card_sum, Nat.cast_add] at hint
  change eulerForm Q (fun i ↦ (e i : ℤ)) (fun i ↦ (c i : ℤ)) ≤ 0
  lia

end Quiver.RepSpace
