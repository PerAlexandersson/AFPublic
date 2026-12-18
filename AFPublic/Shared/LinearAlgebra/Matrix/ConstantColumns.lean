/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.Matrix.GcdCofactorIndependence
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Constant columns from relations between maximal minors

A scalar relation between signed maximal minors gives a constant vector in the column
space over the fraction field. Extending an independent family of such vectors by
original columns bounds the total degree of a homogeneous column basis.
-/

public section

open scoped BigOperators

namespace Matrix

variable {k σ : Type*} [Field k] {n : ℕ}

private theorem constantRelation_mem_range
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k))
    (hM : LinearIndependent (FractionRing (MvPolynomial σ k))
      (M.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).col)
    (v : Fin (n + 1) → k) (hv : Fintype.linearCombination k (signedMaximalMinor M) v = 0) :
    (fun i => algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
      (MvPolynomial.C (v i))) ∈ LinearMap.range
        (M.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).mulVecLin := by
  let R := MvPolynomial σ k
  let K := FractionRing R
  let ι := algebraMap R K
  let c : Fin (n + 1) → R := fun i => MvPolynomial.C (v i)
  apply mem_range_of_det_borderColumn_eq_zero _ _ hM
  have he : borderColumn (M.map ι) (fun i => ι (c i)) = (borderColumn M c).map ι := by
    apply Matrix.ext
    intro i j
    cases j using Fin.cases <;> rfl
  change (borderColumn (M.map ι) (fun i => ι (c i))).det = 0
  rw [he]
  have hdet : (borderColumn M c).det = 0 := by
    rw [det_borderColumn]
    simpa only [c, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul] using hv
  exact (ι.map_det (borderColumn M c)).symm.trans (by rw [hdet, map_zero])

/-- A homogeneous linear matrix of full column rank has a homogeneous polynomial
column basis over the fraction field whose total degree is at most the dimension of
the scalar span of its signed maximal minors minus one. -/
theorem exists_constant_columns
    (M : Matrix (Fin (n + 1)) (Fin n) (MvPolynomial σ k))
    (hlin : ∀ i j, (M i j).IsHomogeneous 1)
    (hi : LinearIndependent (FractionRing (MvPolynomial σ k))
      (M.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).col) :
    let R := MvPolynomial σ k
    let K := FractionRing R
    let ι := algebraMap R K
    ∃ (N : Matrix (Fin (n + 1)) (Fin n) R) (w : Fin n → ℕ),
      LinearIndependent K (N.map ι).col ∧
        (∀ j, (N.map ι).col j ∈ LinearMap.range (M.map ι).mulVecLin) ∧
        (∀ i j, (N i j).IsHomogeneous (w j)) ∧
        (∑ j, w j) + 1 ≤
          Module.finrank k (Submodule.span k (Set.range (signedMaximalMinor M))) := by
  classical
  intro R K ι
  let : Algebra k K := (ι.comp (MvPolynomial.C : k →+* R)).toAlgebra
  let A := M.map ι
  let L := Fintype.linearCombination k (signedMaximalMinor M)
  let r := Module.finrank k (LinearMap.ker L)
  let b := Module.finBasis k (LinearMap.ker L)
  let v (j : Fin r) : Fin (n + 1) → k := (b j : LinearMap.ker L)
  let vK (j : Fin r) : Fin (n + 1) → K := fun i => ι (MvPolynomial.C (v j i))
  have hv : LinearIndependent k v :=
    b.linearIndependent.map_injOn (LinearMap.ker L).subtype Subtype.val_injective.injOn
  have hvK : LinearIndependent K vK := by
    change LinearIndependent K (fun j => algebraMap k K ∘ v j)
    exact linearIndependent_algebraMap_comp_iff.mpr hv
  have hvW (j : Fin r) : vK j ∈ LinearMap.range A.mulVecLin :=
    constantRelation_mem_range M hi (v j) (b j).property
  have hL : LinearMap.range L = Submodule.span k (Set.range (signedMaximalMinor M)) :=
    Fintype.range_linearCombination _ _
  have hr : Module.finrank k (Submodule.span k (Set.range (signedMaximalMinor M))) + r =
      n + 1 := by
    rw [← hL]
    simpa only [Module.finrank_pi, Fintype.card_fin] using L.finrank_range_add_finrank_ker
  -- Extend by original columns and keep track of the two kinds of basis vectors.
  let s := Set.range vK
  let t := s ∪ Set.range A.col
  have hs : LinearIndepOn K id s := hvK.linearIndepOn_id
  have hst : s ⊆ t := Set.subset_union_left
  let u := hs.extend hst
  have hu : u ⊆ t := hs.extend_subset hst
  have hsu : s ⊆ u := hs.subset_extend hst
  have ht : t.Finite := (Set.finite_range vK).union (Set.finite_range A.col)
  let : Fintype u := (ht.subset hu).fintype
  let J := (u \ s : Set (Fin (n + 1) → K))
  let : Fintype J := (ht.subset hu).sdiff.fintype
  let e : (Fin r ⊕ J) ≃ u :=
    (Equiv.sumCongr (Equiv.ofInjective vK hvK.injective) (Equiv.refl J)).trans
      (Equiv.Set.sumDiffSubset hsu)
  have huW : u ⊆ LinearMap.range A.mulVecLin := hu.trans <| by
    apply Set.union_subset
    · rintro _ ⟨j, rfl⟩
      exact hvW j
    · rw [range_mulVecLin]
      exact Submodule.subset_span
  have hspan : Submodule.span K u = LinearMap.range A.mulVecLin := by
    rw [range_mulVecLin]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · simpa only [range_mulVecLin] using huW
    · exact Set.subset_union_right.trans (hs.subset_span_extend hst)
  have huI : LinearIndependent K (Subtype.val : u → Fin (n + 1) → K) :=
    (hs.linearIndepOn_extend hst).linearIndependent
  have hcard : Fintype.card u = n := by
    rw [← finrank_span_eq_card huI, Subtype.range_coe_subtype]
    change Module.finrank K (Submodule.span K u) = n
    have hiA : LinearIndependent K A.col := hi
    rw [hspan, range_mulVecLin, finrank_span_eq_card hiA, Fintype.card_fin]
  let f : Fin n ≃ (Fin r ⊕ J) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_congr e).trans hcard)).symm
  have hchoose (j : J) : ∃ a : Fin n, A.col a = j.val :=
    (hu j.property.1).resolve_left j.property.2
  choose a ha using hchoose
  let col : (Fin r ⊕ J) → Fin (n + 1) → R :=
    Sum.elim (fun j i => MvPolynomial.C (v j i)) (fun j => M.col (a j))
  let deg : (Fin r ⊕ J) → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let N : Matrix (Fin (n + 1)) (Fin n) R := fun i j => col (f j) i
  have hcol : (N.map ι).col = Subtype.val ∘ e ∘ f := by
    funext j
    change (fun i => ι (col (f j) i)) = (e (f j)).val
    generalize f j = p
    cases p with
    | inl j => rfl
    | inr j => exact ha j
  refine ⟨N, deg ∘ f, ?_, ?_, ?_, ?_⟩
  · rw [hcol]
    exact huI.comp _ (e.injective.comp f.injective)
  · intro j
    rw [hcol]
    exact huW (e (f j)).property
  · intro i j
    change (col (f j) i).IsHomogeneous (deg (f j))
    generalize f j = p
    cases p with
    | inl j => exact MvPolynomial.isHomogeneous_C _ _
    | inr j => exact hlin i (a j)
  · have hdeg : (∑ j, (deg ∘ f) j) = Fintype.card J := by
      rw [show (∑ j, (deg ∘ f) j) = (∑ j, deg j) from f.sum_comp deg,
        Fintype.sum_sum_type]
      simp [deg]
    have hcount : r + Fintype.card J = n := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e).trans hcard
    lia

end Matrix
