/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import AFPublic.Shared.FieldTheory.OneRelation
import AFPublic.Shared.RingTheory.MvPolynomial.SingleEquation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The polynomial image of a divisor -/

namespace MvPolynomial

variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K]

/-- A source coordinate in the field of the image coordinates has a rational expression
whose denominator is nonzero modulo the defining equation. -/
public theorem exists_divisor_image_fraction (P : ι → MvPolynomial σ k) (x : σ → K)
    {D : MvPolynomial σ k} (hx : ∀ q, aeval x q = 0 ↔ D ∣ q)
    (hi : ∀ i, x i ∈ IntermediateField.adjoin k (Set.range fun j ↦ aeval x (P j))) (i : σ) :
    ∃ u v : MvPolynomial ι k, ¬ D ∣ aeval P v ∧ D ∣ X i * aeval P v - aeval P u := by
  let y : ι → K := fun j ↦ aeval x (P j)
  by_cases hz : x i = 0
  · refine ⟨0, 1, ?_, ?_⟩
    · rw [← hx, map_one, map_one]
      exact one_ne_zero
    · rw [← hx, map_one, map_zero, mul_one, sub_zero, aeval_X]
      exact hz
  obtain ⟨u, v, huv⟩ := (IntermediateField.mem_adjoin_range_iff k y (x i)).mp (hi i)
  have hv : aeval y v ≠ 0 :=
    fun hv ↦ hz (huv.trans (by rw [hv, div_zero]))
  refine ⟨u, v, ?_, ?_⟩
  · rwa [← hx, comp_aeval_apply]
  · rw [← hx, map_sub, map_mul, aeval_X, comp_aeval_apply, comp_aeval_apply]
    exact sub_eq_zero.mpr ((eq_div_iff hv).mp huv)

/-- A polynomial map with equally many source and target coordinates maps a divisor
to a hypersurface if the image coordinates generate its function field. -/
public theorem exists_divisor_image_equation [Finite σ] [Finite ι]
    (P : ι → MvPolynomial σ k) (e : ι ≃ σ) (x : σ → K) {D : MvPolynomial σ k}
    (hD : Irreducible D) (hx : ∀ q, aeval x q = 0 ↔ D ∣ q)
    (hi : ∀ i, x i ∈ IntermediateField.adjoin k (Set.range fun j ↦ aeval x (P j))) :
    ∃ g : MvPolynomial ι k, Irreducible g ∧ ∀ q, D ∣ aeval P q ↔ g ∣ q := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let : Fintype ι := Fintype.ofFinite ι
  let y : ι → K := fun j ↦ aeval x (P j)
  let F := IntermediateField.adjoin k (Set.range x)
  let xF (i : σ) : F := ⟨x i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  have hyF (j : ι) : y j ∈ F := by
    have h := (aeval xF (P j)).property
    change F.val (aeval xF (P j)) ∈ F at h
    rwa [comp_aeval_apply] at h
  obtain ⟨hnx, i, hind⟩ := independent_complement_of_single_equation x hD.ne_zero hx
  have hc := Fintype.card_congr e
  have hny : ¬ AlgebraicIndependent k y := by
    intro hy
    have hle : Fintype.card σ ≤ Fintype.card ι + 1 := by rw [← hc]; exact Nat.le_succ _
    have he := (IntermediateField.independent_complement_of_adjoin x y hy hyF hle hnx).1
    exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (hc.trans he)
  have hcomp : Fintype.card {j : σ // j ≠ i} = Fintype.card σ - 1 := by
    rw [Fintype.card_subtype_compl (fun j : σ ↦ j = i), Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i⟩
  have hle : Fintype.card ι ≤ Fintype.card {j : σ // j ≠ i} + 1 := by
    rw [hc, hcomp, Nat.sub_add_cancel hpos]
  have h' := (IntermediateField.independent_complement_of_adjoin y
    (fun j : {j : σ // j ≠ i} ↦ x j) hind (fun j ↦ hi j) hle hny).2
  obtain ⟨g, hg, he⟩ := exists_single_equation y hny h'
  refine ⟨g, hg, fun q ↦ ?_⟩
  rw [← hx, comp_aeval_apply]
  exact he q

end MvPolynomial
