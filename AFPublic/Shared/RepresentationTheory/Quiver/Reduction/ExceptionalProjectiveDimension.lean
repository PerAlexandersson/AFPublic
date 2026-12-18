/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/

module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SchurSubprojective
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.IntegralPathBasis
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.SupportVanishing
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PathProjectiveHomDimensions
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ProjectiveVertex
public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces

/-!
# The exceptional projective dimension dichotomy

## Main declarations

* `eq_pathDimensionZ_of_nonnegative_projective_coefficients`: integral numerical classification.
* `exceptional_projective_dimension_dichotomy`: either the universal-projective Hom premise
  holds, or the exceptional dimension is an actual vertex-projective path-count dimension.

Source: companion revision 6b849680, `models-proposition-1`, exact perpendicular category;
DW Theorems 2.28 and 2.39. This is algebra, not a geometric provider. We use the proved integral
projective basis and Schur splitting, without assuming classification of projective modules.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

variable {Q : Type} [Fintype Q] [Quiver.{0} Q]
variable [∀ i j : Q, Fintype (i ⟶ j)]

/-- Nonnegative projective coordinates and self-Euler one force one vertex projective. -/
theorem eq_pathDimensionZ_of_nonnegative_projective_coefficients [DecidableEq Q]
    {height : Q → ℕ} (hQ : IsAcyclicBy height) (e : Q → ℕ)
    (ha : ∀ i, 0 ≤ eulerForm Q (fun j ↦ (e j : ℤ)) (Pi.single i 1))
    (hee : eulerForm Q (fun j ↦ (e j : ℤ)) (fun j ↦ (e j : ℤ)) = 1) :
    ∃ v, (fun j ↦ (e j : ℤ)) = pathDimensionZ Q v := by
  let _ (i j : Q) : Finite (Path i j) := finite_paths_of_height hQ i j
  let a := fun i ↦ eulerForm Q (fun j ↦ (e j : ℤ)) (Pi.single i 1)
  have hp (i : Q) : pathDimensionZ Q i i = 1 := by
    let := path_self_subsingleton hQ i
    change (Nat.card (Path i i) : ℤ) = 1
    exact_mod_cast (Nat.card_eq_one_iff_unique.mpr
      ⟨inferInstance, ⟨Path.nil⟩⟩ : Nat.card (Path i i) = 1)
  have hx := pathDimensionZ_expansion (fun j ↦ (e j : ℤ))
  have hle (i : Q) : a i ≤ (e i : ℤ) := by
    have h := Finset.single_le_sum (f := fun j ↦ a j * pathDimensionZ Q j i)
      (fun j _ ↦ mul_nonneg (ha j) (Int.natCast_nonneg _)) (Finset.mem_univ i)
    rw [hp, mul_one] at h
    exact h.trans_eq (congrFun hx i).symm
  have hs : ∑ i, (e i : ℤ) * a i = 1 := by
    exact (eulerForm_right_basis (fun i ↦ (e i : ℤ)) (fun i ↦ (e i : ℤ))).symm.trans hee
  have hn (i : Q) : 0 ≤ (e i : ℤ) * a i := mul_nonneg (Int.natCast_nonneg _) (ha i)
  obtain ⟨v, _, hv⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hn i)).mp
    (show 0 < ∑ i, (e i : ℤ) * a i by rw [hs]; norm_num)
  have hvle : (e v : ℤ) * a v ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ ↦ hn i) (Finset.mem_univ v)
  have hav : a v = 1 := by nlinarith [ha v, hle v, Int.natCast_nonneg (e v)]
  have hev : (e v : ℤ) = 1 := by rw [hav] at hv hvle; lia
  have hrest : ∑ i ∈ Finset.univ.erase v, (e i : ℤ) * a i = 0 := by
    have h := Finset.sum_erase_add Finset.univ (fun i ↦ (e i : ℤ) * a i)
      (Finset.mem_univ v)
    rw [hs, hav, hev] at h
    linarith
  have haz (i : Q) (hi : i ≠ v) : a i = 0 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hn j)).mp hrest i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    nlinarith [ha i, hle i]
  refine ⟨v, ?_⟩
  ext i
  rw [congrFun hx i]
  change ∑ j, a j * pathDimensionZ Q j i = pathDimensionZ Q v i
  rw [Finset.sum_eq_single v (fun j _ hj ↦ by rw [haz j hj]; simp) (by simp), hav, one_mul]

variable {k : Type} [Field k] {e : Q → ℕ} (E : CoordRep k Q e)

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The general exceptional branch reduces to literal projective-dimension deletion.
The first alternative is exactly the premise of the constructed universal projectives. -/
theorem exceptional_projective_dimension_dichotomy {height : Q → ℕ}
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (hQ : IsAcyclicBy height) (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E)) :
    (∀ v, Subsingleton (homSpace E (vertexProjective (k := k) v))) ∨
      ∃ v, e = fun j ↦ Nat.card (Path v j) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  by_cases h : ∀ v, Subsingleton (homSpace E (vertexProjective (k := k) v))
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨v, hv⟩ := h
    let := hv
    obtain ⟨f, hf⟩ := exists_ne (0 : homSpace E (vertexProjective (k := k) v))
    have ha (i : Q) : 0 ≤ eulerForm Q (fun j ↦ (e j : ℤ)) (Pi.single i 1) := by
      let S : CoordRep k Q (Pi.single i 1) := 0
      let := ext_subsingleton_of_schur_map_to_vertexProjective E he hEnd v f hf S
      have h := finrank_homSpace_sub_finrank_extSpace E S
      simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      have hε : (fun j ↦ ((Pi.single i (1 : ℕ) : Q → ℕ) j : ℤ)) =
          (Pi.single i (1 : ℤ) : Q → ℤ) := by
        ext j
        simp [Pi.single_apply]
      rw [hε] at h
      exact h ▸ Int.natCast_nonneg (Module.finrank k (homSpace E S))
    have hee := finrank_homSpace_sub_finrank_extSpace E E
    let := hExt
    simp only [hEnd, Module.finrank_zero_of_subsingleton, Nat.cast_zero, Nat.cast_one,
      sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hee
    obtain ⟨w, hw⟩ := eq_pathDimensionZ_of_nonnegative_projective_coefficients hQ e ha hee.symm
    refine ⟨w, funext fun i ↦ ?_⟩
    have hwi : (e i : ℤ) = (Nat.card (Path w i) : ℤ) := congrFun hw i
    exact_mod_cast hwi

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The projective alternative retains actual Ext vanishing, not just its dimension vector. -/
theorem exceptional_projective_dichotomy [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {height : Q → ℕ} (hQ : IsAcyclicBy height) (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (hExt : Subsingleton (extSpace E E)) :
    (∀ v, Subsingleton (homSpace E (vertexProjective (k := k) v))) ∨
      ∃ v, (e = fun j ↦ Nat.card (Path v j)) ∧
        ∀ (d : Q → ℕ) (B : CoordRep k Q d), Subsingleton (extSpace E B) := by
  classical
  by_cases h : ∀ v, Subsingleton (homSpace E (vertexProjective (k := k) v))
  · exact Or.inl h
  · obtain ⟨v, hv⟩ :=
      (exceptional_projective_dimension_dichotomy E hQ he hEnd hExt).resolve_left h
    have hn := h
    push Not at hn
    obtain ⟨w, hw⟩ := hn
    let := hw
    obtain ⟨f, hf⟩ := exists_ne (0 : homSpace E (vertexProjective (k := k) w))
    exact Or.inr ⟨v, hv, fun _ B ↦
      ext_subsingleton_of_schur_map_to_vertexProjective E he hEnd w f hf B⟩

end Quiver.RepSpace.Reduction
