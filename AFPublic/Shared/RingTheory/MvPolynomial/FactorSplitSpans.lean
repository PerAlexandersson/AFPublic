/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.UniqueFactorizationDomain.SquarefreeProducts
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans

/-!
# Product spans and separation by restricted rows

## Main declarations

* `Submodule.span_range_independent_product`: independent products span products of spaces.
* `MvPolynomial.span_range_eq_of_associated_values`: projectively equal polynomial families
  have equal spans.
* `Quiver.RepSpace.column_eq_zero_of_restricted_rows_span`: any spanning row family
  separates the column span, without a finite-dimensional assumption.
* `MvPolynomial.associated_values_of_associated_products`: projective uniqueness in a
  squarefree product space.
* `Finset.rectangle_of_product_rectangle`: cancellation of the other rectangular factors.
* `MvPolynomial.eq_zero_of_eval_eq_zero_on_nonvanishing`: extension off a principal open.
* `MvPolynomial.span_range_eq_span_singleton_of_eval_rectangle`: rank one from a nonzero pivot.

Source: companion `factors-proposition-1`, the split-evaluation argument.
-/

public section

noncomputable section

namespace Submodule

variable {k A I : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype I]

/-- Independent evaluation choices turn a product of spans into the span of products. -/
theorem span_range_independent_product {X : I → Type*} (f : ∀ i, X i → A) :
    span k (Set.range fun x : ∀ i, X i ↦ ∏ i, f i (x i)) =
      ∏ i, span k (Set.range (f i)) := by
  classical
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i ↦ f i (x i), fun {_} _ ↦ Set.mem_range_self _, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose x hx using fun i ↦ hg (Finset.mem_univ i)
    exact ⟨x, by simp only [hx]⟩

/-- Products of elements in the indicated spaces belong to the product subspace. -/
theorem independent_product_mem (M : I → Submodule k A) (f : I → A)
    (hf : ∀ i, f i ∈ M i) : (∏ i, f i) ∈ ∏ i, M i := by
  classical
  suffices ∀ J : Finset I, (∏ i ∈ J, f i) ∈ ∏ i ∈ J, M i from this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Submodule.one_le.mp le_rfl
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (hf i) ih

/-- Replacing one coordinate in a product gives another element of the product space. -/
theorem coordinate_mul_product_mem [DecidableEq I] (M : I → Submodule k A) (f : I → A)
    (hf : ∀ i, f i ∈ M i) (i : I) {a : A} (ha : a ∈ M i) :
    a * (∏ j ∈ Finset.univ.erase i, f j) ∈ ∏ j, M j := by
  classical
  let g (j : I) := if j = i then a else f j
  have hg (j) : g j ∈ M j := by
    by_cases hj : j = i
    · subst j
      simpa only [g, ite_eq_left] using ha
    · simpa only [g, hj, ite_false] using hf j
  have hm := independent_product_mem M g hg
  have he : (∏ j, g j) = a * (∏ j ∈ Finset.univ.erase i, f j) := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
    simp only [g, ite_eq_left]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp only [(Finset.mem_erase.mp hj).1, ite_false]
  exact he ▸ hm

end Submodule

namespace UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- The projective version of uniqueness under squarefree cross products. -/
theorem associated_of_associated_mul_of_squarefree_cross {p q s t : R}
    (hp : p ≠ 0) (hs : s ≠ 0) (hrel : Associated (p * s) (q * t))
    (hpt : Squarefree (p * t)) (hqs : Squarefree (q * s)) : Associated p q := by
  obtain ⟨u, hu⟩ := hrel.symm
  have he : p * s = q * (t * u) := hu.symm.trans (mul_assoc _ _ _)
  have hau : Associated (p * (t * u)) (p * t) := by
    simpa only [mul_assoc] using associated_mul_unit_left (p * t) (u : R) u.isUnit
  exact (associated_of_mul_eq_mul_of_squarefree_cross hp hs he
    (hau.squarefree_iff.mpr hpt) hqs).1

end UniqueFactorizationMonoid

namespace MvPolynomial

variable {k σ X : Type*} [Field k]

/-- Association over a field changes a polynomial family only by pointwise scalar units. -/
theorem span_range_eq_of_associated_values (f g : X → MvPolynomial σ k)
    (h : ∀ x, Associated (f x) (g x)) :
    Submodule.span k (Set.range f) = Submodule.span k (Set.range g) := by
  have hle (f g : X → MvPolynomial σ k) (h : ∀ x, Associated (f x) (g x)) :
      Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := (h x).symm
    obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    rw [← hu, hc, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self x))
  exact le_antisymm (hle f g h) (hle g f fun x ↦ (h x).symm)

/-- A nonzero associated product of sections in prescribed factor spaces determines
all projective factors if the whole product space has squarefree nonzero members. -/
theorem associated_values_of_associated_products {I : Type*} [Fintype I]
    (M : I → Submodule k (MvPolynomial σ k)) (f g : I → MvPolynomial σ k)
    (hf : ∀ i, f i ∈ M i) (hg : ∀ i, g i ∈ M i)
    (hf0 : (∏ i, f i) ≠ 0) (hfac : Associated (∏ i, f i) (∏ i, g i))
    (hsq : ∀ s ∈ ∏ i, M i, s ≠ 0 → Squarefree s) : ∀ i, Associated (f i) (g i) := by
  classical
  have hg0 : (∏ i, g i) ≠ 0 := hfac.ne_zero_iff.mp hf0
  have hfne (i) : f i ≠ 0 := Finset.prod_ne_zero_iff.mp hf0 i (Finset.mem_univ i)
  have hgne (i) : g i ≠ 0 := Finset.prod_ne_zero_iff.mp hg0 i (Finset.mem_univ i)
  intro i
  have hrestf : (∏ j ∈ Finset.univ.erase i, f j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfne j
  have hrestg : (∏ j ∈ Finset.univ.erase i, g j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hgne j
  have he : Associated (f i * ∏ j ∈ Finset.univ.erase i, f j)
      (g i * ∏ j ∈ Finset.univ.erase i, g j) := by
    simpa only [Finset.mul_prod_erase _ _ (Finset.mem_univ i)] using hfac
  apply UniqueFactorizationMonoid.associated_of_associated_mul_of_squarefree_cross
    (hfne i) hrestf he
  · exact hsq _ (Submodule.coordinate_mul_product_mem M g hg i (hf i))
      (mul_ne_zero (hfne i) hrestg)
  · exact hsq _ (Submodule.coordinate_mul_product_mem M f hf i (hg i))
      (mul_ne_zero (hgne i) hrestf)

/-- Associated polynomials give a rectangular evaluation identity at any two points. -/
theorem eval_rectangle_of_associated {p q : MvPolynomial σ k} (h : Associated p q)
    (x y : σ → k) : eval x p * eval y q = eval y p * eval x q := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [← hu, hc]
  simp only [map_mul, eval_C]
  ring

/-- A polynomial vanishing on a nonempty principal open of affine space is zero. -/
theorem eq_zero_of_eval_eq_zero_on_nonvanishing [Infinite k] {p q : MvPolynomial σ k}
    (hq : q ≠ 0) (h : ∀ x : σ → k, eval x q ≠ 0 → eval x p = 0) : p = 0 := by
  have he : q * p = 0 := MvPolynomial.funext fun x ↦ by
    by_cases hx : eval x q = 0 <;> simp [hx, h x]
  exact (mul_eq_zero.mp he).resolve_left hq

/-- A nonzero pivot and the rectangular evaluation identity identify a polynomial
family's span with the line generated by its pivot member. -/
theorem span_range_eq_span_singleton_of_eval_rectangle [Infinite k]
    (f : X → MvPolynomial σ k) (x₀ : σ → k) (y₀ : X)
    (h₀ : eval x₀ (f y₀) ≠ 0)
    (h : ∀ y x, eval x (f y) * eval x₀ (f y₀) = eval x (f y₀) * eval x₀ (f y)) :
    Submodule.span k (Set.range f) = k ∙ f y₀ := by
  have he (y) : f y = (eval x₀ (f y) / eval x₀ (f y₀)) • f y₀ := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, div_mul_eq_mul_div]
    exact (eq_div_iff h₀).mpr ((h y x).trans (mul_comm _ _))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    rw [he y]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine Submodule.span_le.mpr fun z hz ↦ ?_
    rw [Set.mem_singleton_iff.mp hz]
    exact Submodule.subset_span (Set.mem_range_self y₀)

end MvPolynomial

namespace Finset

variable {k I : Type*} [Field k] [Fintype I]

/-- Cancel the rectangular identities of every other factor in a nonzero product. -/
theorem rectangle_of_product_rectangle (f₁ f₂ f₃ f₄ : I → k) (i : I)
    (hprod : (∏ j, f₁ j) * (∏ j, f₂ j) = (∏ j, f₃ j) * (∏ j, f₄ j))
    (h₃ : (∏ j, f₃ j) ≠ 0) (h₄ : (∏ j, f₄ j) ≠ 0)
    (hother : ∀ j, j ≠ i → f₁ j * f₂ j = f₃ j * f₄ j) :
    f₁ i * f₂ i = f₃ i * f₄ i := by
  classical
  have he : ∏ j ∈ Finset.univ.erase i, f₁ j * f₂ j =
      ∏ j ∈ Finset.univ.erase i, f₃ j * f₄ j :=
    Finset.prod_congr rfl fun j hj ↦ hother j (Finset.mem_erase.mp hj).1
  have hn : (∏ j ∈ Finset.univ.erase i, f₃ j * f₄ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      mul_ne_zero (Finset.prod_ne_zero_iff.mp h₃ j (Finset.mem_univ j))
        (Finset.prod_ne_zero_iff.mp h₄ j (Finset.mem_univ j))
  apply mul_right_cancel₀ hn
  calc
    (f₁ i * f₂ i) * (∏ j ∈ Finset.univ.erase i, f₃ j * f₄ j) =
        ∏ j, f₁ j * f₂ j := by
      rw [← he]
      exact Finset.mul_prod_erase Finset.univ (fun j ↦ f₁ j * f₂ j) (Finset.mem_univ i)
    _ = ∏ j, f₃ j * f₄ j := by simpa only [Finset.prod_mul_distrib] using hprod
    _ = _ := (Finset.mul_prod_erase Finset.univ
      (fun j ↦ f₃ j * f₄ j) (Finset.mem_univ i)).symm

end Finset

namespace Quiver.RepSpace

variable {k X Y Z : Type*} [Field k]

/-- Every row family spanning the full row space separates its column space.
This direction needs no finite-dimensionality or polynomial hypothesis. -/
theorem column_eq_zero_of_restricted_rows_span (c : X → Y → k) (j : Z → X)
    (hspan : Submodule.span k (Set.range fun z ↦ c (j z)) = rowSpan c)
    (s : columnSpan c) (hs : ∀ z, s.val (j z) = 0) : s = 0 := by
  let L := spanPairing (fun y x ↦ c x y) s
  have hker : Submodule.span k (Set.range fun z ↦ c (j z)) ≤
      (LinearMap.ker L).map (rowSpan c).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    refine Submodule.mem_map.mpr ⟨⟨c (j z), Submodule.subset_span (Set.mem_range_self (j z))⟩,
      ?_, rfl⟩
    change spanPairing (fun y x ↦ c x y) s _ = 0
    rw [spanPairing_column]
    exact hs z
  have hL : L = 0 := by
    ext r
    have hr : r.val ∈ rowSpan c := r.property
    rw [← hspan] at hr
    obtain ⟨r', hr', he⟩ := Submodule.mem_map.mp (hker hr)
    have heq : r' = r := Subtype.ext he
    rw [← heq]
    exact hr'
  exact spanPairing_injective (fun y x ↦ c x y) (hL.trans (map_zero _).symm)

end Quiver.RepSpace
