/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.LinearAlgebra.CechCubeTensor
import AFPublic.Shared.LinearAlgebra.CechCubeEvaluation
import AFPublic.Shared.LinearAlgebra.CechChartDual
import Mathlib.Tactic

/-! # A determinant pairing using independent orders in the factors -/

namespace CechCube

noncomputable section

open Equiv Matrix

variable {n : ℕ} {I k F R : Type*} [Field k] [Field F] [Algebra k F]
  [CommRing R] [Algebra k R]

private abbrev OrderAt (n : ℕ) (I : Type*) := I × Perm (Fin n)

/-- In an order of the slots, switch each argument once from the base label to the final one. -/
private def step (o : I) (x : OrderAt n I) (j l : Fin n) :=
  if x.2 l < x.2 j then x.1 else o

private def jump (o : I) (x : OrderAt n I) (j : Fin n) (u : Fin n → I → F) : F :=
  ∏ l, if l = j then u l x.1 - u l o else u l (step o x j l)

private theorem sum_jump (o : I) (x : OrderAt n I) (u : Fin n → I → F) :
    ∑ j, jump o x j u = (∏ j, u j x.1) - ∏ j, u j o := by
  let f (r : ℕ) (l : Fin n) := u l (if (x.2 l).val < r then x.1 else o)
  let g (r : ℕ) := ∏ l, f r l
  have he (j : Fin n) : jump o x j u = g ((x.2 j).val + 1) - g (x.2 j).val := by
    unfold jump g
    simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have ht (r : ℕ) (hr : r = (x.2 j).val ∨ r = (x.2 j).val + 1) :
        (∏ l ∈ Finset.univ.erase j, f r l) =
          ∏ l ∈ Finset.univ.erase j, if l = j then u l x.1 - u l o else u l (step o x j l) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hn := (Finset.mem_erase.mp hl).1
      have hne : (x.2 l).val ≠ (x.2 j).val := fun h ↦ hn (x.2.injective (Fin.ext h))
      have hlt : (x.2 l).val < r ↔ x.2 l < x.2 j := by rw [Fin.lt_def]; lia
      simp only [f, step, ite_eq_right hn, hlt]
    rw [ht _ (.inr rfl), ht _ (.inl rfl), ← sub_mul]
    simp [f]
  simp_rw [he]
  rw [Equiv.sum_comp x.2 (fun j ↦ g (j.val + 1) - g j.val), Fin.sum_univ_eq_sum_range
    (fun j ↦ g (j + 1) - g j), Finset.sum_range_sub]
  simp [g, f]

variable [Fintype I]

/-- Total contribution of one slot to the telescoping product, summed over all
orders and final labels. The sum over slots vanishes for regular factors. -/
private def score (o : I) (ℓ : I → F →ₗ[k] k) (u : Fin n → I → F) (j : Fin n) : k :=
  ∑ x : OrderAt n I, ℓ x.1 (jump o x j u)

private theorem score_perm (o : I) (ℓ : I → F →ₗ[k] k) (u : Fin n → I → F)
    (σ : Perm (Fin n)) (j : Fin n) : score o ℓ (u ∘ σ) j = score o ℓ u (σ j) := by
  unfold score
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ ↦ ?_
  apply congrArg (ℓ a)
  unfold jump
  refine Fintype.prod_equiv σ _ _ fun l ↦ ?_
  simp [step, Perm.mul_apply]

private theorem score_zero (o : I) (ℓ : I → F →ₗ[k] k) (u : Fin n → I → F)
    (j : Fin n) (h : ∀ a, u j a = 1) : score o ℓ u j = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [jump, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]), map_zero]

private theorem score_sum (o : I) (ℓ : I → F →ₗ[k] k) (hz : ∑ a, ℓ a = 0)
    (u : Fin n → I → F) (h : ∀ a, ℓ a (∏ j, u j a) = 0) : ∑ j, score o ℓ u j = 0 := by
  unfold score
  rw [Finset.sum_comm]
  simp_rw [← map_sum, sum_jump, map_sub, h, zero_sub]
  rw [Fintype.sum_prod_type_right]
  simp [← LinearMap.sum_apply, hz]

/-- Replace a regular column by the sum of all columns. If a row sum can be
nonzero, some other column is supported on that row alone. -/
private theorem det_score_zero (o : I) (ℓ : Fin n → I → F →ₗ[k] k)
    (hz : ∀ i, ∑ a, ℓ i a = 0) (u : Fin n → Fin n → I → F) (j : Fin n)
    (hu : ∀ i, (∀ a, ℓ i a (∏ l, u l i a) = 0) ∨
      ∃ l ≠ j, ∀ b ≠ i, ∀ a, u l b a = 1) :
    (Matrix.of fun i l ↦ score o (ℓ i) (fun r ↦ u r i) l).det = 0 := by
  let M := Matrix.of fun i l ↦ score o (ℓ i) (fun r ↦ u r i) l
  have he := M.det_updateCol_sum j (fun _ ↦ 1)
  simp only [one_smul] at he
  rw [← show _ = M.det from he, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices (∏ l, (M.updateCol j (fun i ↦ ∑ r, M i r)) (σ l) l) = 0 by rw [this, smul_zero]
  rcases hu (σ j) with h | ⟨l, hl, h⟩
  · rw [Finset.prod_eq_zero (Finset.mem_univ j)]
    rw [Matrix.updateCol_self]
    exact score_sum o _ (hz _) _ h
  · rw [Finset.prod_eq_zero (Finset.mem_univ l)]
    rw [Matrix.updateCol_ne hl]
    exact score_zero o _ _ _ (h _ (σ.injective.ne hl))

/-- Row `j` is a difference in factor `j`. In factor `i` use the final label
if slot `j` precedes slot `i` in the order chosen in that factor. -/
private def edge (o : I) (x : Fin n → OrderAt n I) (j : Fin n) (f : (Fin n → I) → R) : R :=
  let y := fun i ↦ step o (x i) i j
  f (Function.update y j (x j).1) - f y

private def box (o : I) (P : (Fin n → I) → R →ₗ[k] k) (f : Fin n → (Fin n → I) → R) :=
  ∑ x : Fin n → OrderAt n I, P (fun i ↦ (x i).1) (Matrix.of fun j l ↦ edge o x j (f l)).det

private def pureChart (e : Fin n → F →ₐ[k] R) (u : Fin n → I → F) (y : Fin n → I) :=
  ∏ i, e i (u i (y i))

omit [Fintype I] in
private theorem edge_pure (o : I) (e : Fin n → F →ₐ[k] R) (x : Fin n → OrderAt n I)
    (j : Fin n) (u : Fin n → I → F) :
    edge o x j (pureChart e u) =
      ∏ i, e i (if j = i then u i (x i).1 - u i o else u i (step o (x i) i j)) := by
  unfold edge pureChart
  simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self, ite_true, map_sub, sub_mul]
  have hi (i : Fin n) (hi : i ∈ Finset.univ.erase j) : i ≠ j := (Finset.mem_erase.mp hi).1
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun i h ↦ by
      rw [Function.update_of_ne (hi i h), ite_eq_right (hi i h).symm]
  · congr 1
    · simp [step]
    exact Finset.prod_congr rfl fun i h ↦ by rw [ite_eq_right (hi i h).symm]

/-- On products of single-factor functions, the pairing factors as a determinant.
In each permutation term, regroup the factors and relabel the orders. -/
private theorem box_pure (o : I) (e : Fin n → F →ₐ[k] R)
    (ℓ : Fin n → I → F →ₗ[k] k) (P : (Fin n → I) → R →ₗ[k] k)
    (hp : ∀ x (v : Fin n → F), P x (∏ i, e i (v i)) = ∏ i, ℓ i (x i) (v i))
    (u : Fin n → Fin n → I → F) :
    box o P (fun l ↦ pureChart e (u l)) =
      (Matrix.of fun i l ↦ score o (ℓ i) (fun r ↦ u r i) l).det := by
  have he (σ : Perm (Fin n)) (x : Fin n → OrderAt n I) :
      P (fun i ↦ (x i).1) (∏ j, edge o x j (pureChart e (u (σ j)))) =
        ∏ i, ℓ i (x i).1 (jump o (x i) i (fun r ↦ u (σ r) i)) := by
    simp_rw [edge_pure]
    rw [Finset.prod_comm]
    simp_rw [← map_prod]
    exact hp _ _
  unfold box
  simp_rw [← Matrix.det_transpose (Matrix.of _), Matrix.det_apply, Matrix.transpose_apply,
    Matrix.of_apply, Units.smul_def, map_sum, map_zsmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [he, ← Finset.smul_sum]
  rw [← Fintype.prod_sum (fun i (x : OrderAt n I) ↦
    ℓ i x.1 (jump o x i (fun r ↦ u (σ r) i)))]
  exact congrArg (fun z : k ↦ (Perm.sign σ : ℤ) • z) <|
    Finset.prod_congr rfl fun i _ ↦ score_perm o (ℓ i) (fun r ↦ u r i) σ i

private def volumeMap (o : I) (P : (Fin n → I) → R →ₗ[k] k) :
    (Fin n → (Fin n → I) → R) →ₘₗ[k] k :=
  ∑ x : Fin n → OrderAt n I,
    let d : ((Fin n → I) → R) →ₗ[k] (Fin n → R) :=
      { toFun := fun f j ↦ edge o x j f
        map_add' := fun f g ↦ by ext; simp [edge, add_sub_add_comm]
        map_smul' := fun c f ↦ by ext; simp [edge, smul_sub] }
    (P (fun i ↦ (x i).1)).compMultilinearMap
      ((Matrix.detRowAlternating.toMultilinearMap.restrictScalars k).compLinearMap fun _ ↦ d)

private theorem volumeMap_apply (o : I) (P : (Fin n → I) → R →ₗ[k] k)
    (f : Fin n → (Fin n → I) → R) : volumeMap o P f = box o P f := by
  rw [volumeMap, _root_.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Matrix.det_transpose]
  rfl

omit [Fintype I] in
private theorem zero_on_span {M : Type*} [AddCommGroup M] [Module k M]
    (V : (Fin n → M) →ₘₗ[k] k) {U : Type*} (p : U → M)
    (S : Fin n → Set U) (h : ∀ u, (∀ i, u i ∈ S i) → V (p ∘ u) = 0)
    (f : Fin n → M) (hf : ∀ i, f i ∈ Submodule.span k (p '' S i)) : V f = 0 := by
  classical
  simp_rw [Set.image_eq_range, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  choose c hc using hf
  have he : f = fun i ↦ ∑ j ∈ (c i).support, c i j • p j.val := funext fun i ↦ (hc i).symm
  rw [he, V.map_sum_finset]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [V.map_smul_univ, show V (fun i ↦ p (r i).val) = 0 from
    h (fun i ↦ (r i).val) (fun i ↦ (r i).property), smul_zero]

omit [Fintype I] in
/-- Extend each pure product on one chart by zero on the other charts. -/
private theorem regular_span [Finite I] (e : Fin n → F →ₐ[k] R) (A : I → Subalgebra k F)
    (b : (Fin n → I) → R) (hb : ∀ y, b y ∈ productChart e (A ∘ y)) :
    b ∈ Submodule.span k (pureChart e '' {u | ∀ i a, u i a ∈ A a}) := by
  classical
  let _ := Fintype.ofFinite I
  have he : ∑ y, LinearMap.single k (fun _ : Fin n → I ↦ R) y (b y) = b := by
    simp only [LinearMap.single_apply, LinearMap.sum_single_apply]
  rw [← he]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  have h : b y ∈ Submodule.span k (pureProducts e (A ∘ y) : Set R) := by
    rw [← Submonoid.closure_eq (pureProducts e (A ∘ y)), ← Algebra.adjoin_eq_span]
    exact hb y
  generalize b y = z at h ⊢
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem _ hv =>
    obtain ⟨v, hv, rfl⟩ := hv
    refine Submodule.subset_span ⟨fun i a ↦ if y i = a then v i else 0, ?_, ?_⟩
    · intro i a
      dsimp only
      split
      · next he => subst a; exact hv i
      · exact (A a).zero_mem
    · funext z
      by_cases he : y = z
      · subst z; simp [pureChart]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      rw [pureChart, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [Pi.single_eq_of_ne (Ne.symm he)]

/-- A mixed term has at least one regular column. Each other column is regular
or comes from a single factor, so the determinant of contributions vanishes. -/
private theorem box_correct (o : I) (e : Fin n → F →ₐ[k] R) (A : I → Subalgebra k F)
    (ℓ : Fin n → I → F →ₗ[k] k) (P : (Fin n → I) → R →ₗ[k] k)
    (hz : ∀ i, ∑ a, ℓ i a = 0) (hr : ∀ i a z, z ∈ A a → ℓ i a z = 0)
    (hp : ∀ x (v : Fin n → F), P x (∏ i, e i (v i)) = ∏ i, ℓ i (x i) (v i))
    (h : I → Fin n → F) (b : Fin n → (Fin n → I) → R)
    (hb : ∀ j y, b j y ∈ productChart e (A ∘ y)) :
    let H := fun j y ↦ ∑ i, e i (h (y i) j)
    box o P (b + H) = box o P H := by
  intro H
  rw [← volumeMap_apply, ← volumeMap_apply, MultilinearMap.map_add_univ,
    Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let S (l : Fin n) : Set (Fin n → I → F) :=
      {u | if l ∈ s then ∀ i a, u i a ∈ A a else ∃ i, ∀ t ≠ i, ∀ a, u t a = 1}
    apply zero_on_span _ (pureChart e) S
    · intro u hu
      rw [volumeMap_apply, Function.comp_def, box_pure o e ℓ P hp]
      apply det_score_zero o ℓ hz u j
      intro i
      by_cases hg : ∀ l a, u l i a ∈ A a
      · exact Or.inl fun a ↦ hr _ _ _ (Subalgebra.prod_mem _ fun l _ ↦ hg l a)
      push Not at hg
      obtain ⟨l, a, hn⟩ := hg
      have hl := hu l
      change if l ∈ s then _ else _ at hl
      split at hl
      · exact (hn (hl i a)).elim
      next hls =>
        obtain ⟨t, ht⟩ := hl
        have hti : i = t := by
          by_contra ht'
          exact hn ((ht i ht' a).symm ▸ (A a).one_mem)
        exact Or.inr ⟨l, fun he ↦ hls (he ▸ hj), hti.symm ▸ ht⟩
    · intro l
      by_cases hl : l ∈ s
      · simpa only [Finset.piecewise, hl, ite_true, S] using regular_span e A _ (hb l)
      rw [Finset.piecewise, ite_eq_right hl]
      have he : H l = ∑ i, fun y : Fin n → I ↦ e i (h (y i) l) := by
        ext; simp [H, Finset.sum_apply]
      rw [he]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
        ⟨fun t a ↦ if t = i then h a l else 1, ?_, ?_⟩
      · simp only [S, Set.mem_ofPred, ite_eq_right hl]
        exact ⟨i, fun t ht _ ↦ ite_eq_right ht⟩
      · funext y
        rw [pureChart, Finset.prod_eq_single i]
        · simp
        · intro t _ ht; simp [ht]
        · simp
  · simp

private theorem box_affine (o : I) (P : (Fin n → I) → R →ₗ[k] k)
    (t : Fin n → Fin n → R) (w : (Fin n → I) → Fin n → R) (hw : ∀ y, ∑ i, w y i = 1) :
    box o P (fun l y ↦ ∑ i, w y i * t i l) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  let B := Matrix.of fun j i ↦ edge o x j (fun y ↦ w y i)
  have he : (Matrix.of fun j l ↦ edge o x j (fun y ↦ ∑ i, w y i * t i l)) =
      B * Matrix.of t := by
    ext j l
    simp [Matrix.mul_apply, B, edge, sub_mul, Finset.sum_sub_distrib]
  have hb : B.det = 0 := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => rw [← mul_one B.det, ← hw (fun _ ↦ o)]; simp
    | inr h =>
      obtain ⟨j⟩ := h
      have hd := B.det_updateCol_sum j (fun _ ↦ 1)
      simp only [one_smul] at hd
      rw [← hd]
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      simp only [Matrix.updateCol_self, B, Matrix.of_apply, edge,
        Finset.sum_sub_distrib, hw, sub_self]
  rw [he, Matrix.det_mul, hb, zero_mul, map_zero]

omit [Fintype I] in
/-- On a product of independent copies, chart-regular corrections to the sums
of independent classes cannot put them in the affine span of just `n` points.
We order the slots independently in each factor and pair the edge determinant
with the duals of the classes. -/
public theorem no_affine_product [CharZero k] [Finite I] [Nonempty I]
    (e : Fin n → F →ₐ[k] R) (he : Function.Injective (tensorMap e))
    (A : I → Subalgebra k F) (h : I → Fin n → F)
    (hi : ∀ c : Fin n → k, (∃ t : F, ∀ a, (∑ j, c j • h a j) - t ∈ A a) → c = 0)
    (t : Fin n → Fin n → R) (w : (Fin n → I) → Fin n → R) (hw : ∀ y, ∑ i, w y i = 1)
    (hr : ∀ y j, (∑ i, w y i * t i j) - ∑ i, e i (h (y i) j) ∈ productChart e (A ∘ y)) :
    False := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨o⟩ := ‹Nonempty I›
  obtain ⟨ℓ, hz, ha, hd⟩ := exists_chart_dual A h hi
  obtain ⟨P, _, hp⟩ := exists_contractions e he ℓ hz
  let H := fun j (y : Fin n → I) ↦ ∑ i, e i (h (y i) j)
  let f := fun j y ↦ ∑ i, w y i * t i j
  have hv : box o P H = 0 := by
    have hc := box_correct o e A ℓ P hz ha hp h (f - H) (fun j y ↦ hr y j)
    change box o P (f - H + H) = box o P H at hc
    rw [sub_add_cancel] at hc
    exact hc.symm.trans (box_affine o P t w hw)
  have hs (x : Fin n → OrderAt n I) (i j : Fin n) :
      edge o x i (H j) = e i (h (x i).1 j) - e i (h o j) := by
    unfold edge H
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [step]
    · intro l _ hl; rw [Function.update_of_ne hl, sub_self]
    · simp
  have hv' := eval_pairing o h e ℓ hz hd (fun x ↦ (P x).toAddMonoidHom) hp
  simp only [LinearMap.toAddMonoidHom_coe] at hv'
  let E := arrowProdEquivProdArrow (Fin n) (fun _ ↦ I) (fun _ ↦ Perm (Fin n))
  unfold box at hv
  rw [← E.symm.sum_comp, Fintype.sum_prod_type_right] at hv
  simp only [hs, E, arrowProdEquivProdArrow_symm_apply, hv', Finset.sum_const,
    Finset.card_univ, nsmul_one] at hv
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hv

end
end CechCube
