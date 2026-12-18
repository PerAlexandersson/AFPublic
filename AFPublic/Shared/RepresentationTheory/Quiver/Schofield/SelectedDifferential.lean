/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.UniformDifferential
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianDirectional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # Uniform selected graph-chart columns -/

public section

noncomputable section

namespace Quiver.RepSpace

open Matrix

variable {Q : Type*} [Quiver Q] {a b : Q → ℕ} {R : Type*} [CommRing R]

@[expose] def chartConjugateOutput (p : ChartPt a b R)
    (y : RepVar (fun i => a i + b i) → R) (i j : Q) (h : i ⟶ j) :=
  fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (-p.C j) 1 *
    unflattenBlocks y i j h *
      fromBlocks 1 0 (p.C i) (1 : Matrix (Fin (b i)) (Fin (b i)) R)

/-- The selected graph solution is retained, not replaced by an arbitrary tangent lift. -/
theorem chartLinear_lift_with_graph (p : ChartPt a b R)
    (y : RepVar (fun i => a i + b i) → R) (c : VIdx a b → R)
    (hc : matrixDifferential a b R p.A p.B c =
      fun t => -chartConjugateOutput p y t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inl t.2.2)) :
    ∃ w : ChartPt a b R, (fun t : VIdx a b => w.C t.1 t.2.1 t.2.2) = c ∧
      flattenBlocks (chartLinear p w) = y := by
  let Y := unflattenBlocks y
  let T := chartConjugateOutput p y
  let C := fun i => Matrix.of fun r s => c ⟨i, r, s⟩
  let w : ChartPt a b R := ⟨C,
    (fun i j h => (T i j h).toBlocks₁₁ + p.X i j h * C i),
    (fun i j h => (T i j h).toBlocks₂₂ - C j * p.X i j h),
    (fun i j h => (T i j h).toBlocks₁₂)⟩
  have he (i j : Q) (hh : i ⟶ j) :
      fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (-p.C j) 1 *
        chartLinear p w i j hh *
          fromBlocks 1 0 (p.C i) (1 : Matrix (Fin (b i)) (Fin (b i)) R) = T i j hh := by
    rw [conj_chartLinear]
    apply Matrix.ext_iff_blocks.mpr
    dsimp only [w]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, add_sub_cancel_right,
      sub_add_cancel]
    refine ⟨trivial, trivial, ?_, trivial⟩
    refine Matrix.ext fun r s ↦ ?_
    have ht := congrFun hc ⟨⟨i, j, hh⟩, r, s⟩
    simp only [matrixDifferential, LinearMap.coe_mk, AddHom.coe_mk] at ht
    simp only [Matrix.sub_apply, Matrix.mul_apply, C, Matrix.of_apply]
    change (∑ l, c ⟨j, r, l⟩ * p.A i j hh l s) -
      (∑ l, p.B i j hh r l * c ⟨i, l, s⟩) =
        T i j hh (.inr r) (.inl s)
    linear_combination -ht
  have hlin (i j : Q) (hh : i ⟶ j) : chartLinear p w i j hh = Y i j hh := by
    let L := fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (-p.C j)
      (1 : Matrix (Fin (b j)) (Fin (b j)) R)
    let Li := fromBlocks (1 : Matrix (Fin (a j)) (Fin (a j)) R) 0 (p.C j)
      (1 : Matrix (Fin (b j)) (Fin (b j)) R)
    let N := fromBlocks (1 : Matrix (Fin (a i)) (Fin (a i)) R) 0 (p.C i)
      (1 : Matrix (Fin (b i)) (Fin (b i)) R)
    let Ni := fromBlocks (1 : Matrix (Fin (a i)) (Fin (a i)) R) 0 (-p.C i)
      (1 : Matrix (Fin (b i)) (Fin (b i)) R)
    have hL : Li * L = 1 := by
      simp [Li, L, Matrix.fromBlocks_multiply]
    have hN : N * Ni = 1 := by
      simp [N, Ni, Matrix.fromBlocks_multiply]
    have ht : L * chartLinear p w i j hh * N = L * Y i j hh * N := he i j hh
    have hmul := congrArg (fun Z => Li * Z * Ni) ht
    simp only [← Matrix.mul_assoc] at hmul
    rw [hL] at hmul
    simp only [Matrix.one_mul] at hmul
    simp only [Matrix.mul_assoc] at hmul
    rwa [hN, Matrix.mul_one, Matrix.mul_one] at hmul
  refine ⟨w, rfl, ?_⟩
  rw [show chartLinear p w = Y by funext i j hh; exact hlin i j hh]
  exact flattenBlocks_unflattenBlocks y

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- Keep all three free arrow blocks and the selected number of graph directions. -/
abbrev SelectedChartVar (a b : Q → ℕ) :=
  (RepVar a ⊕ (RepVar b ⊕ AIdx b a)) ⊕ AIdx a b

/-- The selected domain has exactly the dimension of the full output space. -/
theorem card_selectedChartVar :
    Fintype.card (SelectedChartVar a b) = Fintype.card (RepVar (fun i => a i + b i)) := by
  simp only [SelectedChartVar, RepVar, AIdx, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- All nongraph columns plus exactly the selected graph columns. -/
@[expose] def selectedChartColumns (e : AIdx a b ↪ VIdx a b) :
    SelectedChartVar a b ↪ ChartVar a b where
  toFun := Sum.elim Sum.inr (fun i => Sum.inl (e i))
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Sum.inr.inj h)
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inl_ne_inr h).elim
    · exact congrArg Sum.inr (e.injective (Sum.inl.inj h))

/-- Extend selected coordinate directions by zero. -/
@[expose] def extendChartColumns {I J : Type*} [Fintype I]
    (e : I → J) (c : I → R) : J → R := by
  classical
  exact ∑ i, Pi.single (e i) (c i)

private theorem mulVec_selected_extend {I J N : Type*} [Fintype I] [Fintype J]
    (M : Matrix N J R) (e : I → J) (c : I → R) :
    M *ᵥ extendChartColumns e c = M.submatrix id e *ᵥ c := by
  classical
  simp only [extendChartColumns, Matrix.mulVec_sum, Matrix.mulVec_single]
  funext i
  simp only [Finset.sum_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A unit selected diagonal Hom block gives surjectivity on exactly the chosen
chart directions, uniformly in every graph and extension coordinate. -/
theorem selected_chartLinear_surjective (p : ChartPt a b R) (e : AIdx a b ↪ VIdx a b)
    (hD : Function.Surjective (fun c : AIdx a b → R =>
      matrixDifferential a b R p.A p.B (extendChartColumns e c))) :
    Function.Surjective (fun x : SelectedChartVar a b → R =>
      flattenBlocks (chartLinear p
        (chartPtEquiv (extendChartColumns (selectedChartColumns e) x)))) := by
  classical
  intro y
  obtain ⟨c, hc⟩ := hD (fun t =>
    -chartConjugateOutput p y t.1.1 t.1.2.1 t.1.2.2 (.inr t.2.1) (.inl t.2.2))
  obtain ⟨w, hw, hy⟩ := chartLinear_lift_with_graph p y (extendChartColumns e c) hc
  let x : SelectedChartVar a b → R :=
    Sum.elim (fun r => chartPtEquiv.symm w (Sum.inr r)) c
  have he : extendChartColumns (selectedChartColumns e) x = chartPtEquiv.symm w := by
    funext z
    rcases z with z | z
    · have h := congrFun hw z
      simp only [extendChartColumns, Finset.sum_apply] at h ⊢
      rw [Fintype.sum_sum_type]
      simp only [selectedChartColumns, Function.Embedding.coeFn_mk, Pi.single_apply, x,
        Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, Sum.inl.injEq, ite_false,
        Finset.sum_const_zero, zero_add]
      change _ = w.C z.1 z.2.1 z.2.2
      rw [h]
      simp only [Pi.single_apply]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> rfl
    · simp only [extendChartColumns, Finset.sum_apply]
      rw [Fintype.sum_sum_type]
      rcases z with z | (z | z) <;> simp [selectedChartColumns, x, Pi.single_apply]
  refine ⟨x, ?_⟩
  change flattenBlocks (chartLinear p
    (chartPtEquiv (extendChartColumns (selectedChartColumns e) x))) = y
  rwa [he, Equiv.apply_symm_apply]

/-- The ring-level Jacobian retains the uniform graph derivative formula. -/
theorem jacobiMatrixAt_chartPoly_mulVec_ring (v w : ChartVar a b → R) :
    TauCeti.jacobiMatrixAt (chartPoly a b R) v *ᵥ w =
      flattenBlocks (chartLinear (chartPtEquiv v) (chartPtEquiv w)) := by
  funext t
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_coeff_one, aeval_chartPoly]
  have hp : chartPtEquiv (fun j => Polynomial.C (v j) +
      Polynomial.X * Polynomial.C (w j)) =
      (chartPtEquiv v).map (Polynomial.C : R →+* Polynomial R) +
        (Polynomial.X : Polynomial R) •
          (chartPtEquiv w).map (Polynomial.C : R →+* Polynomial R) := by
    ext <;> rfl
  change (chartBlock (chartPtEquiv (fun j => Polynomial.C (v j) +
    Polynomial.X * Polynomial.C (w j))) t.1.1 t.1.2.1 t.1.2.2
      (finSumFinEquiv.symm t.2.1) (finSumFinEquiv.symm t.2.2)).coeff 1 = _
  rw [hp]
  exact coeff_one_chartBlock_line _ _ _ _ _ _ _

open scoped Classical in
/-- A unit diagonal Hom minor gives a unit full chart Jacobian minor over the
same ring. No specialization of extension or graph variables is made. -/
theorem selected_chartJacobian_isUnit (p : ChartPt a b R) (e : AIdx a b ↪ VIdx a b)
    (hD : IsUnit ((LinearMap.toMatrix' (matrixDifferential a b R p.A p.B)).submatrix id e)) :
    ∃ s : RepVar (fun i => a i + b i) ↪ ChartVar a b,
      IsUnit ((TauCeti.jacobiMatrixAt (chartPoly a b R)
        (chartPtEquiv.symm p)).submatrix id s).det := by
  classical
  let E : RepVar (fun i => a i + b i) ≃ SelectedChartVar a b :=
    Fintype.equivOfCardEq card_selectedChartVar.symm
  let s := E.toEmbedding.trans (selectedChartColumns e)
  refine ⟨s, ?_⟩
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨x, hx⟩ := selected_chartLinear_surjective p e (by
    intro z
    obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hD z
    refine ⟨c, ?_⟩
    rw [← mulVec_selected_extend] at hc
    simpa only [LinearMap.toMatrix'_mulVec] using hc) y
  refine ⟨x ∘ E, ?_⟩
  have hrw := mulVec_selected_extend
    (TauCeti.jacobiMatrixAt (chartPoly a b R) (chartPtEquiv.symm p))
    (selectedChartColumns e) x
  rw [jacobiMatrixAt_chartPoly_mulVec_ring, Equiv.apply_symm_apply] at hrw
  dsimp only at hx
  rw [hx] at hrw
  rw [hrw]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Function.comp_apply, s, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply]
  exact E.sum_comp (fun j =>
    TauCeti.jacobiMatrixAt (chartPoly a b R) (chartPtEquiv.symm p) i
      (selectedChartColumns e j) * x j)

end Quiver.RepSpace
