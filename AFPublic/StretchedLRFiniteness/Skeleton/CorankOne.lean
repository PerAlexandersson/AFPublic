/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.StretchedLRFiniteness.Skeleton.CorankLinear
public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualDominance
import Mathlib.Tactic
import AFPublic.Shared.LinearAlgebra.Matrix.DetDerivative

/-!
# Exclusion of corank one at a common base

In `local-extension-blocks-and-residues`, products of two based
systems vanish together with their linear terms. This gives corank
two and a split quadratic on a plane of target variations.
-/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Module

variable {k Q K L : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}
  [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra K k] [Algebra L k] [IsScalarTower K L k]
  (τ : AIdx a b ≃ VIdx a b) {A : CoordRep k Q a} {B : CoordRep k Q b}
  {ι : Type} [Fintype ι] {j : ι → RepVar b}
  (ha : AlgebraicIndependent L (arrowCoords a a k A))
  (hb : Set.range (arrowCoords b b k B) ⊆ Set.range (algebraMap L k))
  (hi : AlgebraicIndependent K (arrowCoords b b k B ∘ j))
  (hj : Fintype.card (RepVar b) ≤ Fintype.card ι + 2)
  (h : SubquotientNonneg A B)

include ha hb hi hj h

/-- At a general source the target determinant cannot be singular in
corank one at a point of codimension at most two. -/
theorem corank_two_of_target_singular [Infinite k]
    (hz : schofieldDet τ A B = 0)
    (hl : ∀ Y, (targetDetLine τ A B Y).coeff 1 = 0) :
    finrank k (homSpace A B) = 2 := by
  have he : pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) = 0 := by
    simp only [pairEuler, Module.finrank_fin_fun]
    rw [← card_VIdx_sub_card_AIdx, Fintype.card_congr τ]
    exact sub_self _
  have hx : homSpace A B ≠ ⊥ :=
    fun ht ↦ (schofieldDet_ne_zero_iff τ A B).mpr ht hz
  have hp : 0 < finrank k (homSpace A B) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hx)
  have hc := pairCodim_le_two_of_target ha hb hi hj
  have h₁ := h.ext_le_codim.trans hc
  have hr := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) at hr
  by_contra hn
  have hd : finrank k (homSpace A B) = 1 := by lia
  obtain ⟨f, Y, hy⟩ :=
    exists_target_defect_of_hom_line h he hc hd (source_mem_pairVelocity ha hb)
  exact targetDetLine_linear_of_corank_one τ hd f Y hy (hl Y)

/-- The quadratic coefficient on a suitable plane has distinct factors
at every such base of the target determinant and its first derivatives. -/
theorem targetDetLine_quadratic_of_singular [IsAlgClosed k]
    (hz : schofieldDet τ A B = 0)
    (hl : ∀ Y, (targetDetLine τ A B Y).coeff 1 = 0) :
    ∃ (Y Z : CoordRep k Q b) (u : kˣ), ∀ s t : k,
      let p := targetDetLine τ A B (s • Y + t • Z)
      p.coeff 0 = 0 ∧ p.coeff 1 = 0 ∧ p.coeff 2 = u.val * (s * t) :=
  targetDetLine_quadratic_of_corank_two τ ha hb hi hj h
    (corank_two_of_target_singular τ ha hb hi hj h hz hl)

omit ha hb hi hj h [CharZero L] in
private theorem specialize_source {σ ρ : Type} {x : σ → k} {y : ρ → k}
    (hx : AlgebraicIndependent L x) (hy : Set.range y ⊆ Set.range (algebraMap L k))
    (p : MvPolynomial (σ ⊕ ρ) ℤ) (hp : MvPolynomial.aeval (Sum.elim x y) p = 0)
    (z : σ → k) : MvPolynomial.aeval (Sum.elim z y) p = 0 := by
  choose v hv using fun i ↦ hy (Set.mem_range_self i)
  let q : MvPolynomial σ L :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (v i))) p
  have he (w : σ → k) : MvPolynomial.aeval w q = MvPolynomial.aeval (Sum.elim w y) p := by
    let g : MvPolynomial (σ ⊕ ρ) ℤ →ₐ[ℤ] MvPolynomial σ L :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.C (v i)))
    suffices ((MvPolynomial.aeval w).restrictScalars ℤ).comp g =
        MvPolynomial.aeval (R := ℤ) (Sum.elim w y) by
      exact DFunLike.congr_fun this p
    ext i
    rcases i with i | i <;> simp [g, hv]
  have hq : q = 0 := (algebraicIndependent_iff_injective_aeval.mp hx)
    (by rw [he, hp, map_zero])
  rw [← he, hq, map_zero]

omit ha hb hi hj h in
private theorem adjugate_zero_of_two [DecidableEq (AIdx a b)]
    (hd : finrank k (homSpace A B) = 2) :
    ((diffMatrix A B).submatrix id τ).adjugate = 0 := by
  apply Matrix.adjugate_eq_zero_of_rank_add_two_le
  have hr := (homDifferential A B).finrank_range_add_finrank_ker
  have hf := (vertexCoords a b k).finrank_eq
  rw [Module.finrank_pi] at hf
  erw [Matrix.rank_submatrix _ (Equiv.refl _) τ, rank_diffMatrix, Fintype.card_congr τ]
  change finrank k (homDifferential A B).ker = 2 at hd
  lia

/-- Vanishing of the adjugate extends to every source of this dimension,
including nonsplit extension sources. Only the original source needs to
be independent over the target field. -/
theorem adjugate_zero_forall_source_of_singular [Infinite k] [DecidableEq (AIdx a b)]
    (hz : schofieldDet τ A B = 0)
    (hl : ∀ Y, (targetDetLine τ A B Y).coeff 1 = 0) (U : CoordRep k Q a) :
    ((diffMatrix U B).submatrix id τ).adjugate = 0 := by
  let M := (diffMatrixPoly a b).submatrix id τ
  have he (V : CoordRep k Q a) :
      ((diffMatrix V B).submatrix id τ).adjugate =
        (MvPolynomial.aeval (R := ℤ) (coords V B)).mapMatrix M.adjugate := by
    rw [diffMatrix_eq_aeval, AlgHom.map_adjugate]
    rfl
  have hv := adjugate_zero_of_two τ (corank_two_of_target_singular τ ha hb hi hj h hz hl)
  rw [he] at hv ⊢
  ext i j
  exact specialize_source ha hb (M.adjugate i j)
    (congrArg (fun N ↦ N i j) hv) (arrowCoords a a k U)

end StretchedLRFiniteness.Skeleton
