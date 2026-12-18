/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.NormalPencil
public import AFPublic.Shared.RepresentationTheory.Quiver.CoordinateVelocity
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianModPrime
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic

/-! # Target variations at a common base in corank two -/

public section

namespace StretchedLRFiniteness.Skeleton

open Quiver Quiver.RepSpace Module

variable {k Q L K : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}
  [Field L] [CharZero L] [Algebra L k] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  {A : CoordRep k Q a} {B : CoordRep k Q b}

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Each source direction is already a velocity of the pair at a general source
over the target field. -/
theorem source_mem_pairVelocity [Finite (RepVar a)]
    (ha : AlgebraicIndependent L (arrowCoords a a k A))
    (hb : Set.range (arrowCoords b b k B) ⊆ Set.range (algebraMap L k))
    (U : CoordRep k Q a) : (U, 0) ∈ pairVelocity A B := by
  classical
  let _ := Fintype.ofFinite (RepVar a)
  let S := pairVelocity A B
  let e : (RepVar a → k) ≃ₗ[k] CoordRep k Q a := (arrowCoords a a k).symm
  let R : (RepVar a → k) →ₗ[k] (CoordRep k Q a × CoordRep k Q b) :=
    e.toLinearMap.prod 0
  have ht : S.comap R = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun k (RepVar a)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨D, hd⟩ := exists_derivation_apply_eq_single ha i
    have hm := coords_derivation_mem A B (D.restrictScalars ℤ)
    have he : R (Pi.basisFun k (RepVar a) i) =
        (pairCoordsEquiv a b k).symm (D.restrictScalars ℤ ∘ coords A B) := by
      apply (pairCoordsEquiv a b k).injective
      rw [LinearEquiv.apply_symm_apply]
      change pairCoordsEquiv a b k (e _, 0) = _
      erw [pairCoordsEquiv_apply]
      funext j
      rcases j with j | j
      · change arrowCoords a a k ((arrowCoords a a k).symm _) j = D (arrowCoords a a k A j)
        rw [LinearEquiv.apply_symm_apply, hd]
        simp [Pi.single_apply, eq_comm]
      obtain ⟨z, hz⟩ := hb (Set.mem_range_self j)
      change arrowCoords b b k 0 j = D (arrowCoords b b k B j)
      rw [← hz, D.map_algebraMap, map_zero, Pi.zero_apply]
    change R (Pi.basisFun k (RepVar a) i) ∈ S
    rw [he]
    exact hm
  have hu : arrowCoords a a k U ∈ S.comap R := by rw [ht]; exact Submodule.mem_top
  change (e (e.symm U), 0) ∈ S at hu
  erw [LinearEquiv.apply_symm_apply] at hu
  exact hu

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- At an algebraically independent source, every source direction is the
source component of a pair velocity. -/
theorem source_exists_pairVelocity {K : Type} [Field K] [CharZero K] [Algebra K k]
    [Finite (RepVar a)] (ha : AlgebraicIndependent K (arrowCoords a a k A))
    (U : CoordRep k Q a) : ∃ Y : CoordRep k Q b, (U, Y) ∈ pairVelocity A B := by
  classical
  let _ := Fintype.ofFinite (RepVar a)
  let S := pairVelocity A B
  let T : S →ₗ[k] (RepVar a → k) := (arrowCoords a a k).toLinearMap.comp
    ((LinearMap.fst k (CoordRep k Q a) (CoordRep k Q b)).comp S.subtype)
  have hsingle (i : RepVar a) : (Pi.single i 1 : RepVar a → k) ∈ LinearMap.range T := by
    obtain ⟨D, hD⟩ := exists_derivation_apply_eq_single ha i
    let δ := D.restrictScalars ℤ
    let z := (pairCoordsEquiv a b k).symm (δ ∘ coords A B)
    refine ⟨⟨z, coords_derivation_mem A B δ⟩, ?_⟩
    funext j
    change coords z.1 z.2 (Sum.inl j) = (Pi.single i 1 : RepVar a → k) j
    dsimp only [z]
    rw [coords_pairCoordsEquiv_symm]
    change D (arrowCoords a a k A j) = (Pi.single i 1 : RepVar a → k) j
    simpa [Pi.single_apply, eq_comm] using hD j
  have hsurj : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Pi.basisFun k (RepVar a)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Pi.basisFun k (RepVar a) i ∈ T.range
    rw [Pi.basisFun_apply]
    exact hsingle i
  obtain ⟨⟨⟨U', Y⟩, hp⟩, hu⟩ := hsurj (arrowCoords a a k U)
  change arrowCoords a a k U' = arrowCoords a a k U at hu
  have hU := (arrowCoords a a k).injective hu
  subst U'
  exact ⟨Y, hp⟩

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
private theorem target_representative
    (hs : ∀ U : CoordRep k Q a, ∃ Y : CoordRep k Q b, (U, Y) ∈ pairVelocity A B)
    (p : (CoordRep k Q a × CoordRep k Q b) ⧸ pairVelocity A B) :
    ∃ Y : CoordRep k Q b, (pairVelocity A B).mkQ (0, Y) = p := by
  obtain ⟨⟨U, Y⟩, rfl⟩ := (pairVelocity A B).mkQ_surjective p
  obtain ⟨Z, hZ⟩ := hs U
  refine ⟨Y - Z, ?_⟩
  have hz : (pairVelocity A B).mkQ (U, Z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hZ
  rw [show ((0 : CoordRep k Q a), Y - Z) = (U, Y) - (U, Z) by simp,
    map_sub, hz, sub_zero]

private theorem target_diagonal_of_source_projection [IsAlgClosed k]
    (hs : ∀ U : CoordRep k Q a, ∃ Y : CoordRep k Q b, (U, Y) ∈ pairVelocity A B)
    (hc : pairCodim A B ≤ 2)
    (h : SubquotientNonneg A B)
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (hd : finrank k (homSpace A B) = 2) :
    ∃ (F : Basis (Fin 2) k (homSpace A B)) (G : Basis (Fin 2) k (extSpace A B))
      (Y Z : CoordRep k Q b),
      (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Y)) = G 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Y)) = 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Z)) = 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Z)) = G 1 := by
  have he' : pairEuler k (fun i ↦ Fin (a i) → k) (fun i ↦ Fin (b i) → k) = 0 := by
    simpa only [pairEuler, Module.finrank_fin_fun] using he
  obtain ⟨F, G, u, v, h₁, h₂, h₃, h₄⟩ := normalEvaluation_diagonal h he' hc hd
  obtain ⟨Y, rfl⟩ := target_representative hs u
  obtain ⟨Z, rfl⟩ := target_representative hs v
  rw [normalEvaluation_mkQ] at h₁ h₂ h₃ h₄
  exact ⟨F, G, Y, Z, h₁, h₂, h₃, h₄⟩

/-- At an algebraically independent source, a pair of codimension at most two
has complementary target variations on Hom to Ext in corank two. -/
theorem target_diagonal_of_corank_two_moving {K : Type} [Field K] [CharZero K] [Algebra K k]
    [IsAlgClosed k] (ha : AlgebraicIndependent K (arrowCoords a a k A))
    (hc : pairCodim A B ≤ 2)
    (h : SubquotientNonneg A B)
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (hd : finrank k (homSpace A B) = 2) :
    ∃ (F : Basis (Fin 2) k (homSpace A B)) (G : Basis (Fin 2) k (extSpace A B))
      (Y Z : CoordRep k Q b),
      (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Y)) = G 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Y)) = 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Z)) = 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Z)) = G 1 :=
  target_diagonal_of_source_projection (source_exists_pairVelocity ha) hc h he hd

variable [Field K] [CharZero K] [Algebra K L] [Algebra K k] [IsScalarTower K L k]
  {ι : Type} [Fintype ι] {j : ι → RepVar b}

omit [CharZero L] in
theorem pairCodim_le_two_of_target
    (ha : AlgebraicIndependent L (arrowCoords a a k A))
    (hb : Set.range (arrowCoords b b k B) ⊆ Set.range (algebraMap L k))
    (hi : AlgebraicIndependent K (arrowCoords b b k B ∘ j))
    (hj : Fintype.card (RepVar b) ≤ Fintype.card ι + 2) : pairCodim A B ≤ 2 := by
  have hs : Set.range (arrowCoords b b k B ∘ j) ⊆ Set.range (algebraMap L k) :=
    (Set.range_comp_subset_range _ _).trans hb
  have hu := hi.sumElim_of_tower hs ha
  have hv := pairCodim_le_of_independent A B (Sum.map id j) (K := K) (by
    convert hu using 1
    funext x
    cases x <;> rfl)
  rw [Fintype.card_sum, Fintype.card_sum] at hv
  lia

/-- At a general source above a target of codimension at most two, the
two target variations give complementary diagonal entries on Hom to Ext.
In these coordinates the determinant of the induced pencil is the product of the parameters. -/
theorem target_diagonal_of_corank_two [IsAlgClosed k]
    (ha : AlgebraicIndependent L (arrowCoords a a k A))
    (hb : Set.range (arrowCoords b b k B) ⊆ Set.range (algebraMap L k))
    (hi : AlgebraicIndependent K (arrowCoords b b k B ∘ j))
    (hj : Fintype.card (RepVar b) ≤ Fintype.card ι + 2)
    (h : SubquotientNonneg A B)
    (he : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) = 0)
    (hd : finrank k (homSpace A B) = 2) :
    ∃ (F : Basis (Fin 2) k (homSpace A B)) (G : Basis (Fin 2) k (extSpace A B))
      (Y Z : CoordRep k Q b),
      (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Y)) = G 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Y)) = 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 0).val (0, Z)) = 0 ∧
      (homDifferential A B).range.mkQ (markedDifferential (F 1).val (0, Z)) = G 1 :=
  target_diagonal_of_source_projection (fun U ↦ ⟨0, source_mem_pairVelocity ha hb U⟩)
    (pairCodim_le_two_of_target ha hb hi hj) h he hd

end StretchedLRFiniteness.Skeleton
