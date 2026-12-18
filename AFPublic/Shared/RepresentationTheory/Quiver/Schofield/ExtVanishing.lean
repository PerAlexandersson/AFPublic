/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import Mathlib.Tactic

import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Closed
import Mathlib.LinearAlgebra.Isomorphisms
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.HomCount
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralRank
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Generic Ext maximum formulas and vanishing criteria -/

public section

namespace Quiver.RepSpace

universe u v w

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {α β δ : Q → ℕ}

private theorem generically_source {P : (RepVar α → k) → Prop}
    (h : MvPolynomial.Generically k P) :
    MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦ P (x ∘ Sum.inl) := by
  obtain ⟨p, hp, hP⟩ := h
  refine ⟨MvPolynomial.rename Sum.inl p,
    (MvPolynomial.rename_eq_zero_iff_of_injective p Sum.inl_injective).not.mpr hp, ?_⟩
  intro x hx
  apply hP
  simpa only [MvPolynomial.eval_rename] using hx

private theorem generically_target {P : (RepVar β → k) → Prop}
    (h : MvPolynomial.Generically k P) :
    MvPolynomial.Generically k fun x : RepVar α ⊕ RepVar β → k ↦ P (x ∘ Sum.inr) := by
  obtain ⟨p, hp, hP⟩ := h
  refine ⟨MvPolynomial.rename Sum.inr p,
    (MvPolynomial.rename_eq_zero_iff_of_injective p Sum.inr_injective).not.mpr hp, ?_⟩
  intro x hx
  apply hP
  simpa only [MvPolynomial.eval_rename] using hx

variable [Fintype Q]

section FiniteArrows

variable [∀ i j : Q, Finite (i ⟶ j)]

/-- The generic minimum at a general subrepresentation is bounded by the ambient generic
Ext. The subrepresentation itself need not be general. -/
theorem genericExt_le_of_generalSub [Infinite k] (h : GeneralSub k δ α) :
    genericExt δ β k ≤ genericExt α β k := by
  obtain ⟨x, ⟨K, hK⟩, hE⟩ :=
    ((generically_source (β := β) h).and (generically_extDimension_eq α β k)).exists_point
  have hle := genericExt_le_finrank_extSpace_of_subrep K
    ((pairCoordsEquiv α β k).symm x).2 hK
  change Module.finrank k (extSpace _ _) = genericExt α β k at hE
  exact hle.trans_eq hE

/-- Passing to a general quotient in the target cannot increase generic Ext. -/
theorem genericExt_quotient_le_of_generalSub [Infinite k] (h : GeneralSub k δ β) :
    genericExt α (β - δ) k ≤ genericExt α β k := by
  obtain ⟨x, ⟨L, hL⟩, hE⟩ :=
    ((generically_target (α := α) h).and (generically_extDimension_eq α β k)).exists_point
  let A := ((pairCoordsEquiv α β k).symm x).1
  let B := ((pairCoordsEquiv α β k).symm x).2
  have hq (i) : Module.finrank k ((Fin (β i) → k) ⧸ L.carrier i) = (β - δ) i := by
    have hd := (L.carrier i).finrank_quotient_add_finrank
    simp only [hL, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    change _ = β i - δ i
    lia
  have hle := (genericExt_le_of_finrank (α := α) (β := β - δ)
    A L.quotient (fun i ↦ by simp) hq).trans
    (finrank_extSpace_quotient_le A L)
  change Module.finrank k (extSpace A B) = genericExt α β k at hE
  exact hle.trans_eq hE

end FiniteArrows

section Euler

variable [∀ i j : Q, Fintype (i ⟶ j)] [Infinite k]

/-- The Hom-count inequality in arbitrary ambient dimensions, with the casts from the
sum-indexed marked chart confined to this proof. -/
theorem genericExt_le_neg_eulerForm_generalRank :
    (genericExt α β k : ℤ) ≤
      -eulerForm Q (fun i ↦ ((α - generalRank α β k) i : ℤ))
        (fun i ↦ ((β - generalRank α β k) i : ℤ)) := by
  let γ := generalRank α β k
  have hα : (α - γ) + γ = α := by
    funext i
    exact Nat.sub_add_cancel (generalRank_le_left i)
  have hβ : γ + (β - γ) = β := add_sub_dim_eq generalRank_le_right
  have hγ : γ = generalRank ((α - γ) + γ) (γ + (β - γ)) k := by
    rw [hα, hβ]
  have h := genericExt_le_neg_eulerForm (e := α - γ) (c := β - γ) hγ
  rwa [hα, hβ] at h

/-- Schofield Theorem 5.2: the general-rank Euler bound is attained. -/
theorem genericExt_eq_neg_eulerForm_generalRank :
    (genericExt α β k : ℤ) =
      -eulerForm Q (fun i ↦ ((α - generalRank α β k) i : ℤ))
        (fun i ↦ ((β - generalRank α β k) i : ℤ)) := by
  have hcount := genericExt_le_neg_eulerForm_generalRank (α := α) (β := β) (k := k)
  have hEuler := genericHom_sub_genericExt (α - generalRank α β k)
    (β - generalRank α β k) k
  have hright := genericExt_quotient_le_of_generalSub
    (α := α - generalRank α β k) (generalSub_generalRank (α := α) (β := β) (k := k))
  have hleft := genericExt_le_of_generalSub (β := β)
    (generalSub_sub_generalRank (α := α) (β := β) (k := k))
  lia

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Removing the general image from the source preserves generic Ext (Schofield 5.3). -/
theorem genericExt_sub_generalRank_left [∀ i j : Q, Finite (i ⟶ j)] :
    genericExt (α - generalRank α β k) β k = genericExt α β k := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  have heq := genericExt_eq_neg_eulerForm_generalRank (α := α) (β := β) (k := k)
  have hEuler := genericHom_sub_genericExt (α - generalRank α β k)
    (β - generalRank α β k) k
  have hright := genericExt_quotient_le_of_generalSub
    (α := α - generalRank α β k) (generalSub_generalRank (α := α) (β := β) (k := k))
  have hleft := genericExt_le_of_generalSub (β := β)
    (generalSub_sub_generalRank (α := α) (β := β) (k := k))
  lia

omit [∀ i j : Q, Fintype (i ⟶ j)] in
/-- Removing the general image from the target preserves generic Ext (Schofield 5.3). -/
theorem genericExt_sub_generalRank_right [∀ i j : Q, Finite (i ⟶ j)] :
    genericExt α (β - generalRank α β k) k = genericExt α β k := by
  classical
  let _ : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  have heq := genericExt_eq_neg_eulerForm_generalRank (α := α) (β := β) (k := k)
  have hEuler := genericHom_sub_genericExt (α - generalRank α β k)
    (β - generalRank α β k) k
  have hleft := genericExt_le_of_generalSub (β := β - generalRank α β k)
    (generalSub_sub_generalRank (α := α) (β := β) (k := k))
  have hright := genericExt_quotient_le_of_generalSub (α := α)
    (generalSub_generalRank (α := α) (β := β) (k := k))
  lia

omit [Infinite k] in
/-- A general subrepresentation realizes the source-variable maximum in DW Theorem 2.19. -/
theorem exists_generalSub_neg_eulerForm_eq_genericExt [IsAlgClosed k] :
    ∃ δ : Q → ℕ, GeneralSub k δ α ∧
      (genericExt α β k : ℤ) = -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ)) := by
  classical
  induction hα : ∑ i, α i using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    by_cases hγ : generalRank α β k = 0
    · refine ⟨α, ?_, ?_⟩
      · have hd : α - generalRank α β k = α := by
          funext i
          simp [hγ]
        have hg : GeneralSub k (α - generalRank α β k) α := generalSub_sub_generalRank
        simpa only [hd] using hg
      · have hH := (generalRank_eq_zero_iff (α := α) (β := β) (k := k)).mp hγ
        have he := genericHom_sub_genericExt α β k
        rw [hH] at he
        lia
    · have hlt : (∑ i, (α - generalRank α β k) i) < ∑ i, α i := by
        apply Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le _ _)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hγ
        have hpos : 0 < generalRank α β k i := Nat.pos_of_ne_zero hi
        exact ⟨i, Finset.mem_univ _,
          Nat.sub_lt (hpos.trans_le (generalRank_le_left i)) hpos⟩
      obtain ⟨δ, hδ, he⟩ := ih _ (hlt.trans_eq hα) (α := α - generalRank α β k) rfl
      refine ⟨δ, hδ.trans (generalSub_sub_generalRank (α := α) (β := β) (k := k)), ?_⟩
      rwa [genericExt_sub_generalRank_left] at he

omit [Infinite k] in
/-- DW Theorem 2.19 / Schofield Theorem 5.4, source-subrepresentation form. -/
theorem isGreatest_neg_eulerForm_generalSub [IsAlgClosed k] :
    IsGreatest {n : ℤ | ∃ δ : Q → ℕ, GeneralSub k δ α ∧
      n = -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ))}
        (genericExt α β k : ℤ) := by
  obtain ⟨δ, hδ, he⟩ := exists_generalSub_neg_eulerForm_eq_genericExt
    (α := α) (β := β) (k := k)
  refine ⟨⟨δ, hδ, he⟩, ?_⟩
  rintro n ⟨ε, hε, rfl⟩
  exact neg_eulerForm_le_genericExt_of_generalSub hε

omit [Infinite k] in
/-- Nonpositive weight on all general subrepresentation dimensions forces generic
Ext to vanish. Algebraic closure is used only for general-subrepresentation transitivity. -/
theorem genericExt_eq_zero_of_generalSub_weight_nonpos [IsAlgClosed k]
    (h : ∀ δ : Q → ℕ, GeneralSub k δ α →
      -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ)) ≤ 0) :
    genericExt α β k = 0 := by
  obtain ⟨δ, hδ, he⟩ := exists_generalSub_neg_eulerForm_eq_genericExt
    (α := α) (β := β) (k := k)
  have hnonpos := h δ hδ
  lia

omit [Infinite k] in
/-- The dimension-vector form of the generic Ext-vanishing criterion. -/
theorem genericExt_eq_zero_iff_generalSub_weight_nonpos [IsAlgClosed k] :
    genericExt α β k = 0 ↔ ∀ δ : Q → ℕ, GeneralSub k δ α →
      -eulerForm Q (fun i ↦ (δ i : ℤ)) (fun i ↦ (β i : ℤ)) ≤ 0 := by
  constructor
  · intro h δ hδ
    simpa only [h, Nat.cast_zero] using
      (neg_eulerForm_le_genericExt_of_generalSub (β := β) hδ)
  · exact genericExt_eq_zero_of_generalSub_weight_nonpos

omit [Infinite k] in
/-- Predicate form: every subrepresentation of a general source has nonpositive
weight `−⟨·, β⟩`, so generic Ext vanishes. No characteristic hypothesis is needed. -/
theorem genericExt_eq_zero_of_generically_subrep_weight_nonpos [IsAlgClosed k]
    (h : MvPolynomial.Generically k fun y : RepVar α → k ↦
      ∀ U : Subrep ((arrowCoords α α k).symm y),
        -eulerForm Q (fun i ↦ (Module.finrank k (U.carrier i) : ℤ))
          (fun i ↦ (β i : ℤ)) ≤ 0) :
    genericExt α β k = 0 := by
  apply genericExt_eq_zero_of_generalSub_weight_nonpos
  intro δ hδ
  obtain ⟨y, hy, U, hU⟩ := (h.and hδ).exists_point
  simpa only [hU] using hy U

/-- If generic Ext vanishes, a general source satisfies all subrepresentation
weight inequalities. This direction works over any infinite field. -/
theorem generically_subrep_weight_nonpos_of_genericExt_eq_zero
    (h : genericExt α β k = 0) :
    MvPolynomial.Generically k fun y : RepVar α → k ↦
      ∀ U : Subrep ((arrowCoords α α k).symm y),
        -eulerForm Q (fun i ↦ (Module.finrank k (U.carrier i) : ℤ))
          (fun i ↦ (β i : ℤ)) ≤ 0 := by
  apply (generically_extDimension_eq α β k).sum_elim.mono
  intro y hy U
  obtain ⟨z, hz⟩ := hy.exists_point
  let A := ((pairCoordsEquiv α β k).symm (Sum.elim y z)).1
  let B := ((pairCoordsEquiv α β k).symm (Sum.elim y z)).2
  have he := neg_eulerForm_le_finrank_extSpace_of_subrep A B U (fun _ ↦ rfl)
  change Module.finrank k (extSpace A B) = genericExt α β k at hz
  simpa only [hz, h, Nat.cast_zero] using he

omit [Infinite k] in
/-- Predicate form of the generic Ext-vanishing criterion, as an equivalence. -/
theorem genericExt_eq_zero_iff_generically_subrep_weight_nonpos [IsAlgClosed k] :
    genericExt α β k = 0 ↔
      MvPolynomial.Generically k fun y : RepVar α → k ↦
        ∀ U : Subrep ((arrowCoords α α k).symm y),
          -eulerForm Q (fun i ↦ (Module.finrank k (U.carrier i) : ℤ))
            (fun i ↦ (β i : ℤ)) ≤ 0 :=
  ⟨generically_subrep_weight_nonpos_of_genericExt_eq_zero,
    genericExt_eq_zero_of_generically_subrep_weight_nonpos⟩

end Euler
end Quiver.RepSpace

namespace Quiver.RepSpace

universe u v w t t'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
variable {A : RepSpace k Q V} {B : RepSpace k Q W}

/-- The preimage of a subrepresentation is a subrepresentation. -/
@[expose] def Subrep.comap (L : Subrep B) (f : homSpace A B) : Subrep A where
  carrier i := (L.carrier i).comap (f.val i)
  map_le i j a := by
    rintro _ ⟨x, hx, rfl⟩
    change f.val j (A i j a x) ∈ L.carrier j
    have he := DFunLike.congr_fun ((mem_homSpace A B f.val).mp f.property i j a) x
    simp only [LinearMap.comp_apply] at he
    rw [← he]
    exact L.map_le i j a ⟨f.val i x, hx, rfl⟩

/-- Taking the preimage along a surjection preserves the quotient dimension. -/
theorem Subrep.finrank_quotient_comap_of_surjective (L : Subrep B) (f : homSpace A B)
    (hf : ∀ i, Function.Surjective (f.val i)) (i : Q) :
    Module.finrank k (V i ⧸ (L.comap f).carrier i) =
      Module.finrank k (W i ⧸ L.carrier i) := by
  let g := (L.carrier i).mkQ.comp (f.val i)
  have hg : Function.Surjective g := (L.carrier i).mkQ_surjective.comp (hf i)
  have hker : LinearMap.ker g = (L.comap f).carrier i := by
    ext x
    simp [g, Subrep.comap, LinearMap.mem_ker, LinearMap.comp_apply]
  rw [← hker]
  exact (g.quotKerEquivOfSurjective hg).finrank_eq

section Finite

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
variable {α β γ ε : Q → ℕ}

/-- A general subdimension occurs in every representation on finite-dimensional vertex
spaces with the specified dimensions, by Schofield closedness and change of bases. -/
theorem GeneralSub.hasSubrepOfDim_of_finrank [IsAlgClosed k]
    [∀ i, FiniteDimensional k (V i)] (h : GeneralSub k γ α)
    (A : RepSpace k Q V) (hV : ∀ i, Module.finrank k (V i) = α i) :
    HasSubrepOfDim A γ := by
  classical
  let s : ∀ i, V i ≃ₗ[k] (Fin (α i) → k) := fun i ↦
    LinearEquiv.ofFinrankEq _ _ (by simpa using hV i)
  let f : homSpace (transport s A) A :=
    ⟨fun i ↦ (s i).symm.toLinearMap, (mem_homSpace _ _ _).mpr (by
      intro i j a
      ext x
      simp [transport, LinearMap.comp_apply])⟩
  exact (h.forall_hasSubrepOfDim (transport s A)).of_injective f
    (fun i ↦ (s i).symm.injective)

/-- General quotient dimensions compose: take a subrepresentation in the first quotient
and pull it back to the original representation. -/
theorem generalSub_add_of_generalSub_sub [IsAlgClosed k]
    (h₁ : GeneralSub k γ β) (h₂ : GeneralSub k ε (β - γ)) :
    GeneralSub k (γ + ε) β := by
  apply generalSub_iff_forall_hasSubrepOfDim.mpr
  intro M
  obtain ⟨K, hK, hq⟩ := forall_hasQuotientOfDim_of_generalSub h₁ M
  obtain ⟨L, hL⟩ := h₂.hasSubrepOfDim_of_finrank K.quotient hq
  refine ⟨L.comap K.projection, fun i ↦ ?_⟩
  have hdim := (L.comap K.projection).carrier i |>.finrank_quotient_add_finrank
  have hquot := L.finrank_quotient_comap_of_surjective K.projection
    (fun j ↦ (K.carrier j).mkQ_surjective) i
  have hdimL := (L.carrier i).finrank_quotient_add_finrank
  rw [hquot] at hdim
  rw [hL i, hq i] at hdimL
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  change Module.finrank k ((L.comap K.projection).carrier i) = γ i + ε i
  have hle := h₁.le i
  change _ = β i - γ i at hdimL
  lia

end Finite

section Euler

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {α β : Q → ℕ}

/-- A quotient of a general target attains the target-variable maximum in DW 2.19. -/
theorem exists_generalSub_neg_eulerForm_eq_genericExt_right [IsAlgClosed k] :
    ∃ ε : Q → ℕ, GeneralSub k ε β ∧
      (genericExt α β k : ℤ) =
        -eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ ((β - ε) i : ℤ)) := by
  classical
  induction hβ : ∑ i, β i using Nat.strong_induction_on generalizing β with
  | ind n ih =>
    by_cases hγ : generalRank α β k = 0
    · refine ⟨0, ?_, ?_⟩
      · have hg : GeneralSub k (generalRank α β k) β := generalSub_generalRank
        rwa [hγ] at hg
      · have hH := (generalRank_eq_zero_iff (α := α) (β := β) (k := k)).mp hγ
        have he := genericHom_sub_genericExt α β k
        rw [hH, Nat.cast_zero] at he
        change (genericExt α β k : ℤ) =
          -eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ (β i : ℤ))
        lia
    · have hlt : (∑ i, (β - generalRank α β k) i) < ∑ i, β i := by
        apply Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le _ _)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hγ
        have hpos : 0 < generalRank α β k i := Nat.pos_of_ne_zero hi
        exact ⟨i, Finset.mem_univ _,
          Nat.sub_lt (hpos.trans_le (generalRank_le_right i)) hpos⟩
      obtain ⟨ε, hε, he⟩ := ih _ (hlt.trans_eq hβ) (β := β - generalRank α β k) rfl
      refine ⟨generalRank α β k + ε,
        generalSub_add_of_generalSub_sub generalSub_generalRank hε, ?_⟩
      have hd : β - (generalRank α β k + ε) = (β - generalRank α β k) - ε := by
        funext i
        exact (Nat.sub_sub _ _ _).symm
      rw [hd]
      rwa [genericExt_sub_generalRank_right] at he

/-- DW Theorem 2.19 / Schofield Theorem 5.4, target-quotient form. -/
theorem isGreatest_neg_eulerForm_generalSub_right [IsAlgClosed k] :
    IsGreatest {n : ℤ | ∃ ε : Q → ℕ, GeneralSub k ε β ∧
      n = -eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ ((β - ε) i : ℤ))}
        (genericExt α β k : ℤ) := by
  obtain ⟨ε, hε, he⟩ := exists_generalSub_neg_eulerForm_eq_genericExt_right
    (α := α) (β := β) (k := k)
  refine ⟨⟨ε, hε, he⟩, ?_⟩
  rintro n ⟨δ, hδ, rfl⟩
  exact neg_eulerForm_le_genericExt_of_generalSub_right hδ

/-- Nonnegative Euler pairing on every general quotient forces generic Ext to vanish. -/
theorem genericExt_eq_zero_of_generalSub_quotient_nonneg [IsAlgClosed k]
    (h : ∀ ε : Q → ℕ, GeneralSub k ε β →
      0 ≤ eulerForm Q (fun i ↦ (α i : ℤ)) (fun i ↦ ((β - ε) i : ℤ))) :
    genericExt α β k = 0 := by
  obtain ⟨ε, hε, he⟩ := exists_generalSub_neg_eulerForm_eq_genericExt_right
    (α := α) (β := β) (k := k)
  have hnonneg := h ε hε
  lia

end Euler
end Quiver.RepSpace
