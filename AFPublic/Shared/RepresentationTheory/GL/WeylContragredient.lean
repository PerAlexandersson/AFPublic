/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.GL.RationalContragredient
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Weyl
import Mathlib.Tactic
public import AFPublic.Shared.RepresentationTheory.GL.MatrixPolynomialCauchy
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational

/-! # The dominant weight of a contragredient GL module -/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

variable {n : ℕ}

/-- The suffix identity, valid also when the requested prefix exceeds the rank. -/
theorem sum_prefix_neg_reverse (f : Fin n → ℤ) (m : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), -f i.rev =
      -(∑ i, f i) + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - m), f i := by
  have hr : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), f i.rev =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < n - m), f i := by
    apply Finset.sum_bij (fun i _ ↦ i.rev)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := i.isLt
      simp only [Fin.val_rev]
      lia
    · intro i _ j _ hij
      exact Fin.rev_injective hij
    · intro j hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := j.isLt
      simp only [Fin.val_rev]
      lia
    · intro i _
      rfl
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ i.val < n - m) f
  rw [Finset.sum_neg_distrib, hr]
  lia

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Inverse transpose negates the actual torus weight, on the same underlying carrier. -/
theorem weightSpace_inverseTransposeGL (ρ : Representation ℂ (GL (Fin n) ℂ) V)
    (a : Fin n → ℤ) :
    weightSpace (ρ.comp (inverseTransposeGL n).toMonoidHom) a = weightSpace ρ (-a) := by
  have hd (t : Fin n → ℂˣ) :
      (inverseTransposeGL n).toMonoidHom (diagGL t) = diagGL t⁻¹ := by
    change inverseTransposeGL n (diagGL t) = diagGL t⁻¹
    rw [inverseTransposeGL_diagGL, map_inv]
  have hc (t : Fin n → ℂˣ) : weightChar ℂ (-a) t = weightChar ℂ a t⁻¹ := by
    simp only [weightChar_apply, torusCharacter_def, Pi.neg_apply, Pi.inv_apply,
      _root_.zpow_neg, _root_.inv_zpow]
  ext v
  simp only [mem_weightSpace_iff]
  constructor
  · intro h t
    have ht := h t⁻¹
    rw [MonoidHom.comp_apply, hd, inv_inv] at ht
    rw [hc]
    exact ht
  · intro h t
    have ht := h t⁻¹
    rw [hc, inv_inv] at ht
    rw [MonoidHom.comp_apply, hd]
    exact ht

/-- All weights of one rational Weyl module have the same total sum. -/
theorem sum_eq_of_weightSpace_rationalWeylRep_ne_bot (l : DominantWeight n)
    {a : Fin n → ℤ} (ha : weightSpace (rationalWeylRep ℂ n l) a ≠ ⊥) :
    ∑ i, a i = ∑ i, l.val i := by
  have ha' := ha
  have hl := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  rw [weightSpace_rationalWeylRep] at ha' hl
  have h₁ := (nonneg_and_sum_eq_of_weightSpace_weylRepOfShape_ne_bot ha').2
  have h₂ := (nonneg_and_sum_eq_of_weightSpace_weylRepOfShape_ne_bot hl).2
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at h₁ h₂
  lia

/-- The negated reverse of the original highest weight occurs after inverse transpose. -/
theorem weightSpace_inverseTranspose_rationalWeylRep_self_ne_bot (l : DominantWeight n) :
    weightSpace ((rationalWeylRep ℂ n l).comp (inverseTransposeGL n).toMonoidHom)
      l.dual.val ≠ ⊥ := by
  rw [weightSpace_inverseTransposeGL]
  have he : -l.dual.val = l.val ∘ Fin.revPerm := by
    funext i
    simp only [Pi.neg_apply, DominantWeight.dual_apply, neg_neg, Function.comp_apply,
      Fin.revPerm_apply]
  rw [he]
  exact (weightSpace_eq_bot_comp_perm_iff (rationalWeylRep ℂ n l)
    Fin.revPerm l.val).not.mpr (weightSpace_rationalWeylRep_self_ne_bot ℂ l)

/-- Every inverse-transpose weight is dominated by the negated reverse highest weight. -/
theorem sum_le_sum_of_weightSpace_inverseTranspose_rationalWeylRep_ne_bot
    (l : DominantWeight n) {a : Fin n → ℤ}
    (ha : weightSpace ((rationalWeylRep ℂ n l).comp
      (inverseTransposeGL n).toMonoidHom) a ≠ ⊥) (m : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), a i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), l.dual.val i := by
  rw [weightSpace_inverseTransposeGL] at ha
  let b : Fin n → ℤ := (-a) ∘ Fin.revPerm
  have hb : weightSpace (rationalWeylRep ℂ n l) b ≠ ⊥ :=
    (weightSpace_eq_bot_comp_perm_iff _ Fin.revPerm (-a)).not.mpr ha
  have h₁ := sum_prefix_neg_reverse b m
  have h₂ := sum_prefix_neg_reverse l.val m
  have ht := sum_eq_of_weightSpace_rationalWeylRep_ne_bot l hb
  have hd := sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot hb (n - m)
  rw [ht] at h₁
  simp only [b, Function.comp_apply, Fin.revPerm_apply, Pi.neg_apply,
    Fin.rev_rev, neg_neg] at h₁ hd
  simp only [DominantWeight.dual_apply]
  linarith only [h₁, h₂, hd]

/-- Contragredience reverses and negates the rational highest weight, including rank zero. -/
theorem nonempty_equiv_rationalWeylRep_dual (l : DominantWeight n) :
    Nonempty ((rationalWeylRep ℂ n l).dual.Equiv (rationalWeylRep ℂ n l.dual)) := by
  let ρ := rationalWeylRep ℂ n l
  let φ := inverseTransposeGL n
  have hρ := isRationalRep_rationalWeylRep n l
  have : Representation.IsIrreducible (ρ.comp φ.toMonoidHom) :=
    (φ.isIrreducible_comp_equiv_iff ρ).mpr inferInstance
  obtain ⟨l', ⟨E⟩⟩ := hρ.comp_inverseTransposeGL.exists_nonempty_equiv_rationalWeylRep
  have he : l.dual.val = l'.val := E.eq_of_forall_sum_filter_lt_le
    (weightSpace_inverseTranspose_rationalWeylRep_self_ne_bot l)
    (fun _ ha ↦ sum_le_sum_of_weightSpace_inverseTranspose_rationalWeylRep_ne_bot l ha)
    (weightSpace_rationalWeylRep_self_ne_bot ℂ l')
    (fun _ ha ↦ sum_le_sum_of_weightSpace_rationalWeylRep_ne_bot ha)
  have hl : l.dual = l' := Subtype.ext he
  obtain ⟨F⟩ := nonempty_equiv_inverseTranspose_dual hρ
  rw [hl]
  exact ⟨F.symm.trans E⟩

end TauCeti
