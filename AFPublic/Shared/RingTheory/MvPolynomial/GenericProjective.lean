/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Tactic
import AFPublic.Shared.RingTheory.MvPolynomial.PrimitiveGeneric
import AFPublic.Shared.RingTheory.MvPolynomial.FactorSplitSpans
import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluationSpans
public import AFPublic.Shared.RingTheory.MvPolynomial.FactorEvaluation

/-! # Spreading projective identities from a source open set -/

public section

noncomputable section

namespace MvPolynomial

variable {k σ τ : Type*} [Field k]

/-- Evaluation is independent of the order in which the source and target are fixed. -/
theorem eval_specializeSource (P : MvPolynomial (σ ⊕ τ) k) (x : σ → k) (y : τ → k) :
    eval y (specializeRight x (rename Sum.swap P)) = eval (Sum.elim x y) P := by
  rw [eval_specializeRight, eval_rename]
  congr 2
  ext (_ | _) <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial density clears a projective identity from a nonempty source open.
The pivot may vanish at subsequent specializations; the polynomial identity survives. -/
theorem rectangle_of_associated_source_specializations [Infinite k]
    (P T : MvPolynomial (σ ⊕ τ) k) {d : MvPolynomial σ k} (hd : d ≠ 0)
    (h : ∀ x : σ → k, eval x d ≠ 0 →
      Associated (specializeRight x (rename Sum.swap P))
        (specializeRight x (rename Sum.swap T))) (y₀ : τ → k) :
    P * rename Sum.inl (specializeRight y₀ T) =
      rename Sum.inl (specializeRight y₀ P) * T := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_eq_zero_on_nonvanishing
    (show rename Sum.inl d ≠ 0 from fun hz ↦ hd
      (rename_injective _ Sum.inl_injective (hz.trans (map_zero _).symm)))
  intro z hz
  let x : σ → k := fun s ↦ z (Sum.inl s)
  let y : τ → k := fun t ↦ z (Sum.inr t)
  have he : Sum.elim x y = z := by funext v; cases v <;> rfl
  have hx : eval x d ≠ 0 := by simpa only [eval_rename, x, Function.comp_def] using hz
  have hi := eval_rectangle_of_associated (h x hx) y y₀
  simp only [eval_specializeSource] at hi
  rw [he] at hi
  simp only [map_sub, map_mul, eval_rename, eval_specializeRight]
  exact sub_eq_zero.mpr hi

set_option maxHeartbeats 800000 in
-- The two iterated fraction-ring coefficient structures require extra unification work.
set_option backward.isDefEq.respectTransparency false in
/-- Projective equality on a source open gives association over the source function field. -/
theorem associated_generic_flip_of_source_specializations [Infinite k]
    {P T : MvPolynomial (σ ⊕ τ) k} (hP : P ≠ 0) (hT : T ≠ 0)
    {d : MvPolynomial σ k} (hd : d ≠ 0)
    (h : ∀ x : σ → k, eval x d ≠ 0 →
      Associated (specializeRight x (rename Sum.swap P))
        (specializeRight x (rename Sum.swap T))) :
    Associated (genericRight (rename Sum.swap P))
      (genericRight (rename Sum.swap T)) := by
  have hex : ∃ z, eval z T ≠ 0 := by
    by_contra! hz
    exact hT (MvPolynomial.funext fun z ↦ by simpa only [map_zero] using hz z)
  obtain ⟨z, hz⟩ := hex
  let y₀ : τ → k := fun t ↦ z (Sum.inr t)
  let q := specializeRight y₀ T
  let n := specializeRight y₀ P
  have hq : q ≠ 0 := fun hq ↦ hz <| by
    have hez : Sum.elim (fun s ↦ z (Sum.inl s)) y₀ = z := by
      ext (_ | _) <;> rfl
    rw [← hez, ← eval_specializeRight]
    change eval _ q = 0
    rw [hq, map_zero]
  have hid := rectangle_of_associated_source_specializations P T hd h y₀
  change P * rename Sum.inl q = rename Sum.inl n * T at hid
  have hn : n ≠ 0 := fun hn ↦
    mul_ne_zero hP (fun he ↦ hq (rename_injective _ Sum.inl_injective (he.trans (map_zero _).symm)))
      (by simpa only [hn, map_zero, zero_mul] using hid)
  let φ : MvPolynomial (σ ⊕ τ) k →+*
      MvPolynomial τ (FractionRing (MvPolynomial σ k)) :=
    genericRight.comp (rename (R := k) Sum.swap).toRingHom
  have he (r : MvPolynomial σ k) : φ (rename Sum.inl r) =
      C (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) r) := by
    change genericRight (rename Sum.swap (rename Sum.inl r)) = _
    rw [rename_rename]
    change genericRight (rename Sum.inr r) = _
    exact genericRight_rename_inr r
  have hu (r : MvPolynomial σ k) (hr : r ≠ 0) : IsUnit (φ (rename Sum.inl r)) := by
    rw [he]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hr).isUnit.map C
  have huq := hu q hq
  have hun := hu n hn
  have hid' : φ P * φ (rename Sum.inl q) = φ (rename Sum.inl n) * φ T := by
    simpa only [map_mul] using congrArg φ hid
  exact (associated_mul_unit_right (φ P) _ huq).trans
    ((Associated.of_eq hid').trans (associated_unit_mul_left (φ T) _ hun))

/-- A mixed prime dividing the reference product also divides every projectively
associated section over the source function field. Pure source factors are excluded
by the explicit nonunit condition, so contraction introduces no denominator premise. -/
theorem dvd_of_associated_generic_flip {F P T : MvPolynomial (σ ⊕ τ) k}
    (hF : Prime F) (hu : ¬ IsUnit (genericRight (rename Sum.swap F))) (hFT : F ∣ T)
    (hPT : Associated (genericRight (rename Sum.swap P))
      (genericRight (rename Sum.swap T))) : F ∣ P := by
  have hp : Prime (rename Sum.swap F) :=
    ((MulEquiv.prime_iff (renameEquiv k (Equiv.sumComm σ τ)).toMulEquiv).mpr hF)
  have hd : genericRight (rename Sum.swap F) ∣ genericRight (rename Sum.swap P) :=
    (map_dvd genericRight (map_dvd (rename Sum.swap) hFT)).trans hPT.symm.dvd
  have hh := dvd_of_genericRight_dvd_prime hp hu hd
  have hh' := map_dvd (rename Sum.swap) hh
  have hs : Sum.swap ∘ Sum.swap = (id : σ ⊕ τ → σ ⊕ τ) := by
    ext (_ | _) <;> rfl
  simpa only [rename_rename, hs, rename_id, AlgHom.id_apply] using hh'

/-- A generic source unit is precisely a pure source polynomial (when nonzero). -/
theorem exists_rename_inl_of_isUnit_generic_flip {P : MvPolynomial (σ ⊕ τ) k}
    (hu : IsUnit (genericRight (rename Sum.swap P))) :
    ∃ r : MvPolynomial σ k, P = rename Sum.inl r := by
  obtain ⟨r, hr⟩ := exists_rename_inr_of_isUnit_genericRight hu
  refine ⟨r, ?_⟩
  have hh := congrArg (rename (R := k) Sum.swap) hr
  have hs : Sum.swap ∘ Sum.swap = (id : σ ⊕ τ → σ ⊕ τ) := by
    ext (_ | _) <;> rfl
  simpa only [rename_rename, hs, rename_id, AlgHom.id_apply,
    Function.comp_def, Sum.swap_inr] using hh

set_option backward.isDefEq.respectTransparency false in
/-- Adding independent source coordinates cannot turn a genuinely mixed polynomial
into a source-only unit. This is purely a variable-support argument. -/
theorem not_isUnit_generic_flip_rename_source {υ : Type*} (f : σ → υ)
    (hf : Function.Injective f) {P : MvPolynomial (σ ⊕ τ) k} (hP : P ≠ 0)
    (hu : ¬ IsUnit (genericRight (rename Sum.swap P))) :
    ¬ IsUnit (genericRight (rename Sum.swap (rename (Sum.map f id) P))) := by
  classical
  intro hnew
  obtain ⟨r, hr⟩ := exists_rename_inl_of_isUnit_generic_flip hnew
  have hi : Function.Injective (Sum.map f (id : τ → τ)) :=
    Sum.map_injective.mpr ⟨hf, Function.injective_id⟩
  have hsupp : (↑P.vars : Set (σ ⊕ τ)) ⊆ Set.range Sum.inl := by
    intro v hv
    cases v with
    | inl a => exact ⟨a, rfl⟩
    | inr b =>
      have hdeg : (rename (Sum.map f id) P).degreeOf (Sum.inr b) ≠ 0 := by
        rw [← show Sum.map f id (Sum.inr b) = Sum.inr b from rfl,
          degreeOf_rename_of_injective hi]
        exact mem_vars_iff_degreeOf_ne_zero.mp hv
      have hm := mem_vars_iff_degreeOf_ne_zero.mpr hdeg
      rw [hr] at hm
      obtain ⟨a, _, he⟩ := mem_vars_rename Sum.inl r hm
      cases he
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range P Sum.inl Sum.inl_injective hsupp
  have hq0 : q ≠ 0 := fun hz ↦ hP (by rw [← hq, hz, map_zero])
  apply hu
  rw [← hq, rename_rename]
  change IsUnit (genericRight (rename Sum.inr q))
  rw [genericRight_rename_inr]
  exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq0).isUnit.map C

end MvPolynomial
