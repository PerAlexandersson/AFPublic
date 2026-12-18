/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import Mathlib.Tactic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.LittlewoodRichardson
import AFPublic.Shared.RepresentationTheory.GL.WeylHom
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic

/-!
# General linear tensor-product Hom dimensions

## Main declarations

* `TauCeti.finrank_intertwining_tprod_weylRepOfShape`: the central tensor-product
  multiplicity is the number of ordinary Littlewood--Richardson tableaux.

Source: companion `prelim-the-three-arm-calculation`, revision `6b849680`, central
vertex calculation. The equivariant LR decomposition is imported from the pinned
Tau Ceti `d91980bd`, `WeylModule/LittlewoodRichardson.lean`; its summands are counted
using Schur's lemma, rather than identifying multiplicities with characters by fiat.
-/

public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory YoungDiagram
open scoped TensorProduct

universe u

namespace TauCeti

/-- Equivalent target representations have equal intertwining dimensions. -/
theorem finrank_intertwining_congr_right {k G : Type*} {V W Z : Type u}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] (τ : _root_.Representation k G Z)
    {ρ : _root_.Representation k G V} {σ : _root_.Representation k G W} (e : ρ.Equiv σ) :
    Module.finrank k (τ.IntertwiningMap ρ) = Module.finrank k (τ.IntertwiningMap σ) :=
  ((Rep.homLinearEquiv _ _).symm ≪≫ₗ
    Linear.homCongr k (Iso.refl (Rep.of τ)) (Rep.mkIso e) ≪≫ₗ
    Rep.homLinearEquiv _ _).finrank_eq

/-- Equivalent source representations have equal intertwining dimensions. -/
theorem finrank_intertwining_congr_left {k G : Type*} {V W Z : Type u}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] (τ : _root_.Representation k G Z)
    {ρ : _root_.Representation k G V} {σ : _root_.Representation k G W} (e : ρ.Equiv σ) :
    Module.finrank k (ρ.IntertwiningMap τ) = Module.finrank k (σ.IntertwiningMap τ) :=
  ((Rep.homLinearEquiv _ _).symm ≪≫ₗ
    Linear.homCongr k (Rep.mkIso e) (Iso.refl (Rep.of τ)) ≪≫ₗ
    Rep.homLinearEquiv _ _).finrank_eq

/-- The central GL Hom multiplicity with the actual LR-tableau indexing.
No cardinality compatibility hypothesis on the three shapes is needed. -/
theorem finrank_intertwining_tprod_weylRepOfShape (n : ℕ) (lam mu nu : YoungDiagram)
    (hnu : nu.colLen 0 ≤ n) :
    Module.finrank ℂ ((weylRepOfShape ℂ n nu).IntertwiningMap
      ((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n mu))) =
        Nat.card (LRTableau lam nu mu) := by
  classical
  let _ : Fintype (LRTableau lam nu mu) := Fintype.ofFinite _
  let P := {p : (lam.card + mu.card).Partition // (ofPartition p).colLen 0 ≤ n}
  let _ (p : P) : Fintype (LRTableau lam (ofPartition p.val) mu) := Fintype.ofFinite _
  obtain ⟨e⟩ := nonempty_equiv_tprod_weylRepOfShape_lrTableau n lam mu
  rw [finrank_intertwining_congr_right (weylRepOfShape ℂ n nu) e,
    (_root_.Representation.IntertwiningMap.directSumLinearEquiv _ _).finrank_eq,
    Module.finrank_pi_fintype, Fintype.sum_sigma]
  have hh (p : P) : Module.finrank ℂ ((weylRepOfShape ℂ n nu).IntertwiningMap
      (weylRepOfShape ℂ n (ofPartition p.val))) =
        if nu = ofPartition p.val then 1 else 0 :=
    finrank_intertwining_weylRepOfShape ℂ n nu _ hnu p.property
  simp_rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  by_cases hc : nu.card = lam.card + mu.card
  · let p : P := ⟨nu.toPartition hc, by simpa using hnu⟩
    rw [Finset.sum_eq_single p]
    · simp only [p, ofPartition_toPartition hc, ite_true, mul_one, Nat.card_eq_fintype_card]
    · intro q _ hqp
      have hne : nu ≠ ofPartition q.val := by
        intro he
        apply hqp
        apply Subtype.ext
        apply ofPartition_injective
        simpa [p] using he.symm
      simp [hne]
    · simp
  · have he (q : P) : nu ≠ ofPartition q.val := by
      intro h
      apply hc
      rw [h, card_ofPartition]
    simp only [he, ite_false, mul_zero, Finset.sum_const_zero]
    let _ : IsEmpty (LRTableau lam nu mu) := ⟨fun T ↦ hc T.card_eq⟩
    exact (Nat.card_of_isEmpty (α := LRTableau lam nu mu)).symm

end TauCeti
