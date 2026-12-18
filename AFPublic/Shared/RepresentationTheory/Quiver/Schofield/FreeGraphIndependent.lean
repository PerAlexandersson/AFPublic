/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.FreeGraphMotion
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.Differential
import AFPublic.Shared.RingTheory.MvPolynomial.JacobianAlgebraicIndependent

/-! # Independent outputs on the free graph chart -/

public section

namespace Quiver.RepSpace

open MvPolynomial

variable {k Q : Type} [Field k] [Quiver.{0} Q] {b c : Q → ℕ}

private theorem freeGraphPoint_independent (ε : Type) :
    AlgebraicIndependent k (freeGraphPoint k ε b c) := by
  let A := MvPolynomial (FreeGraphVar ε b c) k
  let F := FractionRing A
  let P := MvPolynomial (AIdx c b) F
  let Ω := FractionRing P
  let x : FreeGraphVar ε b c → F := fun t ↦ algebraMap A F (X t)
  let y : AIdx c b → Ω := fun t ↦ algebraMap P Ω (X t)
  have hx : AlgebraicIndependent k x := (algebraicIndependent_X _ _).map'
    (f := IsScalarTower.toAlgHom k A F) (IsFractionRing.injective A F)
  have hy : AlgebraicIndependent F y := (algebraicIndependent_X _ _).map'
    (f := IsScalarTower.toAlgHom F P Ω) (IsFractionRing.injective P Ω)
  let e : ChartVar b c ↪ AIdx c b ⊕ FreeGraphVar ε b c :=
    { toFun := fun
        | .inl t => .inr (.inr (.inl t))
        | .inr (.inl t) => .inr (.inr (.inr (.inl t)))
        | .inr (.inr (.inl t)) => .inr (.inr (.inr (.inr t)))
        | .inr (.inr (.inr t)) => .inl t
      inj' := by
        rintro (t | (t | (t | t))) (u | (u | (u | u))) h <;> simp_all }
  let m := Sum.elim y (fun i ↦ algebraMap P Ω (C (x i)))
  have hm : Sum.elim y (algebraMap F Ω ∘ x) = m := by
    funext t
    rcases t with t | t
    · rfl
    · exact IsScalarTower.algebraMap_apply F P Ω _
  have he : m ∘ e = freeGraphPoint k ε b c := by
    funext t
    rcases t with t | (t | (t | t)) <;> rfl
  rw [← he, ← hm]
  exact (hx.sumElim_comp hy).comp e e.injective

/-- Vanishing generic Ext makes the output of the free graph chart algebraically independent. -/
theorem independent_chartMap_freeGraphPoint [CharZero k] [Fintype Q]
    [∀ i j : Q, Finite (i ⟶ j)] (ε : Type) (hext : genericExt b c k = 0) :
    AlgebraicIndependent k (chartMap (freeGraphPoint k ε b c)) := by
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  obtain ⟨A, B, _, hE⟩ := exists_pair_finrank_homSpace_extSpace_eq b c k
  have hJ := jacobiMatrixAt_chartPoly_surjective_of_finrank_extSpace_eq_zero A B (hE.trans hext)
  have hP := MvPolynomial.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt_of_charZero hJ
  have he : (aeval (R := k) (freeGraphPoint k ε b c)) ∘ chartPoly b c k =
      chartMap (freeGraphPoint k ε b c) := _root_.funext (aeval_chartPoly _)
  rw [← he]
  exact hP.map' (algebraicIndependent_iff_injective_aeval.mp (freeGraphPoint_independent ε))

end Quiver.RepSpace
