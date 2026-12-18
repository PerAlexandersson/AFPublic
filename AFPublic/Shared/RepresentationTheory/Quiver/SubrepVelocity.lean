/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedVelocity
public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualEuler
public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GeneralSub
import AFPublic.Shared.RepresentationTheory.Quiver.LocalLemma
import Mathlib.Tactic

/-!
# Subrepresentations of a source with all arrow velocities

In the count of `local-lemma-2` we may work at a moving target. Even
after a field extension, the velocities of an independent source
surject onto the arrow space. Restricting to a subrepresentation and
projecting to the quotient identifies each such velocity with a
coboundary.
-/

public section

namespace Quiver.RepSpace

open Module

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b : Q → ℕ}
  {A : CoordRep k Q a} {B : CoordRep k Q b}

private noncomputable def normalComponent {V : Type} [AddCommGroup V] [Module k V]
    {δ : Derivation ℤ k k} (d : Connection δ V) (S : Submodule k V) :
    S →ₗ[k] V ⧸ S where
  toFun x := S.mkQ (d x)
  map_add' x y := by simp
  map_smul' t x := by simp

/-- Every subrepresentation of a source admitting all velocities
has vanishing Ext to its quotient. -/
theorem extSpace_subrep_of_velocities
    (hs : ∀ X, ∃ Y, (X, Y) ∈ pairVelocity A B) (S : Subrep A) :
    Subsingleton (extSpace S.restrict S.quotient) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply LinearMap.range_eq_top.mpr
  intro Z
  choose X hX using fun i j e ↦
    restrict_quotient_surjective (S.carrier i) (S.carrier j) (Z i j e)
  obtain ⟨Y, hY⟩ := hs X
  obtain ⟨δ, d, d', he⟩ := (mem_pairVelocity _).mp hY
  have hx : X = arrowVelocity A d := congrArg Prod.fst he
  refine ⟨fun i ↦ -normalComponent (d i) (S.carrier i), ?_⟩
  funext i j e
  refine LinearMap.ext fun x ↦ ?_
  have hz : (S.carrier j).mkQ (X i j e x) = Z i j e x :=
    LinearMap.congr_fun (hX i j e) x
  rw [← hz, hx]
  change S.quotient i j e (-(S.carrier i).mkQ (d i x)) -
    (-(S.carrier j).mkQ (d j (S.restrict i j e x))) =
      (S.carrier j).mkQ ((d i).diff (d j) (A i j e) x)
  rw [map_neg, Subrep.quotient_apply, Subrep.restrict_apply, Connection.diff_apply, map_sub]
  abel

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [IsAlgClosed k] [CharZero k]

omit [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] in
/-- The subdimensions at this particular source are general subdimensions. -/
theorem generalSub_of_velocities [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    (hs : ∀ X, ∃ Y, (X, Y) ∈ pairVelocity A B) (S : Subrep A) :
    GeneralSub k (fun i ↦ finrank k (S.carrier i)) a := by
  let : Fintype Q := Fintype.ofFinite Q
  let : ∀ i j : Q, Fintype (i ⟶ j) := fun _ _ ↦ Fintype.ofFinite _
  have hdim (i : Q) : finrank k ((Fin (a i) → k) ⧸ S.carrier i) +
      finrank k (S.carrier i) = a i := by
    simpa using (S.carrier i).finrank_quotient_add_finrank
  apply (generalSub_iff_genericExt_eq_zero (fun i ↦ by have := hdim i; lia)).mpr
  apply Nat.eq_zero_of_le_zero
  have ht := genericExt_le_of_finrank (α := fun i ↦ finrank k (S.carrier i))
    (β := a - fun i ↦ finrank k (S.carrier i)) S.restrict S.quotient (fun i ↦ rfl)
    (fun i ↦ by rw [Pi.sub_apply]; have := hdim i; lia)
  exact ht.trans_eq (finrank_zero_iff.mpr (extSpace_subrep_of_velocities hs S))

/-- The subquotient inequalities at the moving pair need only the
quotient inequalities on its target. -/
theorem subquotientNonneg_of_velocities
    (hs : ∀ X, ∃ Y, (X, Y) ∈ pairVelocity A B)
    (hB : ∀ L : Subrep B, 0 ≤ pairEuler k (fun i ↦ Fin (a i) → k)
      (fun i ↦ (Fin (b i) → k) ⧸ L.carrier i)) :
    SubquotientNonneg A B := by
  intro S L
  refine eulerForm_nonneg_of_generalSub_of_quotient
    (generalSub_of_velocities hs S) B ?_ L (fun _ ↦ rfl)
  intro T
  simpa only [pairEuler, finrank_fin_fun] using hB T

end Quiver.RepSpace
