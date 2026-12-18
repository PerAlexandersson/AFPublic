/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.SemiInvariant.WeightSpaces
import Mathlib.Tactic
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HereditaryBoundRelations
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic

/-!
# Acyclicity and an actual height after relation elimination

## Main declarations

* `isAcyclic_of_admissibleIdeal_eq_bot`: admissibility of zero excludes oriented cycles.
* `pathCountHeight_acyclic`: numbers of paths ending at a vertex give a strict arrow height.

Source: companion revision 6b849680, `models-proposition-1`, the acyclic perpendicular quiver.
These are algebraic consequences of the proved vanishing of the actual admissible ideal.
TauCeti `RepresentationTheory/Quiver/Acyclic/FinitePaths.lean`, d91980bd (Apache-2.0),
supplies bounded-path finiteness and the closed-path characterization.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Reduction

open TauCeti

variable {k Q : Type} [Field k] [Finite Q] [Quiver.{0} Q]

/-- The lower admissibility bound for the zero ideal bounds every path length, hence excludes
oriented cycles. We retain the actual quiver; no replacement by its underlying graph is made. -/
theorem isAcyclic_of_admissibleIdeal_eq_bot [∀ i j : Q, Finite (i ⟶ j)]
    (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] (hI : IsAdmissibleIdeal I) (hbot : I = ⊥) :
    TauCeti.Quiver.IsAcyclic Q := by
  obtain ⟨N, hN⟩ := hI.exists_ofPath_mem
  have hlen : ∀ p : TauCeti.Quiver.TotalPath Q, p.2.2.length < N := by
    intro p
    by_contra hp
    have hz : (TauCeti.PathAlgebra.ofPath p : pathAlgebra k Q) = 0 := by
      have hm := hN p (by lia)
      simpa only [hbot, Submodule.mem_bot] using hm
    exact (pathAlgebraBasis k Q).ne_zero p (by
      simpa only [coe_pathAlgebraBasis] using hz)
  exact isAcyclic_of_finite_paths (Set.finite_univ_iff.mp
    ((TauCeti.Quiver.finite_setOf_length_lt N).subset (fun p _ ↦ hlen p)))

/-- Count actual paths ending at v. This becomes an acyclic height when the path set is finite. -/
def pathCountHeight (Q : Type) [Quiver.{0} Q] (v : Q) : ℕ :=
  Nat.card (Σ u : Q, _root_.Quiver.Path u v)

/-- Appending an arrow injects paths ending at its tail into paths ending at its head and misses
the trivial path at the head. Thus the actual path counts strictly increase along every arrow. -/
theorem pathCountHeight_acyclic [∀ i j : Q, Finite (i ⟶ j)]
    (hQ : TauCeti.Quiver.IsAcyclic Q) : IsAcyclicBy (pathCountHeight Q) := by
  classical
  let : Finite (Σ a b : Q, _root_.Quiver.Path a b) := finite_paths_of_isAcyclic hQ
  let : ∀ v : Q, Finite (Σ u : Q, _root_.Quiver.Path u v) := fun v ↦
    Finite.of_injective (fun p ↦ (⟨p.1, v, p.2⟩ : TauCeti.Quiver.TotalPath Q)) (by
      intro p q hpq
      cases p with | mk a p =>
        cases q with | mk b q =>
          cases hpq
          rfl)
  intro i j ⟨a⟩
  let : Fintype (Σ u : Q, _root_.Quiver.Path u i) := Fintype.ofFinite _
  let : Fintype (Σ u : Q, _root_.Quiver.Path u j) := Fintype.ofFinite _
  let f : (Σ u : Q, _root_.Quiver.Path u i) → Σ u : Q, _root_.Quiver.Path u j :=
    fun p ↦ ⟨p.1, p.2.cons a⟩
  have hinj : Function.Injective f := by
    rintro ⟨u, p⟩ ⟨v, q⟩ hpq
    have huv : u = v := congrArg Sigma.fst hpq
    subst v
    have hc : p.cons a = q.cons a := eq_of_heq (Sigma.mk.inj_iff.mp hpq).2
    exact congrArg (Sigma.mk u) (eq_of_heq (_root_.Quiver.Path.cons.inj hc).2.1)
  have hmiss : ¬ Function.Surjective f := by
    intro hf
    obtain ⟨⟨u, p⟩, hp⟩ := hf ⟨j, _root_.Quiver.Path.nil⟩
    have heq : u = j := congrArg Sigma.fst hp
    subst u
    have hc : p.cons a = _root_.Quiver.Path.nil := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    exact _root_.Quiver.Path.cons_ne_nil p a hc
  simpa only [pathCountHeight, Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective f hinj hmiss

end Quiver.RepSpace.Reduction
