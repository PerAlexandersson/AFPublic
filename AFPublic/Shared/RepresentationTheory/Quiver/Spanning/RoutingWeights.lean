/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingPartition
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingPaths
public import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sum

/-!
# Additive weights of the actual routing partition

## Main declarations

* `RoutingChain.path_addWeight`
* `sum_routing_starts_of_rank`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the contraction and path-composition steps.
All previously committed Spanning modules remain frozen.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {L T B M : Type*} [AddCommMonoid M] {E : (L ⊕ B) ≃ (T ⊕ B)}

/-- The arrow weight of a concatenated route is the literal sum of its edge weights. -/
theorem RoutingChain.path_addWeight {Q : Type*} [Quiver Q]
    (source : L → Q) (target : T → Q) (internal : B → Q)
    (edge : ∀ x, Path (Sum.elim source internal x) (Sum.elim target internal (E x)))
    (wt : ∀ {i j : Q}, (i ⟶ j) → M) {x y} (P : RoutingChain E x y) :
    (P.path source target internal edge).addWeight wt =
      (P.starts.map (fun x ↦ (edge x).addWeight wt)).sum := by
  have he (x : L ⊕ B) (y : T ⊕ B) (h : E x = y) :
      (h ▸ edge x).addWeight wt = (edge x).addWeight wt := by
    cases h
    rfl
  induction P with
  | single h =>
    simpa only [RoutingChain.path, RoutingChain.starts, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] using he _ _ h
  | @cons x b y h tail ih =>
    calc
      _ = (h ▸ edge x).addWeight wt +
          (tail.path source target internal edge).addWeight wt := Path.addWeight_comp _ _ _
      _ = (edge x).addWeight wt +
          (tail.starts.map (fun x ↦ (edge x).addWeight wt)).sum :=
        congrArg₂ HAdd.hAdd (he x (Sum.inr b) h) ih
      _ = _ := rfl

/-- Summing over the route partition counts every original edge exactly once. -/
theorem sum_routing_starts [Fintype L] [Fintype B] (E : (L ⊕ B) ≃ (T ⊕ B)) (μ ν : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
    (hν : ∀ b c, E.symm (Sum.inr b) = Sum.inr c → ν c < ν b) (F : L ⊕ B → M) :
    (∑ l, ((routingEquivChain E μ ν hμ hν l).starts.map F).sum) = ∑ x, F x := by
  have hl (l : L) : ((routingEquivChain E μ ν hμ hν l).starts.map F).sum =
      ∑ i : Fin (routingEquivChain E μ ν hμ hν l).starts.length,
        F ((routingEquivChain E μ ν hμ hν l).starts.get i) := by
    rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  simp_rw [hl]
  let G : (Σ l, Fin (routingEquivChain E μ ν hμ hν l).starts.length) → M :=
    fun p ↦ F ((routingEquivChain E μ ν hμ hν p.1).starts.get p.2)
  calc
    _ = ∑ p, G p := (Fintype.sum_sigma G).symm
    _ = _ := Equiv.sum_comp (routingPositionEquiv E μ ν hμ hν) F

/-- The rank-based partition preserves the literal sum of arrow weights. -/
theorem sum_routing_starts_of_rank [Fintype L] [Fintype B]
    (E : (L ⊕ B) ≃ (T ⊕ B)) (ρ : B → ℕ)
    (hρ : ∀ b c, E (Sum.inr b) = Sum.inr c → ρ b < ρ c) (F : L ⊕ B → M) :
    (∑ l, ((routingEquivOfRankChain E ρ hρ l).starts.map F).sum) = ∑ x, F x := by
  unfold routingEquivOfRankChain
  exact sum_routing_starts _ _ _ _ _ F

end Quiver.RepSpace.Spanning
