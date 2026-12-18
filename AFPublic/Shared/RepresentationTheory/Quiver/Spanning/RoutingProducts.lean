/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingPartition
public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.RoutingRankOne
import Mathlib.Tactic

/-!
# Exact products of routing and pairing factors

## Main declarations

* `RoutingChain.prod_starts`
* `prod_routing_starts`
* `prod_routing_pairProduct`
* `prod_routing_pairProduct_of_rank`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {L T B K : Type*} [CommRing K] {E : (L ⊕ B) ≃ (T ⊕ B)}

/-- Edge products split into the initial factor and exactly the internal pairing factors. -/
theorem RoutingChain.prod_starts (F : L ⊕ B → K) {x y} (P : RoutingChain E x y) :
    (P.starts.map F).prod = F x * P.pairProduct (fun b ↦ F (Sum.inr b)) := by
  induction P with
  | single h => rfl
  | @cons x b y h tail ih =>
    change F x * (tail.starts.map F).prod =
      F x * (F (Sum.inr b) * tail.pairProduct (fun b ↦ F (Sum.inr b)))
    rw [ih]

variable [Fintype L] [Fintype B]
variable (E : (L ⊕ B) ≃ (T ⊕ B)) (μ ν : B → ℕ)
variable (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
variable (hν : ∀ b c, E.symm (Sum.inr b) = Sum.inr c → ν c < ν b)

/-- Products over all route edges are exactly products over the original network edges. -/
theorem prod_routing_starts (F : L ⊕ B → K) :
    (∏ l, ((routingEquivChain E μ ν hμ hν l).starts.map F).prod) = ∏ x, F x := by
  have hl (l : L) : ((routingEquivChain E μ ν hμ hν l).starts.map F).prod =
      ∏ i : Fin (routingEquivChain E μ ν hμ hν l).starts.length,
        F ((routingEquivChain E μ ν hμ hν l).starts.get i) := by
    rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  simp_rw [hl]
  let G : (Σ l, Fin (routingEquivChain E μ ν hμ hν l).starts.length) → K :=
    fun p ↦ F ((routingEquivChain E μ ν hμ hν p.1).starts.get p.2)
  calc
    _ = ∏ p, G p := (Fintype.prod_sigma G).symm
    _ = _ := Equiv.prod_comp (routingPositionEquiv E μ ν hμ hν) F

/-- Concatenating all source-leg routes contributes each original pairing once, with scalar 1. -/
theorem prod_routing_pairProduct (pair : B → K) :
    (∏ l, (routingEquivChain E μ ν hμ hν l).pairProduct pair) = ∏ b, pair b := by
  let F : L ⊕ B → K := Sum.elim (fun _ ↦ 1) pair
  have hl (l : L) : (routingEquivChain E μ ν hμ hν l).pairProduct pair =
      ((routingEquivChain E μ ν hμ hν l).starts.map F).prod := by
    simpa only [F, Sum.elim_inl, Sum.elim_inr, one_mul] using
      ((routingEquivChain E μ ν hμ hν l).prod_starts F).symm
  simp_rw [hl]
  rw [prod_routing_starts]
  simp only [F, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, one_mul]

/-- The strict-rank construction preserves the literal product of all internal pairings. -/
theorem prod_routing_pairProduct_of_rank (ρ : B → ℕ)
    (hρ : ∀ b c, E (Sum.inr b) = Sum.inr c → ρ b < ρ c) (pair : B → K) :
    (∏ l, (routingEquivOfRankChain E ρ hρ l).pairProduct pair) = ∏ b, pair b := by
  unfold routingEquivOfRankChain
  exact prod_routing_pairProduct _ _ _ _ _ pair

end Quiver.RepSpace.Spanning
