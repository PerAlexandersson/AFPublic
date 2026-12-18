/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Finite acyclic routing and endpoint bijections

## Main declarations

* `RoutingChain`
* `routing_terminal_exists`
* `routingEquivOfRank`
* `routingEquivOfRankChain`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {L R B : Type*}

/-- A route follows a bijection, continuing only through the shared internal labels. -/
inductive RoutingChain (E : (L ⊕ B) ≃ (R ⊕ B)) : L ⊕ B → R ⊕ B → Type _
  | single {x y} (h : E x = y) : RoutingChain E x y
  | cons {x b y} (h : E x = Sum.inr b) (tail : RoutingChain E (Sum.inr b) y) :
      RoutingChain E x y

namespace RoutingChain

variable {E : (L ⊕ B) ≃ (R ⊕ B)}

/-- Continue a route once its current endpoint is an internal label. -/
def appendAt {x y} (P : RoutingChain E x y) :
    ∀ {b z}, y = Sum.inr b → RoutingChain E (Sum.inr b) z → RoutingChain E x z := by
  induction P with
  | single h => intro b z hy Q; exact .cons (h.trans hy) Q
  | cons h _ ih => intro b z hy Q; exact .cons h (ih hy Q)

/-- Join two routes at a common internal label. -/
def trans {x b y} (P : RoutingChain E x (Sum.inr b))
    (Q : RoutingChain E (Sum.inr b) y) : RoutingChain E x y :=
  P.appendAt rfl Q

/-- Reverse a route using the inverse bijection, preserving all internal labels. -/
def reverse {x y} (P : RoutingChain E x y) : RoutingChain E.symm y x := by
  induction P with
  | single h => exact .single (E.symm_apply_eq.mpr h.symm)
  | cons h _ ih => exact ih.trans (.single (E.symm_apply_eq.mpr h.symm))

/-- From a fixed start there is at most one external terminal label. -/
theorem terminal_unique {x r r'} (P : RoutingChain E x (Sum.inl r))
    (Q : RoutingChain E x (Sum.inl r')) : r = r' := by
  have aux {x y} (P : RoutingChain E x y) :
      ∀ {r r'}, y = Sum.inl r → RoutingChain E x (Sum.inl r') → r = r' := by
    induction P with
    | single h =>
      intro r r' hy Q
      cases Q with
      | single h' => exact Sum.inl.inj (hy.symm.trans (h.symm.trans h'))
      | cons h' _ => exact False.elim (Sum.inl_ne_inr (hy.symm.trans (h.symm.trans h')))
    | cons h _ ih =>
      intro r r' hy Q
      cases Q with
      | single h' => exact False.elim (Sum.inl_ne_inr (h'.symm.trans h))
      | @cons _ b' _ h' tail' =>
        obtain rfl := Sum.inr.inj (h.symm.trans h')
        exact ih hy tail'
  exact aux P rfl Q

/-- Distinct external starts cannot merge into the same external terminal. -/
theorem initial_unique {l l' y} (P : RoutingChain E (Sum.inl l) y)
    (Q : RoutingChain E (Sum.inl l') y) : l = l' :=
  P.reverse.terminal_unique Q.reverse

end RoutingChain

/-- A strictly decreasing internal measure forces every route to reach an external end. -/
theorem routing_terminal_exists (E : (L ⊕ B) ≃ (R ⊕ B)) (μ : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b) (x : L ⊕ B) :
    ∃ r, Nonempty (RoutingChain E x (Sum.inl r)) := by
  have hi (b : B) : ∃ r, Nonempty (RoutingChain E (Sum.inr b) (Sum.inl r)) := by
    induction b using (measure μ).wf.induction with
    | h b ih =>
      cases he : E (Sum.inr b) with
      | inl r => exact ⟨r, ⟨.single he⟩⟩
      | inr c =>
        obtain ⟨r, ⟨P⟩⟩ := ih c (hμ b c he)
        exact ⟨r, ⟨.cons he P⟩⟩
  cases he : E x with
  | inl r => exact ⟨r, ⟨.single he⟩⟩
  | inr b =>
    obtain ⟨r, ⟨P⟩⟩ := hi b
    exact ⟨r, ⟨.cons he P⟩⟩

/-- Termination in both directions turns a finite routing network into an endpoint bijection. -/
def routingEquiv (E : (L ⊕ B) ≃ (R ⊕ B)) (μ ν : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
    (hν : ∀ b c, E.symm (Sum.inr b) = Sum.inr c → ν c < ν b) : L ≃ R where
  toFun l := (routing_terminal_exists E μ hμ (Sum.inl l)).choose
  invFun r := (routing_terminal_exists E.symm ν hν (Sum.inl r)).choose
  left_inv l := by
    have P := (routing_terminal_exists E μ hμ (Sum.inl l)).choose_spec.some
    have Q := (routing_terminal_exists E.symm ν hν
      (Sum.inl ((routing_terminal_exists E μ hμ (Sum.inl l)).choose))).choose_spec.some
    exact Q.terminal_unique P.reverse
  right_inv r := by
    have P := (routing_terminal_exists E.symm ν hν (Sum.inl r)).choose_spec.some
    have Q := (routing_terminal_exists E μ hμ
      (Sum.inl ((routing_terminal_exists E.symm ν hν (Sum.inl r)).choose))).choose_spec.some
    exact Q.terminal_unique P.reverse

/-- The selected endpoint bijection is represented by an actual route in the original network. -/
def routingEquivChain (E : (L ⊕ B) ≃ (R ⊕ B)) (μ ν : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
    (hν : ∀ b c, E.symm (Sum.inr b) = Sum.inr c → ν c < ν b) (l : L) :
    RoutingChain E (Sum.inl l) (Sum.inl (routingEquiv E μ ν hμ hν l)) :=
  (routing_terminal_exists E μ hμ (Sum.inl l)).choose_spec.some

variable [Fintype B]

/-- A strict rank increase on finitely many internal labels supplies both termination measures. -/
def routingEquivOfRank (E : (L ⊕ B) ≃ (R ⊕ B)) (ρ : B → ℕ)
    (hρ : ∀ b c, E (Sum.inr b) = Sum.inr c → ρ b < ρ c) : L ≃ R := by
  classical
  let M := Finset.univ.sup ρ
  apply routingEquiv E (fun b ↦ M - ρ b) ρ
  · intro b c he
    have hc : ρ c ≤ M := Finset.le_sup (f := ρ) (Finset.mem_univ c)
    have hb := hρ b c he
    exact Nat.sub_lt_sub_left (hb.trans_le hc) hb
  · exact fun b c he ↦ hρ c b (E.symm_apply_eq.mp he).symm

/-- The rank-based endpoint bijection follows the original routing edges. -/
def routingEquivOfRankChain (E : (L ⊕ B) ≃ (R ⊕ B)) (ρ : B → ℕ)
    (hρ : ∀ b c, E (Sum.inr b) = Sum.inr c → ρ b < ρ c) (l : L) :
    RoutingChain E (Sum.inl l) (Sum.inl (routingEquivOfRank E ρ hρ l)) := by
  unfold routingEquivOfRank
  exact routingEquivChain _ _ _ _ _ l

end Quiver.RepSpace.Spanning
