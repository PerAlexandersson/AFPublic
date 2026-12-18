/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.FiniteRouting
import Mathlib.Tactic

/-!
# The edge partition of finite acyclic routing

## Main declarations

* `RoutingChain.nodup_starts`
* `routing_edge_covered`
* `routingPositionEquiv`
* `routingPositionEquivOfRank`

Worksheet A4, issue144-7597811277.md. Reference: Schofield--Van den Bergh,
arXiv:math/9907174v1, Section 2, the determinant-coefficient and path-composition steps.
The explicit identity and its indexing follow the supplied implementation blueprint.
-/

@[expose] public section

noncomputable section

namespace Quiver.RepSpace.Spanning

variable {L R B : Type*} {E : (L ⊕ B) ≃ (R ⊕ B)}

namespace RoutingChain

/-- List the starting incidence label of every edge, in route order. -/
def starts {x y} (P : RoutingChain E x y) : List (L ⊕ B) := by
  induction P with
  | @single x y h => exact [x]
  | @cons x b y h _ ih => exact x :: ih

/-- Every route contains its initial edge. -/
theorem initial_mem_starts {x y} (P : RoutingChain E x y) : x ∈ P.starts := by
  cases P <;> simp [starts]

/-- Every later edge has a route prefix from the original start to its internal label. -/
theorem prefix_of_mem_starts {x y z} (P : RoutingChain E x y) (hz : z ∈ P.starts) :
    z = x ∨ ∃ b, z = Sum.inr b ∧ Nonempty (RoutingChain E x (Sum.inr b)) := by
  induction P with
  | single h => exact Or.inl (List.mem_singleton.mp hz)
  | @cons x b y h tail ih =>
    rcases List.mem_cons.mp hz with he | ht
    · exact Or.inl he
    · rcases ih ht with he | ⟨c, hc, ⟨P⟩⟩
      · exact Or.inr ⟨b, he, ⟨.single h⟩⟩
      · exact Or.inr ⟨c, hc, ⟨.cons h P⟩⟩

/-- An external edge in a route is necessarily its initial edge. -/
theorem external_mem_starts {x y l} (P : RoutingChain E x y)
    (hl : Sum.inl l ∈ P.starts) : x = Sum.inl l := by
  rcases P.prefix_of_mem_starts hl with he | ⟨_, he, _⟩
  · exact he.symm
  · exact False.elim (Sum.inl_ne_inr he)

/-- An internal edge in an externally started route has an actual prefix ending at that label. -/
theorem internal_prefix_of_mem_starts {l y b} (P : RoutingChain E (Sum.inl l) y)
    (hb : Sum.inr b ∈ P.starts) : Nonempty (RoutingChain E (Sum.inl l) (Sum.inr b)) := by
  rcases P.prefix_of_mem_starts hb with he | ⟨c, he, hc⟩
  · exact False.elim (Sum.inr_ne_inl he)
  · obtain rfl := Sum.inr.inj he
    exact hc

/-- Two externally started routes sharing any edge have the same source leg. -/
theorem initial_unique_of_mem_starts {l l' y y' z} (P : RoutingChain E (Sum.inl l) y)
    (Q : RoutingChain E (Sum.inl l') y') (hP : z ∈ P.starts) (hQ : z ∈ Q.starts) : l = l' := by
  cases z with
  | inl c => exact Sum.inl.inj ((P.external_mem_starts hP).trans
      (Q.external_mem_starts hQ).symm)
  | inr b =>
    obtain ⟨P'⟩ := P.internal_prefix_of_mem_starts hP
    obtain ⟨Q'⟩ := Q.internal_prefix_of_mem_starts hQ
    exact P'.initial_unique Q'

/-- A terminal route is determined edge by edge by its initial label. -/
theorem starts_eq {x r r'} (P : RoutingChain E x (Sum.inl r))
    (Q : RoutingChain E x (Sum.inl r')) : P.starts = Q.starts := by
  have aux {x y} (P : RoutingChain E x y) : ∀ {r r'}, y = Sum.inl r →
      (Q : RoutingChain E x (Sum.inl r')) → P.starts = Q.starts := by
    induction P with
    | single h =>
      intro r r' hy Q
      cases Q with
      | single h' => rfl
      | cons h' _ => exact False.elim (Sum.inl_ne_inr (hy.symm.trans (h.symm.trans h')))
    | cons h _ ih =>
      intro r r' hy Q
      cases Q with
      | single h' => exact False.elim (Sum.inl_ne_inr (h'.symm.trans h))
      | @cons _ b' _ h' tail' =>
        obtain rfl := Sum.inr.inj (h.symm.trans h')
        exact congrArg (List.cons _) (ih hy tail')
  exact aux P rfl Q

/-- Appending at an internal label retains every edge of the second route. -/
theorem mem_starts_appendAt_right {x y} (P : RoutingChain E x y) :
    ∀ {b z} (hy : y = Sum.inr b) (Q : RoutingChain E (Sum.inr b) z) {w},
      w ∈ Q.starts → w ∈ (P.appendAt hy Q).starts := by
  induction P with
  | single h => intro b z hy Q w hw; exact List.mem_cons_of_mem _ hw
  | cons h _ ih => intro b z hy Q w hw; exact List.mem_cons_of_mem _ (ih hy Q hw)

/-- An internal route only visits labels with no larger decreasing measure. -/
theorem internal_measure_le (μ : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b) {b c y}
    (P : RoutingChain E (Sum.inr b) y) (hc : Sum.inr c ∈ P.starts) : μ c ≤ μ b := by
  have aux {x y} (P : RoutingChain E x y) :
      ∀ b c, x = Sum.inr b → Sum.inr c ∈ P.starts → μ c ≤ μ b := by
    induction P with
    | single h =>
      exact fun b c hx hc ↦ Sum.inr.inj ((List.mem_singleton.mp hc).trans hx) ▸ le_rfl
    | @cons x b y h tail ih =>
      intro b' c hx hc
      rcases List.mem_cons.mp hc with he | ht
      · exact Sum.inr.inj (he.trans hx) ▸ le_rfl
      · exact (ih b c rfl ht).trans (hμ b' b (hx ▸ h)).le
  exact aux P b c rfl hc

/-- Strict internal decrease excludes repeated edges within a route. -/
theorem nodup_starts (μ : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
    {x y} (P : RoutingChain E x y) : P.starts.Nodup := by
  induction P with
  | single h => exact List.nodup_singleton _
  | @cons x b y h tail ih =>
    refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, ih⟩
    cases x with
    | inl l => exact Sum.inr_ne_inl (tail.external_mem_starts hx)
    | inr c =>
      exact Nat.not_lt_of_ge (tail.internal_measure_le μ hμ hx) (hμ c b h)

end RoutingChain

/-- Every edge of a network terminating in both directions belongs to an external-source route. -/
theorem routing_edge_covered (E : (L ⊕ B) ≃ (R ⊕ B)) (μ ν : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
    (hν : ∀ b c, E.symm (Sum.inr b) = Sum.inr c → ν c < ν b) (x : L ⊕ B) :
    ∃ l, x ∈ (routingEquivChain E μ ν hμ hν l).starts := by
  cases x with
  | inl l => exact ⟨l, (routingEquivChain E μ ν hμ hν l).initial_mem_starts⟩
  | inr b =>
    obtain ⟨l, ⟨P⟩⟩ := routing_terminal_exists E.symm ν hν (Sum.inr b)
    obtain ⟨r, ⟨Q⟩⟩ := routing_terminal_exists E μ hμ (Sum.inr b)
    let T := P.reverse.appendAt rfl Q
    have hb : Sum.inr b ∈ T.starts :=
      P.reverse.mem_starts_appendAt_right rfl Q Q.initial_mem_starts
    exact ⟨l, (T.starts_eq (routingEquivChain E μ ν hμ hν l)) ▸ hb⟩

/-- Positions in the source-leg routes enumerate EVERY network edge exactly once. -/
def routingPositionEquiv (E : (L ⊕ B) ≃ (R ⊕ B)) (μ ν : B → ℕ)
    (hμ : ∀ b c, E (Sum.inr b) = Sum.inr c → μ c < μ b)
    (hν : ∀ b c, E.symm (Sum.inr b) = Sum.inr c → ν c < ν b) :
    (Σ l, Fin (routingEquivChain E μ ν hμ hν l).starts.length) ≃ (L ⊕ B) := by
  let F : (Σ l, Fin (routingEquivChain E μ ν hμ hν l).starts.length) → L ⊕ B :=
    fun p ↦ (routingEquivChain E μ ν hμ hν p.1).starts.get p.2
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨l, i⟩ ⟨l', j⟩ he
    have hm : (routingEquivChain E μ ν hμ hν l).starts.get i ∈
        (routingEquivChain E μ ν hμ hν l').starts := by
      change F ⟨l, i⟩ ∈ _
      rw [he]
      exact List.get_mem _ j
    have hl : l = l' := (routingEquivChain E μ ν hμ hν l).initial_unique_of_mem_starts
      (routingEquivChain E μ ν hμ hν l') (List.get_mem _ i) hm
    subst l'
    have hij := ((routingEquivChain E μ ν hμ hν l).nodup_starts μ hμ).get_inj_iff.mp he
    cases hij
    rfl
  · intro x
    obtain ⟨l, hl⟩ := routing_edge_covered E μ ν hμ hν x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hl
    exact ⟨⟨l, i⟩, hi⟩

/-- The strict-rank version also partitions all edges into their ordered route positions. -/
def routingPositionEquivOfRank [Fintype B] (E : (L ⊕ B) ≃ (R ⊕ B)) (ρ : B → ℕ)
    (hρ : ∀ b c, E (Sum.inr b) = Sum.inr c → ρ b < ρ c) :
    (Σ l, Fin (routingEquivOfRankChain E ρ hρ l).starts.length) ≃ (L ⊕ B) := by
  unfold routingEquivOfRankChain
  exact routingPositionEquiv _ _ _ _ _

end Quiver.RepSpace.Spanning
