/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.GenericChartBlocks
import AFPublic.Shared.RepresentationTheory.Quiver.Schofield.ChartResidual
public import AFPublic.Shared.RepresentationTheory.Quiver.GenericHomExt
public import AFPublic.Shared.RingTheory.MvPolynomial.Generically
import Mathlib.Tactic

/-!
# Separating pairs of representations

We track a vector space in which a nonzero pairing certifies vanishing Hom.
The vectors attached to one representation can depend on choices of lifts
through several extension charts.
-/

public section

namespace Quiver.RepSpace

open MvPolynomial Module

variable {k Q : Type} [Field k] [Quiver.{0} Q] {a b c s t : Q → ℕ}
  {E : Type} [AddCommGroup E] [Module k E]

/-- A nonzero pairing implies vanishing Hom, and occurs for a general pair. -/
structure Separation (k : Type) [Field k] (s t : Q → ℕ)
    (E : Type) [AddCommGroup E] [Module k E] where
  left : (RepVar s → k) → Set E
  right : (RepVar t → k) → Set (E →ₗ[k] k)
  general : Generically k fun x : RepVar s → k ↦ Generically k fun y : RepVar t → k ↦
    ∃ u ∈ left x, ∃ v ∈ right y, v u ≠ 0
  sound : ∀ x y, ∀ u ∈ left x, ∀ v ∈ right y, v u ≠ 0 →
    homSpace ((arrowCoords s s k).symm x) ((arrowCoords t t k).symm y) = ⊥

theorem Separation.pos [Infinite k] [FiniteDimensional k E] (S : Separation k s t E) :
    0 < finrank k E := by
  obtain ⟨_, hx⟩ := S.general.exists_point
  obtain ⟨_, u, _, v, _, hv⟩ := hx.exists_point
  have hu : u ≠ 0 := fun h ↦ hv (by rw [h, map_zero])
  let : Nontrivial E := ⟨u, 0, hu⟩
  exact finrank_pos

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] [CharZero k] [IsAlgClosed k]

/-- Passing to the kernel and cokernel of a nonzero common image costs at least
one dimension. Fix the middle representation on the left chart. One nonzero
functional from the matching right chart kills every vector on this slice. -/
theorem Separation.descend (S : Separation k (a + b) (b + c) E) (hb : b ≠ 0)
    (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
    (hs : eulerForm Q (fun i ↦ ((a + b) i : ℤ)) (fun i ↦ ((b + c) i : ℤ)) = 0)
    (hr : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (c i : ℤ)) = 0) :
    ∃ v : E →ₗ[k] k, v ≠ 0 ∧ Nonempty (Separation k a c (LinearMap.ker v)) := by
  obtain ⟨_, hx₀⟩ := S.general.exists_point
  obtain ⟨m, hm, hm'⟩ := ((generically_chart_blocks hab S.general).and
    (generically_chart_blocks_left hbc hx₀)).exists_point
  obtain ⟨_, y₀, hy₀, _, u₀, _, v, hv, hne⟩ := hm'.exists_point
  refine ⟨v, fun h ↦ hne (by rw [h]; rfl), ?_⟩
  let L (w : RepVar a → k) : Set (LinearMap.ker v) :=
    {u | ∃ x : ChartVar a b → k, (∀ t, x (.inr (.inl t)) = w t) ∧
      (∀ t, x (.inr (.inr (.inl t))) = m t) ∧ u.val ∈ S.left (chartMap x)}
  let R (z : RepVar c → k) : Set (LinearMap.ker v →ₗ[k] k) :=
    {g | ∃ y : ChartVar b c → k, (∀ t, y (.inr (.inr (.inl t))) = z t) ∧
      ∃ f ∈ S.right (chartMap y), g = f.comp (LinearMap.ker v).subtype}
  refine ⟨L, R, ?_, ?_⟩
  · apply hm.mono
    intro w hw
    obtain ⟨x, hx, hxm, hgood⟩ := hw
    apply (generically_chart_blocks hbc hgood).mono
    intro z hz
    obtain ⟨_, y, _, hy, u, hu, f, hf, hfu⟩ := hz.exists_point
    have hu' : u ∈ LinearMap.ker v := by
      rw [LinearMap.mem_ker]
      by_contra hn
      exact hom_ne_bot_of_shared_chart hb x y₀ (fun t ↦ (hxm t).trans (hy₀ t).symm)
        (S.sound _ _ _ hu _ hv hn)
    exact ⟨⟨u, hu'⟩, ⟨x, hx, hxm, hu⟩, _, ⟨y, hy, f, hf, rfl⟩, hfu⟩
  · rintro w z u ⟨x, hx, _, hu⟩ _ ⟨y, hy, f, hf, rfl⟩ h
    rw [← funext hx, ← funext hy]
    exact residual_hom_eq_bot_of_charts hs hr x y (S.sound _ _ _ hu _ hf h)

/-- A sequence of balanced common-image reductions, indexed by both endpoint
pairs and the number of steps. -/
inductive ResidualChain (k : Type) [Field k] {Q : Type} [Quiver.{0} Q] [Fintype Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (u w : Q → ℕ) : (Q → ℕ) → (Q → ℕ) → ℕ → Prop
  | nil : ResidualChain k u w u w 0
  | cons {a b c : Q → ℕ} {n : ℕ} (hb : b ≠ 0)
      (hab : genericExt a b k = 0) (hbc : genericExt b c k = 0)
      (hs : eulerForm Q (fun i ↦ ((a + b) i : ℤ)) (fun i ↦ ((b + c) i : ℤ)) = 0)
      (hr : eulerForm Q (fun i ↦ (a i : ℤ)) (fun i ↦ (c i : ℤ)) = 0)
      (tail : ResidualChain k u w a c n) : ResidualChain k u w (a + b) (b + c) (n + 1)

omit [CharZero k] [IsAlgClosed k] in
/-- Concatenate sequences at their common endpoint. -/
theorem ResidualChain.append {u w u' w' : Q → ℕ} {n m : ℕ}
    (H : ResidualChain k u w s t n) (T : ResidualChain k u' w' u w m) :
    ResidualChain k u' w' s t (n + m) := by
  induction H with
  | nil => simpa only [zero_add] using T
  | cons hb hab hbc hs hr _ ih =>
    rw [Nat.succ_add]
    exact .cons hb hab hbc hs hr ih

/-- After a sequence of reductions, the end pair retains a separating space.
The initial dimension pays for both its dimension and the length. -/
theorem ResidualChain.exists_separation {u w : Q → ℕ} {n : ℕ} [FiniteDimensional k E]
    (H : ResidualChain k u w s t n) (S : Separation k s t E) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module k F) (_ : FiniteDimensional k F),
      Nonempty (Separation k u w F) ∧ n + finrank k F ≤ finrank k E := by
  induction H generalizing E with
  | nil => exact ⟨E, inferInstance, inferInstance, inferInstance, ⟨S⟩, by simp⟩
  | cons hb hab hbc hs hr _ ih =>
    obtain ⟨v, hv, ⟨T⟩⟩ := S.descend hb hab hbc hs hr
    obtain ⟨F, hF, hM, hD, hS, h⟩ := ih T
    have := Submodule.finrank_lt
      (show LinearMap.ker v ≠ ⊤ from mt LinearMap.ker_eq_top.mp hv)
    exact ⟨F, hF, hM, hD, hS, by lia⟩

/-- No sequence of balanced common images has length reaching the dimension
of a separating pairing. -/
theorem ResidualChain.length_lt {u w : Q → ℕ} {n : ℕ} [FiniteDimensional k E]
    (H : ResidualChain k u w s t n) (S : Separation k s t E) : n < finrank k E := by
  obtain ⟨F, _, _, _, ⟨T⟩, h⟩ := H.exists_separation S
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right T.pos) h

end Quiver.RepSpace
