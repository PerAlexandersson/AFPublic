/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualDominance
import Mathlib.Tactic

/-! # Target lifts at an obstructed Hom line -/

public section

namespace Quiver.RepSpace

open Module LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)] [Infinite k]

/-- At an obstructed Hom line, source dominance lets us lift a nonzero residual map
by varying the target alone. This is the stationary case of `local-lemma-2`. -/
theorem exists_obstructed_target_lift (h : SubquotientNonneg A B)
    (he : pairEuler k V W = 0) (hc : pairCodim A B ≤ 2)
    (hd : finrank k (homSpace A B) = 1)
    (hs : ∀ U : RepSpace k Q V, ∃ Y, (U, Y) ∈ pairVelocity A B)
    (f : homSpace A B) (hf : f ≠ 0)
    (hz : ∀ Y, markedDifferential f.val (0, Y) ∈ range (homDifferential A B)) :
    (∃ p : markedPairs f.val, p.val ∉ pairVelocity A B) ∧
      ∃ (Y : RepSpace k Q W) (x : VertexMaps k Q V W),
        markedDifferential f.val (0, Y) + homDifferential A B x = 0 ∧
          vertexObstruction f.val x ≠ 0 := by
  have hlift (U : RepSpace k Q V) : ∃ Z y, ((U, Z), y) ∈ markedVelocity A B f.val := by
    obtain ⟨Z, hZ⟩ := hs U
    rw [← markedVelocity_map_fst f.val] at hZ
    obtain ⟨⟨q, y⟩, hq, heq⟩ := hZ
    change q = (U, Z) at heq
    subst q
    exact ⟨Z, y, hq⟩
  have hl : range (markedDifferential f.val) ≤ range (homDifferential A B) := by
    rintro _ ⟨⟨U, Y⟩, rfl⟩
    obtain ⟨Z, y, hy⟩ := hlift U
    have hv : markedDifferential f.val (U, Z) ∈ range (homDifferential A B) := by
      exact ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left
        (velocity_equation f hy)).symm⟩
    rw [show (U, Y) = (U, Z) + (0, Y - Z) by
      rw [Prod.mk_add_mk, add_zero, add_comm Z, sub_add_cancel], map_add]
    exact Submodule.add_mem _ hv (hz (Y - Z))
  have hj : jointImage f ≠ ⊤ := by
    rw [jointImage, sup_eq_left.mpr hl]
    intro ht
    have hzero : finrank k (extSpace A B) = 0 :=
      finrank_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr ht)
    have hr := finrank_homSpace_sub_finrank_extSpace A B
    change _ - _ = pairEuler k V W at hr
    lia
  have ho : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2) := by
    apply Nat.pos_of_ne_zero
    exact fun hzero ↦ hj ((jointImage_eq_top_iff f).mpr (finrank_zero_iff.mp hzero))
  refine ⟨exists_stationary_nonvelocity h hd f hf ho, ?_⟩
  have hh : pairEuler k V W + pairCodim A B ≤ 2 := by
    rw [he, zero_add]
    exact_mod_cast hc
  obtain ⟨_, hgdim, _, _⟩ := h.obstructed_count hh f hf ho
  obtain ⟨g, hg, _⟩ := finrank_eq_one_iff'.mp hgdim
  obtain ⟨x, hx⟩ := vertexObstruction_surjective f.val g.val
  have hxrange : homDifferential A B x ∈ range (markedDifferential f.val) := by
    rw [range_markedDifferential, mem_ker, markedObstruction_homDifferential, hx]
    exact g.property
  obtain ⟨⟨U, Y⟩, hUY⟩ := hxrange
  obtain ⟨Z, y, hy⟩ := hlift U
  refine ⟨Y - Z, -x - y, ?_, ?_⟩
  · rw [show (0, Y - Z) = (U, Y) - (U, Z) by rw [Prod.mk_sub_mk, sub_self],
      map_sub, hUY, map_sub, map_neg]
    calc
      _ = -(markedDifferential f.val (U, Z) + homDifferential A B y) := by abel
      _ = 0 := by rw [velocity_equation f hy, neg_zero]
  · rw [map_sub, map_neg, hx, velocity_rank f.val hy, sub_zero]
    exact neg_ne_zero.mpr (fun hzero ↦ hg (Subtype.ext hzero))

end Quiver.RepSpace
