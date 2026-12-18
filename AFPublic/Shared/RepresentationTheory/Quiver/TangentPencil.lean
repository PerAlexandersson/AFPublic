/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.TangentCount
public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedEvaluation
import AFPublic.Shared.RepresentationTheory.Quiver.VelocityLeibniz
import Mathlib.Tactic

/-! # Transversality at an obstructed Hom line -/

public section

namespace Quiver.RepSpace

open Module LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

local notation "P" => RepSpace k Q V × RepSpace k Q W
local notation "H" => VertexMaps k Q V W

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]
variable [Infinite k]

private theorem residual_detection (h : SubquotientNonneg A B)
    (he : pairEuler k V W = 0) (hc : pairCodim A B = 1)
    (ho : 0 < finrank k (extSpace A B)) (g : homSpace A B)
    (hz : ∀ p : P, markedDifferential g.val p ∈ range (homDifferential A B)) : g = 0 := by
  by_contra hn
  have ht := (jointImage_eq_top_iff g).mpr
    (finrank_zero_iff.mp (h.perpendicular_of_one he hc g hn).2)
  have hl : range (markedDifferential g.val) ≤ range (homDifferential A B) := by
    rintro _ ⟨p, rfl⟩
    exact hz p
  rw [jointImage, sup_eq_left.mpr hl] at ht
  exact ho.ne' (finrank_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr ht))

/-- If every variation fixing the marked map kills the variation of `x` modulo
the joint image, then `x` has zero kernel-to-cokernel block. -/
theorem vertexObstruction_eq_zero_of_stationary
    (h : SubquotientNonneg A B) (hz : pairEuler k V W + pairCodim A B ≤ 2)
    (f : homSpace A B) (hf : f ≠ 0) (ho : jointImage f ≠ ⊤)
    (x : H) (hx : homDifferential A B x ∈ range (markedDifferential f.val))
    (hs : ∀ p : markedPairs f.val, markedDifferential x p.val ∈ jointImage f) :
    vertexObstruction f.val x = 0 := by
  have hext : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2) := by
    exact Nat.pos_of_ne_zero fun he ↦ ho ((jointImage_eq_top_iff f).mpr (finrank_zero_iff.mp he))
  obtain ⟨he, _, _, hc⟩ := h.obstructed_count hz f hf hext
  have hg : vertexObstruction f.val x ∈ homSpace (residualPair f).1 (residualPair f).2 := by
    rwa [range_markedDifferential, mem_ker, markedObstruction_homDifferential] at hx
  let g : homSpace (residualPair f).1 (residualPair f).2 := ⟨_, hg⟩
  suffices g = 0 from congrArg Subtype.val this
  apply residual_detection (h.residual f) he hc hext
  intro p
  obtain ⟨u, rfl⟩ := markedPairs_kerCoker_surjective f.val p
  have hu := (mem_jointImage_iff f _).mp (hs u)
  rwa [markedObstruction_variation] at hu

/-- At each obstructed line in a Hom plane, there is a second morphism
and a pair variation killing the first modulo coboundaries but carrying
the second outside the joint image. This is the simple-root condition
for the determinant of evaluation at a variable Hom vector. -/
theorem exists_transverse_evaluation (h : SubquotientNonneg A B)
    (hz : pairEuler k V W + pairCodim A B ≤ 2)
    (hd : 2 ≤ finrank k (homSpace A B))
    (f : homSpace A B) (hf : f ≠ 0) (ho : jointImage f ≠ ⊤) :
    ∃ (g : homSpace A B) (r : P),
      markedDifferential f.val r ∈ range (homDifferential A B) ∧
      markedDifferential g.val r ∉ jointImage f := by
  by_contra! hbad
  have hzero (g : homSpace A B) : vertexObstruction f.val g.val = 0 := by
    apply vertexObstruction_eq_zero_of_stationary h hz f hf ho
    · rw [show homDifferential A B g.val = 0 from g.property]
      exact Submodule.zero_mem _
    intro p
    apply hbad
    rw [show markedDifferential f.val p.val = 0 from p.property]
    exact Submodule.zero_mem _
  have hall : markedPairs f.val ≤ pairVelocity A B := by
    apply markedPairs_le_velocity_of_eq f hzero
    have hu := h.residualEuler_nonneg f
    lia
  have hker (x : H) (hx : homDifferential A B x ∈ range (markedDifferential f.val)) :
      vertexObstruction f.val x = 0 := by
    apply vertexObstruction_eq_zero_of_stationary h hz f hf ho x hx
    intro p
    obtain ⟨r, hr⟩ := hx
    have hv := hall p.property
    rw [← markedVelocity_map_fst f.val] at hv
    obtain ⟨⟨q, g⟩, hg, he⟩ := hv
    change q = p.val at he
    subst q
    have hdg := velocity_equation f hg
    rw [show markedDifferential f.val p.val = 0 from p.property, zero_add] at hdg
    have hu := hbad ⟨g, hdg⟩ r ⟨x, hr.symm⟩
    have hh := velocity_relation f hg r x hr.symm
    exact (Submodule.sub_mem_iff_left _ hu).mp hh
  have hext : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2) := by
    exact Nat.pos_of_ne_zero fun he ↦ ho ((jointImage_eq_top_iff f).mpr (finrank_zero_iff.mp he))
  obtain ⟨_, hh, _, _⟩ := h.obstructed_count hz f hf hext
  have hpos : 0 < finrank k (homSpace (residualPair f).1 (residualPair f).2) := by lia
  obtain ⟨g, hg⟩ := finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨x, hx⟩ := vertexObstruction_surjective f.val g.val
  apply hg
  apply Subtype.ext
  rw [← hx]
  apply hker
  rw [range_markedDifferential, mem_ker, markedObstruction_homDifferential, hx]
  exact g.property

end Quiver.RepSpace
