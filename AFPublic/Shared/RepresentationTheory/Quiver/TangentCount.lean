/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.MarkedVelocity
public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualEuler
import AFPublic.Shared.RepresentationTheory.Quiver.MaximalHomRank
import Mathlib.Tactic

/-! # A differential version of the two incidence counts -/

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

/-- Count also the directions that preserve the morphism itself.
This stronger form detects equality in the codimension estimate. -/
theorem hom_tangent_bound_at (f : homSpace A B)
    (hf : ∀ g : homSpace A B, vertexObstruction f.val g.val = 0) :
    (finrank k (homSpace A B) : ℤ) + residualEuler f.val ≤ pairEuler k V W +
      finrank k (P ⧸ (pairVelocity A B ⊔ markedPairs f.val)) := by
  let L := (markedDifferential f.val).coprod (homDifferential A B)
  let S : Submodule k (P × H) :=
    ((pairVelocity A B ⊔ markedPairs f.val).prod (ker (vertexObstruction f.val))) ⊓ ker L
  have hr (p : P) (g : H) (h : (p, g) ∈ S) : vertexObstruction f.val g = 0 := h.1.2
  have ht (p : P) (h : (p, 0) ∈ S) :
      ∃ hp : p ∈ markedPairs f.val, kerCoker f.val ⟨p, hp⟩ ∈ (⊤ : Submodule k _) := by
    have hz : L (p, 0) = 0 := h.2
    rw [show L (p, 0) = markedDifferential f.val p by simp [L]] at hz
    exact ⟨hz, Submodule.mem_top⟩
  have h := marked_variation_count f.val S ⊤ hr ht
  have hu : S.map (LinearMap.fst k P H) = pairVelocity A B ⊔ markedPairs f.val := by
    apply le_antisymm
    · rintro _ ⟨⟨p, g⟩, hp, rfl⟩
      exact hp.1.1
    apply sup_le
    · intro p hp
      have h' := hp
      rw [← markedVelocity_map_fst f.val] at h'
      obtain ⟨⟨q, g⟩, hg, rfl⟩ := h'
      exact ⟨(q, g), ⟨⟨Submodule.mem_sup_left hp, velocity_rank f.val hg⟩,
        velocity_equation f hg⟩, rfl⟩
    intro p hp
    have hz : markedDifferential f.val p = 0 := hp
    exact ⟨(p, 0), ⟨⟨Submodule.mem_sup_right hp, Submodule.zero_mem _⟩, by
      change L (p, 0) = 0
      simp [L, hz]⟩, rfl⟩
  have hv : homSpace A B ≤ S.comap (LinearMap.inr k P H) := by
    intro g hg
    have hz := hf ⟨g, hg⟩
    have h₀ : homDifferential A B g = 0 := hg
    refine ⟨⟨Submodule.zero_mem _, hz⟩, ?_⟩
    change L (0, g) = 0
    simp [L, h₀]
  rw [hu] at h
  have he := Submodule.finrank_mono hv
  lia

theorem markedPairs_le_velocity_of_eq (f : homSpace A B)
    (hf : ∀ g : homSpace A B, vertexObstruction f.val g.val = 0)
    (he : pairEuler k V W + pairCodim A B ≤
      (finrank k (homSpace A B) : ℤ) + residualEuler f.val) :
    markedPairs f.val ≤ pairVelocity A B := by
  have hh := he.trans (hom_tangent_bound_at f hf)
  apply sup_eq_left.mp
  symm
  apply Submodule.eq_of_le_of_finrank_le le_sup_left
  have h₁ := (pairVelocity A B ⊔ markedPairs f.val).finrank_quotient_add_finrank
  have h₂ := (pairVelocity A B).finrank_quotient_add_finrank
  unfold pairCodim at hh
  lia

variable [Infinite k]

/-- At simultaneous maximum vertex rank every Hom direction is vertical
in the linearized incidence with fixed ranks. -/
theorem exists_hom_tangent_bound (A : RepSpace k Q V) (B : RepSpace k Q W) :
    ∃ f : homSpace A B, (finrank k (homSpace A B) : ℤ) + residualEuler f.val ≤
      pairEuler k V W + pairCodim A B := by
  obtain ⟨f, hf⟩ := exists_hom_ker_le_range A B
  have hh := hom_tangent_bound_at f (fun g ↦ (vertexObstruction_eq_zero_iff _ _).mpr (hf g))
  have h₁ := (pairVelocity A B ⊔ markedPairs f.val).finrank_quotient_add_finrank
  have h₂ := (pairVelocity A B).finrank_quotient_add_finrank
  have h₃ := Submodule.finrank_mono (show pairVelocity A B ≤
    pairVelocity A B ⊔ markedPairs f.val from le_sup_left)
  refine ⟨f, ?_⟩
  unfold pairCodim
  lia

/-- A nonzero marked morphism followed by a general residual morphism.
The intermediate Euler form cancels, leaving the last one. -/
theorem exists_two_step_tangent_bound (f : homSpace A B) (hf : f ≠ 0) :
    ∃ g : homSpace (residualPair f).1 (residualPair f).2,
      1 + (finrank k (homSpace (residualPair f).1 (residualPair f).2) : ℤ) +
        residualEuler g.val ≤ pairEuler k V W + pairCodim A B := by
  obtain ⟨g, hg⟩ := exists_hom_tangent_bound (residualPair f).1 (residualPair f).2
  refine ⟨g, le_trans ?_ (pairCodim_residual f hf)⟩
  rw [add_assoc, add_assoc]
  exact add_le_add_right hg _

/-- The nonnegative Euler inequalities bound Ext by the codimension of the
available pair variations. In the balanced case this bounds Hom as well. -/
theorem SubquotientNonneg.ext_le_codim (h : SubquotientNonneg A B) :
    finrank k (extSpace A B) ≤ pairCodim A B := by
  obtain ⟨f, hf⟩ := exists_hom_tangent_bound A B
  have he := finrank_homSpace_sub_finrank_extSpace A B
  change _ - _ = pairEuler k V W at he
  have hr := h.residualEuler_nonneg f
  lia

private theorem count_one {e : ℤ} {c x y : ℕ} (h : 1 + e + c ≤ 2) (he : 0 ≤ e)
    (hx : x ≤ c) (hx' : 0 < x) (hy : (y : ℤ) - x = e) :
    e = 0 ∧ y = 1 ∧ x = 1 ∧ c = 1 := by lia

private theorem count_zero {e : ℤ} {c x y : ℕ} (h : 1 + e + c ≤ 0 + 1) (he : 0 ≤ e)
    (hx : x ≤ c) (hy : (y : ℤ) - x = e) : y = 0 ∧ x = 0 := by lia

/-- At a point of codimension at most two, a nonzero morphism with
obstructed residual pair leaves exactly a Hom line and an Ext line.
The residual pair itself has codimension one. -/
theorem SubquotientNonneg.obstructed_count (h : SubquotientNonneg A B)
    (hz : pairEuler k V W + pairCodim A B ≤ 2)
    (f : homSpace A B) (hf : f ≠ 0)
    (ho : 0 < finrank k (extSpace (residualPair f).1 (residualPair f).2)) :
    residualEuler f.val = 0 ∧
    finrank k (homSpace (residualPair f).1 (residualPair f).2) = 1 ∧
    finrank k (extSpace (residualPair f).1 (residualPair f).2) = 1 ∧
    pairCodim (residualPair f).1 (residualPair f).2 = 1 := by
  have h₁ := (pairCodim_residual f hf).trans hz
  have h₂ := h.residualEuler_nonneg f
  have h₃ := (h.residual f).ext_le_codim
  have he := finrank_homSpace_sub_finrank_extSpace (residualPair f).1 (residualPair f).2
  change _ - _ = residualEuler f.val at he
  exact count_one h₁ h₂ h₃ ho he

/-- On the resulting codimension-one locus, every nonzero morphism
has perpendicular kernel and cokernel. -/
theorem SubquotientNonneg.perpendicular_of_one (h : SubquotientNonneg A B)
    (he : pairEuler k V W = 0) (hc : pairCodim A B = 1)
    (g : homSpace A B) (hg : g ≠ 0) :
    finrank k (homSpace (residualPair g).1 (residualPair g).2) = 0 ∧
    finrank k (extSpace (residualPair g).1 (residualPair g).2) = 0 := by
  have hh := pairCodim_residual g hg
  have h₄ := h.residualEuler_nonneg g
  have h₅ := (h.residual g).ext_le_codim
  have h₆ := finrank_homSpace_sub_finrank_extSpace (residualPair g).1 (residualPair g).2
  change _ - _ = residualEuler g.val at h₆
  rw [he, hc, Nat.cast_one] at hh
  exact count_zero hh h₄ h₅ h₆

end Quiver.RepSpace
