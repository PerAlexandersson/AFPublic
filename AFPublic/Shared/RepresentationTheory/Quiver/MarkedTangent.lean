/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.ResidualDifferential
import AFPublic.Shared.LinearAlgebra.ProjectedKernel
import Mathlib.Tactic

/-!
# Counting variations at a marked morphism

In the two-step count of `local-lemma-2` we measure the codimension of the
available first-order variations. A variation of the marked map must
carry its kernel into its range. Keeping the map fixed leaves independent
parameters for the two residual representations.
-/

public section

noncomputable section

namespace Quiver.RepSpace

open Module LinearMap

variable {k Q : Type} [Field k] [Quiver.{0} Q] {V W : Q → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {A : RepSpace k Q V} {B : RepSpace k Q W}

local notation "P" => RepSpace k Q V × RepSpace k Q W
local notation "H" => VertexMaps k Q V W

/-- The two representations induced on the kernel and cokernel of a morphism. -/
abbrev residualPair (f : homSpace A B) := kerCoker f.val (markedOfHom f)

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
  [∀ i, FiniteDimensional k (V i)] [∀ i, FiniteDimensional k (W i)]

/-- Euler pairing of the dimensions of the two vertex families. -/
abbrev pairEuler (k : Type) [Field k] {Q : Type} [Quiver.{0} Q]
    [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)] (V W : Q → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] : ℤ :=
  eulerForm Q (fun i ↦ (finrank k (V i) : ℤ)) (fun i ↦ (finrank k (W i) : ℤ))

/-- The residual Euler pairing at a fixed vertex rank. -/
abbrev residualEuler (f : H) : ℤ :=
  pairEuler k (fun i ↦ LinearMap.ker (f i)) (fun i ↦ W i ⧸ LinearMap.range (f i))

/-- Count a subspace of variations of the pair and the distinguished map.
For variations fixing the map, the allowed residual variations lie in `T`. -/
theorem marked_variation_count (f : H) (S : Submodule k (P × H))
    (T : Submodule k (RepSpace k Q (fun i ↦ LinearMap.ker (f i)) ×
      RepSpace k Q (fun i ↦ W i ⧸ LinearMap.range (f i))))
    (hr : ∀ p g, (p, g) ∈ S → vertexObstruction f g = 0)
    (ht : ∀ p, (p, 0) ∈ S → ∃ h : p ∈ markedPairs f, kerCoker f ⟨p, h⟩ ∈ T) :
    (finrank k (S.comap (LinearMap.inr k P H)) : ℤ) + residualEuler f +
      finrank k (_ ⧸ T) ≤ pairEuler k V W + finrank k (P ⧸ S.map (LinearMap.fst k P H)) := by
  let R := kerCoker f
  have hu : S.map (LinearMap.snd k P H) ≤ LinearMap.ker (vertexObstruction f) := by
    rintro _ ⟨⟨p, g⟩, h, rfl⟩
    exact hr p g h
  have hw : S.comap (LinearMap.inl k P H) ≤ (T.comap R).map (markedPairs f).subtype := by
    intro p hp
    obtain ⟨h, he⟩ := ht p hp
    exact ⟨⟨p, h⟩, he, rfl⟩
  have hw' := Submodule.finrank_mono hw
  rw [Submodule.finrank_map_subtype_eq] at hw'
  have hu' := Submodule.finrank_mono hu
  have hm := Submodule.finrank_comap_add_of_surjective R (markedPairs_kerCoker_surjective f) T
  have hd := (markedDifferential f).finrank_range_add_finrank_ker
  have ho := (markedObstruction f).finrank_range_add_finrank_ker
  have hv := (vertexObstruction f).finrank_range_add_finrank_ker
  rw [range_markedDifferential] at hd
  rw [LinearMap.range_eq_top.mpr (markedObstruction_surjective f), finrank_top] at ho
  rw [LinearMap.range_eq_top.mpr (vertexObstruction_surjective f), finrank_top] at hv
  have h₁ := S.finrank_proj_add_finrank_vertical
  have h₂ := S.finrank_proj_add_finrank_horizontal
  have h₃ := T.finrank_quotient_add_finrank
  have h₄ := (S.map (LinearMap.fst k P H)).finrank_quotient_add_finrank
  unfold residualEuler pairEuler
  rw [eulerForm_eq_finrank_vertexMaps_sub_finrank_arrowMaps,
    eulerForm_eq_finrank_vertexMaps_sub_finrank_arrowMaps]
  unfold markedPairs at hm
  linarith! only [hu', hw', hm, hd, ho, hv, h₁, h₂, h₃, h₄]

end Quiver.RepSpace
