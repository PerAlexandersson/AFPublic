/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Operations

import AFPublic.Shared.LinearAlgebra.ProjectiveIntersection

/-! # Ideal multiplication and intersections with projective sum -/

public section

namespace Submodule

/-- Ideal multiplication commutes with the intersection of submodules whose sum is
projective. -/
theorem ideal_smul_intersection {B E : Type} [CommRing B] [AddCommGroup E] [Module B E]
    (I J W : Submodule B E) [Module.Projective B W] (hs : I ⊔ J = W) (m : Ideal B) :
    m • I ⊓ m • J = m • (I ⊓ J) := by
  obtain ⟨a, b, he⟩ := split_intersection I J W hs
  have scaled {Q : Submodule B E} (p : Q →ₗ[B] ↥(I ⊓ J))
      (z : Q) (hz : (z : E) ∈ m • Q) : p z ∈ m • (⊤ : Submodule B ↥(I ⊓ J)) := by
    have h := mem_map_of_mem (f := p) ((mem_smul_top_iff m Q z).mpr hz)
    rw [map_smul''] at h
    exact smul_mono_right m (show (⊤ : Submodule B Q).map p ≤ ⊤ from le_top) h
  refine le_antisymm ?_ (le_inf (smul_mono_right m inf_le_left) (smul_mono_right m inf_le_right))
  intro x hx
  let z : ↥(I ⊓ J) := ⟨x, smul_le_right hx.1, smul_le_right hx.2⟩
  apply (mem_smul_top_iff m _ z).mp
  rw [← he z]
  exact Submodule.add_mem _ (scaled a _ hx.1) (scaled b _ hx.2)

end Submodule
