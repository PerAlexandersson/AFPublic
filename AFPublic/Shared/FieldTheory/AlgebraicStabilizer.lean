/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.FieldTheory.EmbeddingPerm
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.RingTheory.Algebraic.Basic

/-! # Stabilizers of algebraic elements over an embedded subfield -/

public section

namespace IsGalois

variable {F L N : Type} [Field F] [Field L] [Field N] [Algebra F L] [Algebra F N]

/-- Automorphisms fixing every element algebraic over the embedded subfield `B`. -/
@[expose] def algebraicStabilizer (B : Subfield L) (x : L →ₐ[F] N) : Subgroup Gal(N/F) :=
  fixingSubgroup Gal(N/F) {z : N | IsAlgebraic (B.map x.toRingHom) z}

theorem mem_algebraicStabilizer (B : Subfield L) (x : L →ₐ[F] N) (g : Gal(N/F)) :
    g ∈ algebraicStabilizer B x ↔ ∀ z : N, IsAlgebraic (B.map x.toRingHom) z → g z = z :=
  mem_fixingSubgroup_iff _

/-- Moving an embedding by an automorphism conjugates its algebraic stabilizer. -/
theorem algebraicStabilizer_conj (B : Subfield L) (g : Gal(N/F)) (x : L →ₐ[F] N)
    (u : Gal(N/F)) (hu : u ∈ algebraicStabilizer B x) :
    g * u * g⁻¹ ∈ algebraicStabilizer B (embeddingPerm F L N g x) := by
  apply (mem_algebraicStabilizer _ _ _).mpr
  intro z hz
  let x' := embeddingPerm F L N g x
  let A := B.map x.toRingHom
  let A' := B.map x'.toRingHom
  let e : A' →+* A := ((g⁻¹).toRingHom.comp A'.subtype).codRestrict A (by
    intro a
    obtain ⟨b, hb, he⟩ := Subfield.mem_map.mp a.property
    refine Subfield.mem_map.mpr ⟨b, hb, ?_⟩
    change g (x b) = (a : N) at he
    change x b = g.symm (a : N)
    rw [← he, AlgEquiv.symm_apply_apply])
  have hcomp : (algebraMap A N).comp e = (g⁻¹).toRingHom.comp (algebraMap A' N) :=
    RingHom.ext fun _ ↦ rfl
  have hz' : IsAlgebraic A' z := hz
  have ha : IsAlgebraic A ((g⁻¹) z) :=
    hz'.ringHom_of_comp_eq e (g⁻¹).toRingHom e.injective hcomp
  have hfix := (mem_algebraicStabilizer B x u).mp hu _ ha
  change g (u ((g⁻¹) z)) = z
  rw [hfix]
  exact g.apply_symm_apply z

end IsGalois
