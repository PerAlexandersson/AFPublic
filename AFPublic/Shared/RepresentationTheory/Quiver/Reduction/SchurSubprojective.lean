/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.HereditaryMorphismLifting
import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.ExceptionalSchurStability
public import AFPublic.Shared.RepresentationTheory.Quiver.Reduction.PerpendicularGenerator
import Mathlib.Tactic

/-!
# A Schur object mapping to a vertex projective is projective

## Main declarations

* `schur_retract_of_nonzero_map_to_vertexProjective`: an actual retract of the image.
* `ext_subsingleton_of_schur_map_to_vertexProjective`: actual Ext vanishes for every target.

Source: companion revision 6b849680, `models-proposition-1`, perpendicular-category paragraph;
DW Theorems 2.28 and 2.39. The image is a subprojective by heredity, so its epimorphism splits.
The one-dimensional endomorphism space turns this split image into the whole Schur object.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Quiver.RepSpace.Reduction

variable {k Q : Type} [Field k] [Quiver.{0} Q]
variable {e : Q → ℕ} (E : CoordRep k Q e)

/-- A nonzero map to a vertex projective gives an actual retract of its image. -/
theorem schur_retract_of_nonzero_map_to_vertexProjective (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (v : Q)
    (f : homSpace E (vertexProjective (k := k) v)) (hf : f ≠ 0) :
    ∃ p : homSpace (Subrep.range f).restrict E,
      ∀ i x, p.val i ((homRangeFactor f).val i x) = x := by
  let R := Subrep.range f
  let q := homRangeFactor f
  have hq : ∀ i, Function.Surjective (q.val i) := by
    intro i y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  have hExt : Subsingleton (extSpace R.restrict (Subrep.ker q).restrict) :=
    subsingleton_extSpace_restrict (vertexProjective_ext_subsingleton v _) R
  let idR : homSpace R.restrict R.restrict :=
    ⟨fun _ ↦ LinearMap.id, by rw [mem_homSpace]; intros; simp⟩
  obtain ⟨s, hs⟩ := homComp_surjective_of_kernel_ext E R.restrict R.restrict q hq hExt idR
  have hsq : homComp s q ≠ 0 := by
    intro hz
    apply hf
    apply Subtype.ext
    funext i
    refine LinearMap.ext fun x ↦ ?_
    have hsx := congrArg (fun t ↦ t.val i (q.val i x)) hs
    have hzx := congrArg (fun t ↦ t.val i x) hz
    change q.val i (s.val i (q.val i x)) = q.val i x at hsx
    change s.val i (q.val i x) = 0 at hzx
    rw [hzx, map_zero] at hsx
    exact congrArg Subtype.val hsx.symm
  have hscalar := (finrank_eq_one_iff_of_ne_zero' (homSpaceId E)
    (homSpaceId_ne_zero_of_dimension_ne_zero E he)).mp hEnd
  obtain ⟨c, hc⟩ := hscalar (homComp s q)
  have hc0 : c ≠ 0 := by
    intro hz
    apply hsq
    rw [← hc, hz, zero_smul]
  refine ⟨c⁻¹ • s, ?_⟩
  intro i x
  have hx := congrArg (fun t ↦ t.val i x) hc
  change c • x = s.val i (q.val i x) at hx
  change c⁻¹ • s.val i (q.val i x) = x
  rw [← hx, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The Schur source of a nonzero map to a vertex projective has no first extensions.
Neither rigidity of the source nor finiteness of the path sets is needed. -/
theorem ext_subsingleton_of_schur_map_to_vertexProjective (he : e ≠ 0)
    (hEnd : Module.finrank k (homSpace E E) = 1) (v : Q)
    (f : homSpace E (vertexProjective (k := k) v)) (hf : f ≠ 0)
    {W : Q → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (B : RepSpace k Q W) : Subsingleton (extSpace E B) := by
  obtain ⟨p, hp⟩ := schur_retract_of_nonzero_map_to_vertexProjective E he hEnd v f hf
  exact ext_subsingleton_of_vertex_retract E (Subrep.range f).restrict B
    (homRangeFactor f) p hp
      (subsingleton_extSpace_restrict (vertexProjective_ext_subsingleton v B) (Subrep.range f))

end Quiver.RepSpace.Reduction
