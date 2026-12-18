/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.CurveSections.SectionReduction
public import AFPublic.Shared.RingTheory.CurveSections.IdealIntersection
import Mathlib.Tactic.Abel

/-! # Specializing matching pairs of sections -/

public section

namespace Submodule.Reduces

variable {B K E F : Type} [CommRing B] [Field K] [AddCommGroup E] [Module B E]
  [AddCommGroup F] [Module K F] {p : B →+* K} {f : E → F}
  {I J W : Submodule B E} {P Q D : Submodule K F}

theorem sub (h : Reduces p f I P) {x y : E} (hx : x ∈ I) (hy : y ∈ I) :
    f (x - y) = f x - f y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← h.add _ (I.sub_mem hx hy) _ hy, sub_add_cancel]

/-- Every matching pair on the fiber lifts to a matching pair before reduction.
The two lifts differ by an element of the reduced kernel on the overlap, so
we can correct them on the two charts separately. -/
theorem intersection [Module.Projective B W] (hs : I ⊔ J = W)
    (hi : Reduces p f I P) (hj : Reduces p f J Q) (hw : Reduces p f W D) :
    Reduces p f (I ⊓ J) (P ⊓ Q) := by
  refine ⟨fun x hx y hy ↦ hi.add x hx.1 y hy.1, fun b x hx ↦ hi.smul b x hx.1,
    fun x hx ↦ ⟨hi.mem x hx.1, hj.mem x hx.2⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hfx⟩ := hi.onto z hz.1
    obtain ⟨y, hy, hfy⟩ := hj.onto z hz.2
    have hx' : x ∈ W := hs ▸ mem_sup_left hx
    have hy' : y ∈ W := hs ▸ mem_sup_right hy
    have hxy : x - y ∈ RingHom.ker p • W := by
      apply (hw.ker _ (W.sub_mem hx' hy')).mp
      rw [hw.sub hx' hy', hfx, hfy, sub_self]
    rw [← hs, Submodule.smul_sup] at hxy
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp hxy
    have ha' : a ∈ I := Submodule.smul_le_right ha
    have hb' : b ∈ J := Submodule.smul_le_right hb
    refine ⟨x - a, ⟨I.sub_mem hx ha', ?_⟩, ?_⟩
    · have he : x - a = y + b := by
        rw [show x = a + b + y from (eq_sub_iff_add_eq.mp hab).symm]
        abel
      rw [he]
      exact J.add_mem hy hb'
    · rw [hi.sub hx ha', hfx, (hi.ker _ ha').mpr ha, sub_zero]
  · intro x hx
    rw [← ideal_smul_intersection I J W hs, mem_inf, ← hi.ker x hx.1, ← hj.ker x hx.2,
      and_self]

end Submodule.Reduces
