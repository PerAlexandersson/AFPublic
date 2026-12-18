/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import AFPublic.Shared.RingTheory.CurveSections.SectionReduction

import Mathlib.Tactic.Choose

/-! # Reduction of bases of section modules -/

public section

namespace Submodule

/-- A finite basis of a section module specializes to a basis of its reduction. -/
theorem Reduces.basis {B K E F : Type} [CommRing B] [Field K] [AddCommGroup E] [Module B E]
    [AddCommGroup F] [Module K F] {p : B →+* K} {f : E → F} {I : Submodule B E}
    {P : Submodule K F} (h : Reduces p f I P) (hp : Function.Surjective p)
    {n : ℕ} (b : Module.Basis (Fin n) B I) :
    ∃ c : Module.Basis (Fin n) K P, ∀ i, (c i : F) = f (b i) := by
  let q : I →ₛₗ[p] P :=
    { toFun := fun x ↦ ⟨f x, h.mem x x.property⟩
      map_add' := fun x y ↦ Subtype.ext (h.add x x.property y y.property)
      map_smul' := fun a x ↦ Subtype.ext (h.smul a x x.property) }
  let v (i : Fin n) : P := q (b i)
  have hi : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun w hw i ↦ by
    choose d hd using fun j : Fin n ↦ hp (w j)
    let x := b.equivFun.symm d
    have hx : q x = 0 := by
      change q (b.equivFun.symm d) = 0
      rw [b.equivFun_symm_apply, map_sum]
      simpa only [LinearMap.map_smulₛₗ, hd] using hw
    have hk : x ∈ RingHom.ker p • (⊤ : Submodule B I) :=
      (mem_smul_top_iff (RingHom.ker p) I x).mpr
        ((h.ker x x.property).mp (congrArg Subtype.val hx))
    have hc := mem_map_of_mem (f := b.coord i) hk
    rw [map_smul'', map_top] at hc
    have hc' : b.coord i x ∈ RingHom.ker p :=
      Ideal.mul_le_left (show b.coord i x ∈
        RingHom.ker p * (LinearMap.range (b.coord i) : Ideal B) from hc)
    have he : b.coord i x = d i := congrFun (b.equivFun.apply_symm_apply d) i
    rw [he] at hc'
    exact (hd i).symm.trans (RingHom.mem_ker.mp hc')
  have hspan : (⊤ : Submodule K P) ≤ span K (Set.range v) := by
    intro z _
    obtain ⟨x, hx, he⟩ := h.onto z z.property
    let a : I := ⟨x, hx⟩
    have hqa : q a = z := Subtype.ext he
    rw [← hqa, ← b.sum_repr a, map_sum]
    refine (span K (Set.range v)).sum_mem fun i _ ↦ ?_
    rw [LinearMap.map_smulₛₗ]
    exact smul_mem _ _ (subset_span (Set.mem_range_self i))
  exact ⟨Module.Basis.mk hi hspan,
    fun i ↦ congrArg Subtype.val (Module.Basis.mk_apply hi hspan i)⟩

end Submodule
