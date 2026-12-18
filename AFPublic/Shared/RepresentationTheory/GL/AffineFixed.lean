/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import Mathlib.Tactic.Abel

/-! # Fixed representatives modulo orbit differences -/

public section

open Matrix

namespace TauCeti.IsRationalRep

/-- The affine span of an orbit in a rational representation contains a fixed vector. -/
theorem exists_fixed_sub_mem {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) W} (h : IsRationalRep ρ) (v : W) :
    ∃ w : W, (∀ g, ρ g w = w) ∧
      w - v ∈ Submodule.span ℂ (Set.range fun g => ρ g v - v) := by
  let S : Submodule ℂ W := Submodule.span ℂ (Set.range fun g => ρ g v - v)
  have hmem (g : GL (Fin n) ℂ) : ρ g v - v ∈ S :=
    Submodule.subset_span ⟨g, rfl⟩
  let D : Subrepresentation ρ :=
    { toSubmodule := S
      apply_mem_toSubmodule := by
        intro g x hx
        have hle : S ≤ S.comap (ρ g) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨r, rfl⟩
          change ρ g (ρ r v - v) ∈ S
          rw [map_sub, ← mul_apply_eq_comp, ← map_mul]
          simpa only [sub_sub_sub_cancel_right] using S.sub_mem (hmem (g * r)) (hmem g)
        exact hle hx }
  let : ρ.IsSemisimpleRepresentation := h.isSemisimpleRepresentation
  obtain ⟨C, hC⟩ := exists_isCompl D
  have hc : IsCompl S C.toSubmodule := Subrepresentation.isCompl_toSubmodule.mpr hC
  have hv : v ∈ S ⊔ C.toSubmodule := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv
  refine ⟨w, fun g ↦ ?_, ?_⟩
  · have he : ρ g w - w = (ρ g v - v) - (ρ g u - u) := by
      rw [← huw, map_add]
      abel
    have hu' : ρ g u ∈ S := D.apply_mem_toSubmodule g hu
    have hs : ρ g w - w ∈ S := by
      rw [he]
      exact S.sub_mem (hmem g) (S.sub_mem hu' hu)
    have ht : ρ g w - w ∈ C.toSubmodule := C.toSubmodule.sub_mem
      (C.apply_mem_toSubmodule g hw) hw
    have hz : ρ g w - w ∈ S ⊓ C.toSubmodule := ⟨hs, ht⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hz
    exact sub_eq_zero.mp hz
  · have he : w - v = -u := by
      rw [← huw]
      abel
    rw [he]
    exact S.neg_mem hu

end TauCeti.IsRationalRep
