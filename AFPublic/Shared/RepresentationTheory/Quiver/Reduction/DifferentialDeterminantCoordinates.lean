/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! # A single constant unit for changes of differential coordinates -/

@[expose] public section

noncomputable section

namespace LinearEquiv

variable {k A B V W : Type*} [Field k]
variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Fixed coordinate changes produce one unit valid for every differential simultaneously. -/
theorem differentialDeterminant_unit (s : V ≃ₗ[k] A) (t : V ≃ₗ[k] B)
    (s' : W ≃ₗ[k] A) (t' : W ≃ₗ[k] B) :
    ∃ u : kˣ, ∀ d : A →ₗ[k] B,
      LinearMap.det (t'.symm.toLinearMap.comp (d.comp s'.toLinearMap)) =
        (u : k) * LinearMap.det (t.symm.toLinearMap.comp (d.comp s.toLinearMap)) := by
  let e := s'.trans s.symm
  let l := t.trans t'.symm
  refine ⟨(l.trans e).det, fun d ↦ ?_⟩
  let m := t'.symm.toLinearMap.comp (d.comp s'.toLinearMap)
  let f := t.symm.toLinearMap.comp (d.comp s.toLinearMap)
  have heq : e.toLinearMap.comp (m.comp e.symm.toLinearMap) =
      (l.trans e).toLinearMap.comp f := by
    refine LinearMap.ext fun x ↦ ?_
    simp [e, l, m, f]
  have h := LinearMap.det_conj m e
  rw [heq, LinearMap.det_comp] at h
  rw [LinearEquiv.coe_det]
  exact h.symm

end LinearEquiv
