/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.DifferentialPlace
public import AFPublic.Shared.RingTheory.Polynomial.ZeroPlace
import AFPublic.Shared.RingTheory.Derivation.OneParameter
import Mathlib.Tactic

/-! # The place at zero on a rational line -/

public section

namespace DifferentialPlace

/-- Specializing a rational variable to zero commutes with the lift of
a coefficient derivation fixing that variable. -/
theorem line {L K : Type} [Field L] [Field K] [Algebra L K] {t : K}
    (ht : Transcendental L t) (hg : IntermediateField.adjoin L ({t} : Set K) = ⊤) :
    Nonempty (DifferentialPlace L K) := by
  obtain ⟨S, e, hv, hu, hfrac, hpoly⟩ := Polynomial.exists_zero_place ht hg
  refine ⟨⟨S, e, hv, hu, fun X ↦ ?_⟩⟩
  obtain ⟨Y, he, hY⟩ := Derivation.exists_one_parameter ht hg X
  refine ⟨Y, he, fun a ↦ ?_⟩
  obtain ⟨p, q, hq, ha⟩ := hfrac a
  obtain ⟨u, hu', hu₀⟩ := hpoly p
  obtain ⟨v, hv', hv₀⟩ := hpoly q
  have heq : a * v = u := Subtype.ext (by
    change a.val * v.val = u.val
    rw [hu', hv', ha])
  have hn : e v ≠ 0 := hv₀.symm ▸ hq
  have hvn : v.val ≠ 0 := fun h ↦ hn
    ((congrArg e (show v = 0 from Subtype.ext h)).trans (map_zero _))
  obtain ⟨p', hp', hp₀⟩ := hY p
  obtain ⟨q', hq', hq₀⟩ := hY q
  obtain ⟨du, du', du₀⟩ := hpoly p'
  obtain ⟨dv, dv', dv₀⟩ := hpoly q'
  let b := (du - a * dv) * (⟨v.val⁻¹, hu v hn⟩ : S)
  have hb : b * v = du - a * dv := by
    have hinv : (⟨v.val⁻¹, hu v hn⟩ : S) * v = 1 := Subtype.ext (inv_mul_cancel₀ hvn)
    unfold b
    rw [mul_assoc, hinv, mul_one]
  refine ⟨b, ?_, ?_⟩
  · apply mul_right_cancel₀ hvn
    have h := congrArg Y ha
    rw [Y.leibniz, hp', hq', smul_eq_mul, smul_eq_mul] at h
    change Y a.val * v.val = (b * v : S).val
    rw [hb]
    change Y a.val * v.val = du.val - a.val * dv.val
    rw [hv', du', dv']
    linear_combination h
  · apply mul_right_cancel₀ hn
    have h := congrArg X (congrArg e heq)
    rw [map_mul, X.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [← map_mul, hb, map_sub, map_mul, du₀, dv₀, hp₀, hq₀, ← hu₀, ← hv₀]
    linear_combination -h

end DifferentialPlace
