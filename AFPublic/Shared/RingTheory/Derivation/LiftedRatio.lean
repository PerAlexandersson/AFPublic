/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ParameterLift

/-! # Lifting a regular expression for a column ratio -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {K T E F : Type} [Field K] [Field T] [Field E] [Field F] [Algebra K E]
  [Algebra T F] [Algebra F E] {P : Subring E} {ρ : P →+* F} {U : Subalgebra K E}
  [Algebra K F] {H : Subfield E} {A : Subalgebra K F}

/-- Two lifts with the same marked value agree in the small field.
Clearing both curve denominators preserves the exclusion of the branch. -/
theorem lifted_ratio {V : Submodule T F} (J : Submodule K F)
    (hu : ∀ c : P, (c : E) ∈ U → ∃ a : K, ρ c = algebraMap K F a)
    (h₀ : ∀ z : P, (z : E) ∈ H → ρ z = 0 → z = 0)
    (hl : ∀ x ∈ V, ∃ y : P, (y : E) ∈ H ∧ ρ y = x ∧
      ∃ d : P, (d : E) ∈ U ∧ ρ d ≠ 0 ∧ (↑(d * y) : E) ∈ chart A U.toSubring)
    (u v : P) (hu' : (u : E) ∈ H) (hv : (v : E) ∈ H) (hn : ρ v ≠ 0)
    (hd : ∃ d ∈ V, d ∉ J ∧ d * (ρ u / ρ v) ∈ V) :
    ∃ b : P, (b : E) ∈ chart A U.toSubring ∧ ρ b ∉ J ∧
      (b : E) * ((u : E) / (v : E)) ∈ chart A U.toSubring := by
  obtain ⟨d, hV, hj, hV'⟩ := hd
  obtain ⟨y, hy, ey, c, hc, nc, cy⟩ := hl d hV
  obtain ⟨z, hz, ez, e, he, ne, ez'⟩ := hl _ hV'
  have heq : y * u = z * v := by
    refine sub_eq_zero.mp (h₀ _ (H.sub_mem (H.mul_mem hy hu') (H.mul_mem hz hv)) ?_)
    rw [map_sub, map_mul, map_mul, ey, ez, mul_assoc d, div_mul_cancel₀ _ hn, sub_self]
  have hv' : (v : E) ≠ 0 := by
    intro h
    apply hn
    rw [show v = 0 from Subtype.ext h, map_zero]
  let R := chart A U.toSubring
  have inc : U.toSubring ≤ R := fun _ h ↦ Subring.subset_closure (Or.inr h)
  refine ⟨c * e * y, ?_, ?_, ?_⟩
  · rw [mul_comm c e, mul_assoc]
    exact R.mul_mem (inc he) cy
  · have hne : ρ (c * e) ≠ 0 := by rw [map_mul]; exact mul_ne_zero nc ne
    obtain ⟨a, ha⟩ := hu (c * e) (U.mul_mem hc he)
    have ha' : a ≠ 0 := fun h ↦ hne (by rw [ha, h, map_zero])
    rw [map_mul, ey, ha, ← Algebra.smul_def]
    intro h
    exact hj (by simpa only [inv_smul_smul₀ ha'] using J.smul_mem a⁻¹ h)
  · have he' : (y : E) * (u : E) = (z : E) * (v : E) := congrArg Subtype.val heq
    change (c : E) * (e : E) * (y : E) * ((u : E) / (v : E)) ∈ R
    rw [mul_assoc, ← mul_div_assoc, he', mul_div_cancel_right₀ _ hv', mul_assoc]
    exact R.mul_mem (inc hc) ez'

end ParameterCurve
