/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose

/-! # A common denominator with controlled residue -/

public section

namespace ParameterCurve

/-- Clear a finite family while retaining a multiplicative condition on
the denominator at the mark. -/
theorem common_denominator {F E I : Type} [Field F] [Field E] [Finite I]
    {P R : Subring E} (ρ : P →+* F) (D : Submonoid F) (x : I → E)
    (h : ∀ i, ∃ b : P, (b : E) ∈ R ∧ ρ b ∈ D ∧ (b : E) * x i ∈ R) :
    ∃ b : P, (b : E) ∈ R ∧ ρ b ∈ D ∧ ∀ i, (b : E) * x i ∈ R := by
  classical
  let := Fintype.ofFinite I
  choose b hb hd he using h
  have hm (s : Finset I) : (↑(∏ i ∈ s, b i) : E) ∈ R := by
    change P.subtype (∏ i ∈ s, b i) ∈ R
    rw [map_prod]
    exact R.prod_mem fun i _ ↦ hb i
  refine ⟨∏ i, b i, hm _, ?_, ?_⟩
  · rw [map_prod]
    exact D.prod_mem fun i _ ↦ hd i
  intro i
  rw [← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ i), Subring.coe_mul, mul_assoc]
  exact R.mul_mem (hm _) (he i)

end ParameterCurve
