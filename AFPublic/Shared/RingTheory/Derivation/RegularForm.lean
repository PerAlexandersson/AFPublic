/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.JointRegular
public import AFPublic.Shared.RingTheory.Derivation.CurveTest
import all AFPublic.Shared.RingTheory.Derivation.MixedKernel
import TauCeti.RingTheory.Derivation.Algebraic

/-!
# Regular forms have no nonzero exact combinations

For each intermediate field, we test an alleged primitive at a pole
over that field. The derivative in the uniformizer direction preserves
the valuation ring and detects the pole.
-/

public section

namespace Derivation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

local notation "D" => Derivation ℤ K K
local notation "Ω" => Module.Dual K (Derivation ℤ K K)

/-- A regular differential evaluates integrally on every derivation
preserving a discrete valuation ring containing the ground field. -/
def RegularForm (k : Type) [Field k] [Algebra k K] (ω : Ω) : Prop :=
  ∀ (S : Subalgebra k K) [IsDiscreteValuationRing S] [IsFractionRing S K],
    ∀ X ∈ relative k K, (∀ a : S, X a.val ∈ S) → ω X ∈ S

variable [CharZero k] [Algebra.EssFiniteType k K]

/-- Every nonconstant rational function admits a pole test over the field of constants. -/
theorem exists_pole_test {f : K} (hf : Transcendental k f) :
    ∃ (S : Subalgebra k K) (_ : IsDiscreteValuationRing S) (_ : IsFractionRing S K),
      ∃ X ∈ relative k K, (∀ a : S, X a.val ∈ S) ∧ X f ∉ S := by
  have ht : Transcendental k f⁻¹ := fun h ↦ hf (IsAlgebraic.inv_iff.mp h)
  obtain ⟨E, he, hfin⟩ := exists_curve_ground ht
  obtain ⟨S, hd, hq, X, hx, hs, hn⟩ := curve_pole_derivation he
  rw [inv_inv] at hn
  refine ⟨S.restrictScalars k, hd, hq, X, (mem_relative _).mpr ?_, hs, hn⟩
  exact fun a ↦ hx (algebraMap k E a)

/-- Regularity of each generator rules out an exact nonzero restriction over
any intermediate field. -/
theorem noExactForms_of_regular {ι σ : Type} (L : IntermediateField k K)
    {α : ι → Ω} {β : σ → Ω} (ha : ∀ i, RegularForm k (α i)) (hb : ∀ i, RegularForm k (β i)) :
    NoExactForms L α β := by
  intro ω f hω hf X hx
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  by_cases h : IsAlgebraic L f
  · exact X.apply_eq_zero_of_isAlgebraic (B := L.toSubalgebra.restrictScalars ℤ) hx h
  obtain ⟨S, hd, hq, Y, hy, hs, hn⟩ := exists_pole_test (show Transcendental L f from h)
  have hyL : Y ∈ vertical L := fun a ha ↦ (mem_relative _).mp hy (⟨a, ha⟩ : L)
  have hrel := vertical_le_relative L hyL
  apply False.elim
  apply hn
  rw [← hf Y hyL]
  clear hf
  let _ : IsDiscreteValuationRing (S.restrictScalars k) := hd
  let _ : IsFractionRing (S.restrictScalars k) K := hq
  induction hω using Submodule.span_induction with
  | mem γ hγ =>
    rcases hγ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ha i (S.restrictScalars k) Y hrel hs
    · exact hb i (S.restrictScalars k) Y hrel hs
  | zero => exact S.zero_mem
  | add x y _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | smul a x _ h₁ => exact S.smul_mem h₁ a

theorem jointRegular_of_regular {J ρ σ : Type} {α : J → ρ → Ω} {β : J → σ → Ω}
    (ha : ∀ j r, RegularForm k (α j r)) (hb : ∀ j s, RegularForm k (β j s)) :
    JointRegular k α β := fun L ↦
  noExactForms_of_regular L (fun p ↦ ha p.1 p.2) (fun p ↦ hb p.1 p.2)

end Derivation
