/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Kaehler.DifferentialPlace
public import AFPublic.Shared.RingTheory.Derivation.KaehlerIntrinsic
import AFPublic.Shared.RingTheory.Kaehler.ConstantClosed
import Mathlib.Tactic

/-!
# Descending regularity along a place

We compose a given valuation with the place, then specialize a lift
of the form. Contraction against lifted derivations identifies the
result even when the original valuation ring is not Noetherian.
-/

public section

namespace DifferentialPlace

open Derivation KaehlerDifferential

variable {k L K : Type} [Field k] [Field L] [Field K]
  [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K]

/-- Pullback commutes with evaluation on a lift of a derivation. -/
theorem eval_extension (ω : KaehlerDifferential k L)
    {X : Derivation ℤ L L} {Y : Derivation ℤ K K}
    (hx : X ∈ relative k L) (hy : Y ∈ relative k K)
    (he : ∀ a, Y (algebraMap L K a) = algebraMap L K (X a)) :
    kaehlerEval k K (map k k L K ω) Y = algebraMap L K (kaehlerEval k L ω X) :=
  eval_constant_extension ω hx hy he

omit [IsScalarTower k L K] in
private theorem specialize (p : DifferentialPlace L K)
    {A : Subalgebra k L} {B : Subalgebra k K}
    (hB : ∀ x : B, ∃ a : p.S, a.val = x.val ∧ p.e a ∈ A)
    (β : KaehlerDifferential k B) :
    ∃ γ : KaehlerDifferential k A, ∀ X ∈ relative k L, ∀ Y ∈ relative k K,
      (∀ a : p.S, ∃ b : p.S, Y a.val = b.val ∧ p.e b = X (p.e a)) →
      ∃ s : p.S, kaehlerEval k K (map k k B K β) Y = s.val ∧
        p.e s = kaehlerEval k L (map k k A L γ) X := by
  have hm : β ∈ Submodule.span B (Set.range (D k B)) := by simp [span_range_derivation]
  induction hm using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨a, ha, hmem⟩ := hB x
    refine ⟨D k A ⟨p.e a, hmem⟩, fun X hx Y hy h ↦ ?_⟩
    obtain ⟨s, hs, he⟩ := h a
    rw [map_D, kaehlerEval_D hy, map_D, kaehlerEval_D hx]
    rw [ha] at hs
    exact ⟨s, hs, he⟩
  | zero => exact ⟨0, fun _ _ _ _ _ ↦ ⟨0, by simp, by simp⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u + v, fun X hx Y hy h ↦ ?_⟩
    obtain ⟨s, hs, hs'⟩ := hu X hx Y hy h
    obtain ⟨t, ht, ht'⟩ := hv X hx Y hy h
    exact ⟨s + t, by simp [hs, ht], by simp [hs', ht']⟩
  | smul x b _ hb =>
    obtain ⟨v, hv⟩ := hb
    obtain ⟨a, ha, hmem⟩ := hB x
    let u : A := ⟨p.e a, hmem⟩
    refine ⟨u • v, fun X hx Y hy h ↦ ?_⟩
    obtain ⟨s, hs, hs'⟩ := hv X hx Y hy h
    refine ⟨a * s, ?_, ?_⟩
    · rw [(map k k B K).map_smul]
      change kaehlerEval k K (x.val • map k k B K b) Y = a.val * s.val
      rw [(kaehlerEval k K).map_smul, LinearMap.smul_apply, smul_eq_mul, hs, ha]
    · rw [map_mul, hs', (map k k A L).map_smul]
      change p.e a * _ = kaehlerEval k L (u.val • map k k A L v) X
      rw [(kaehlerEval k L).map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- A form is valuatively regular if its pullback admits regular lifts
and the inclusion of fields has a place compatible with derivations. -/
theorem regular (p : DifferentialPlace L K) {ω : KaehlerDifferential k L}
    (h : ValuativelyRegular (map k k L K ω)) : ValuativelyRegular ω := by
  intro A hA
  obtain ⟨B, hv, hB⟩ := p.valuation_over A hA
  obtain ⟨β, hβ⟩ := h B hv
  obtain ⟨γ, hγ⟩ := p.specialize hB β
  refine ⟨γ, ?_⟩
  by_contra hn
  obtain ⟨X, hx, hX⟩ := exists_kaehlerEval_ne_zero (sub_ne_zero.mpr hn)
  obtain ⟨Y, he, hY⟩ := p.lift X
  have hy : Y ∈ relative k K := (mem_relative _).mpr fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k L K, he, (mem_relative _).mp hx, map_zero]
  obtain ⟨s, hs, hs'⟩ := hγ X hx Y hy hY
  rw [hβ, eval_extension ω hx hy he] at hs
  have hval : algebraMap L p.S (kaehlerEval k L ω X) = s := Subtype.ext hs
  rw [← hval, p.e.commutes] at hs'
  change kaehlerEval k L ω X = _ at hs'
  apply hX
  rw [map_sub, LinearMap.sub_apply, hs', sub_self]

end DifferentialPlace
