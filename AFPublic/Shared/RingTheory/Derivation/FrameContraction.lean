/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LineFrame
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.FiniteType
import AFPublic.Shared.RingTheory.Derivation.IdealFrame
import AFPublic.Shared.RingTheory.ComparableFiber
import AFPublic.Shared.RingTheory.FiberGenerator
import AFPublic.Shared.RingTheory.FiniteTypeContraction
import Mathlib.Tactic

/-! # Contracting a line from the generic fiber to a valuation model -/

public section

namespace Derivation.LineFrame

variable {E : Type} [Field E] {S T : Subring E} {A B : LineFrame E}

/-- A presentation of the intersection of the generic ideal with the integral chart. -/
structure Contracts (A B : LineFrame E) (S T : Subring E) : Prop where
  integral : ∀ j, B.w j ∈ S
  generic : A.Compatible B T
  dual : ∀ x ∈ S, (∀ i, A.z i * x ∈ T) → ∀ j, B.z j * x ∈ S

/-- On each closed point of the chart, principal ideals on its fiber are comparable
after localization. The contraction of a maximal ideal need only be prime. -/
@[expose] def ComparableFibers (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ m : Ideal S, m.IsMaximal → ∀ x y : S,
    let p := Ideal.map (algebraMap R S) (m.comap (algebraMap R S))
    (∃ s ∉ m, s * y ∈ Ideal.span {x} ⊔ p) ∨ (∃ s ∉ m, s * x ∈ Ideal.span {y} ⊔ p)

/-- Contract an integral ideal on the generic fiber by testing against its dual generators. -/
theorem exists_contraction (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Algebra R S] [Algebra.FiniteType R S] (hf : ComparableFibers R S)
    (hst : S ≤ T)
    (hu : ∀ a : R, a ≠ 0 → (algebraMap R S a : E) ≠ 0 ∧ (algebraMap R S a : E)⁻¹ ∈ T)
    (hc : ∀ x ∈ T, ∃ d ∈ S, d ≠ 0 ∧ d⁻¹ ∈ T ∧ d * x ∈ S)
    (ha : A.Compatible A T) (hw : ∀ i, A.w i ∈ T) :
    ∃ B, A.Contracts B S T := by
  let I : Ideal S :=
    { carrier := {x | ∀ i, A.z i * (x : E) ∈ T}
      zero_mem' := fun i ↦ by simp
      add_mem' := fun {x y} hx hy i ↦ by
        rw [Subring.coe_add, mul_add]
        exact T.add_mem (hx i) (hy i)
      smul_mem' := fun s x hx i ↦ by
        change A.z i * ((s : E) * (x : E)) ∈ T
        rw [mul_left_comm]
        exact T.mul_mem (hst s.property) (hx i) }
  have hs (a : R) (hne : a ≠ 0) (x : S) (hx : a • x ∈ I) : x ∈ I := by
    obtain ⟨hne', hu'⟩ := hu a hne
    intro i
    have h := hx i
    rw [Algebra.smul_def, Subring.coe_mul, mul_left_comm] at h
    simpa only [inv_mul_cancel_left₀ hne'] using T.mul_mem hu' h
  have hfg := ValuationRing.fg_of_saturated I hs
  have hl (m : Ideal S) (hm : m.IsMaximal) :
      ∃ x ∈ I, ∃ d ∉ m, ∀ y ∈ I, d * y ∈ Ideal.span {x} := by
    obtain ⟨x, hx, hg⟩ := Ideal.exists_generator_mod_of_comparable I hfg m _ (hf m hm)
    exact ⟨x, hx, ValuationRing.exists_generator_of_fiber I hfg hs m x hx hg⟩
  have hmem (i : Fin A.n) (d : E) (hd : d ∈ S) (h : d * A.w i ∈ S) :
      (⟨d * A.w i, h⟩ : S) ∈ I := by
    intro j
    change A.z j * (d * A.w i) ∈ T
    rw [mul_left_comm]
    exact T.mul_mem (hst hd) (ha.1 j i)
  have hi : I ≠ ⊥ := by
    intro he
    have hz (i : Fin A.n) : A.w i = 0 := by
      obtain ⟨d, hd, hn, _, h⟩ := hc _ (hw i)
      have hm := hmem i d hd h
      rw [he, Ideal.mem_bot] at hm
      exact (mul_eq_zero.mp (congrArg Subtype.val hm)).resolve_left hn
    simpa [hz] using A.unit
  obtain ⟨B, hb, hd⟩ := exists_of_locally_principal S I hi hl
  refine ⟨B, fun j ↦ ?_, ⟨fun i j ↦ ?_, fun j i ↦ ?_⟩, fun x hx h j ↦ hd j ⟨x, hx⟩ h⟩
  · obtain ⟨x, _, he⟩ := hb j
    exact he.symm ▸ x.property
  · obtain ⟨x, hx, he⟩ := hb j
    rw [he]
    exact hx i
  · obtain ⟨d, hd', hn, ht, h⟩ := hc _ (hw i)
    have hm := hst (hd j _ (hmem i d hd' h))
    change B.z j * (d * A.w i) ∈ T at hm
    rw [mul_left_comm] at hm
    simpa only [inv_mul_cancel_left₀ hn] using T.mul_mem ht hm

end Derivation.LineFrame
