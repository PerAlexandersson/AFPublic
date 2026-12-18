/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MarkedBranch
import AFPublic.Shared.RingTheory.Derivation.CommonDenominator
import AFPublic.Shared.RingTheory.Derivation.ChartResidue

/-! # A common denominator for the lifted column on a normalized branch -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {B T K F E : Type} [Field B] [Field T] [Field K] [Field F] [Field E]
  [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F]
  [Algebra B T] [Algebra T K] [Algebra T F] [IsScalarTower B T K] [IsScalarTower T K F]
  [Algebra F E] {P : Subring E} {ρ : P →+* F}
  [Algebra K E] [CharZero B] [CharZero T] [IsAlgClosed K]

/-- At any prime of the normalized model, if one column entry generates
at the branch, its lift generates after inverting a single element of the
curve chart whose evaluation avoids the prime. -/
theorem marked_column_denominator {L : IntermediateField B F} (hd : L.LinearDisjoint K)
    (htop : IntermediateField.adjoin K (L : Set F) = ⊤) {X : Set F} (hX : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F]
    (g : T →+* E) (hg : ∀ b, g (algebraMap B T b) = algebraMap F E (algebraMap B F b))
    (hf : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x)
    (ht : ∀ a : T, ∃ y : P, (y : E) = g a ∧ ρ y = algebraMap T F a)
    (hunit : ∀ y : P, ρ y ≠ 0 → IsUnit y)
    (C : IntermediateField K E) (hc : ∀ a, g a ∈ C)
    (U : Subalgebra K E) [IsDedekindDomain U]
    [Algebra U C] [IsScalarTower U C E] [IsFractionRing U C]
    (hu : U.toSubring ≤ P) (hu' : ∀ y : P, (y : E) ∈ U → ∃ a : K, ρ y = algebraMap K F a)
    {I : Type} [Finite I] (u : I → P) (l : I) (hn : ρ (u l) ≠ 0)
    (hw : ∀ i, (u i : E) ∈ Subfield.closure ((algebraMap F E '' (L : Set F)) ∪ Set.range g)) :
    let A := (integralClosure (Algebra.adjoin K X) F).restrictScalars K
    ∀ (m : Ideal A) [m.IsPrime],
      (∀ i, ∃ a : A, a ∉ m ∧ (a : F) * (ρ (u i) / ρ (u l)) ∈ A) →
      ∃ (d : P) (a : A), a ∉ m ∧ ρ d = (a : F) ∧ (d : E) ≠ 0 ∧
        (d : E) ∈ chart A U.toSubring ∧
        ∀ i, (d : E) * ((u i : E) / (u l : E)) ∈ chart A U.toSubring := by
  intro A m hm h
  let J := (m.restrictScalars K).map A.val.toLinearMap
  let D := m.primeCompl.map A.val.toRingHom.toMonoidHom
  have hp (i : I) : ∃ b : P, (b : E) ∈ chart A U.toSubring ∧ ρ b ∈ D ∧
      (b : E) * ((u i : E) / (u l : E)) ∈ chart A U.toSubring := by
    obtain ⟨a, ha, he⟩ := h i
    have hj : (a : F) ∉ J := by
      exact fun ⟨c, hc, ec⟩ ↦ ha ((show c = a from Subtype.ext ec) ▸ (show c ∈ m from hc))
    obtain ⟨b, hb, hj', hb'⟩ :=
      marked_branch hd htop hX g hg hf ht hunit C hc U hu hu' J (u i) (u l) hn
        (hw i) (hw l) a a.property he hj
    have hba := (chart_residue A hf hu hu').2 _ hb
    exact ⟨b, hb, ⟨⟨_, hba⟩, fun hbad ↦ hj' ⟨⟨_, hba⟩, hbad, rfl⟩, rfl⟩, hb'⟩
  obtain ⟨d, hd, ⟨a, ha, ea⟩, hd'⟩ :=
    common_denominator ρ D (fun i ↦ (u i : E) / (u l : E)) hp
  refine ⟨d, a, ha, ea.symm, ?_, hd, hd'⟩
  intro hz
  have ha0 : a = 0 := Subtype.ext ((show (a : F) = ρ d from ea).trans
    (by rw [show d = 0 from Subtype.ext hz, map_zero, Subalgebra.coe_zero]))
  exact ha (ha0.symm ▸ m.zero_mem)

end ParameterCurve
