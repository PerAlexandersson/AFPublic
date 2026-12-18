/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MarkedColumnDenominator
import Mathlib.Algebra.CharP.Algebra

/-! # The common branch denominator in a marked parameter model -/

public section

namespace ParameterCurve

open Derivation.LineFrame

/-- The common denominator for the lifted column using the fixed and moving embeddings
of the parameter field. -/
theorem parameter_denominator {B K F C E : Type}
    [Field B] [Field K] [Field F] [Field C] [Field E]
    [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F]
    [CharZero B] [IsAlgClosed K] (k : IntermediateField B K) (T : IntermediateField k K)
    [Algebra K C] [akC : Algebra k C]
    [hkC : @IsScalarTower k K C _ _ akC.toSMul] (g : T →ₐ[k] C)
    [Algebra F E] [Algebra K E] [Algebra C E] [IsScalarTower K C E] [IsScalarTower K F E]
    {L : IntermediateField B F} (hd : L.LinearDisjoint K)
    (htop : IntermediateField.adjoin K (L : Set F) = ⊤) {X : Set F} (hX : X ⊆ L)
    [Algebra.FiniteType K (Algebra.adjoin K X)] [IsFractionRing (Algebra.adjoin K X) F]
    {P : Subring E} {ρ : P →+* F}
    (hf : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x)
    (ht : ∀ a : T, ∃ y : P, (y : E) = algebraMap C E (g a) ∧ ρ y = algebraMap K F (a : K))
    (hunit : ∀ y : P, ρ y ≠ 0 → IsUnit y)
    (U : Subalgebra K E) [IsDedekindDomain U]
    [Algebra U (IsScalarTower.toAlgHom K C E).fieldRange]
    [IsScalarTower U (IsScalarTower.toAlgHom K C E).fieldRange E]
    [IsFractionRing U (IsScalarTower.toAlgHom K C E).fieldRange]
    (hu : U.toSubring ≤ P) (hu' : ∀ y : P, (y : E) ∈ U → ∃ a : K, ρ y = algebraMap K F a)
    {I : Type} [Finite I] (u : I → P) (l : I) (hn : ρ (u l) ≠ 0)
    (hw : ∀ i, (u i : E) ∈ Subfield.closure ((algebraMap F E '' (L : Set F)) ∪
      Set.range (algebraMap C E ∘ g))) :
    let A := (integralClosure (Algebra.adjoin K X) F).restrictScalars K
    ∀ (m : Ideal A) [m.IsPrime],
      (∀ i, ∃ a : A, a ∉ m ∧ (a : F) * (ρ (u i) / ρ (u l)) ∈ A) →
      ∃ (d : P) (a : A), a ∉ m ∧ ρ d = (a : F) ∧ (d : E) ≠ 0 ∧
        (d : E) ∈ chart A U.toSubring ∧
        ∀ i, (d : E) * ((u i : E) / (u l : E)) ∈ chart A U.toSubring := by
  let : IsScalarTower B T K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : CharZero T := charZero_of_injective_algebraMap (algebraMap B T).injective
  let f : T →+* E := (algebraMap C E).comp g.toRingHom
  have hKC (b : k) : @algebraMap k C _ _ akC b = algebraMap K C (algebraMap k K b) :=
    @IsScalarTower.algebraMap_apply k K C _ _ _ _ _ akC hkC b
  have hfg (b : B) : f (algebraMap B T b) = algebraMap F E (algebraMap B F b) := by
    change algebraMap C E (g (algebraMap B T b)) = _
    rw [IsScalarTower.algebraMap_apply B k T, g.commutes, hKC,
      ← IsScalarTower.algebraMap_apply K C E, ← IsScalarTower.algebraMap_apply B k K,
      IsScalarTower.algebraMap_apply B K F, ← IsScalarTower.algebraMap_apply K F E]
  have htf (a : T) : ∃ y : P, (y : E) = f a ∧ ρ y = algebraMap T F a := by
    obtain ⟨y, hy, he⟩ := ht a
    refine ⟨y, hy, ?_⟩
    rw [IsScalarTower.algebraMap_apply T K F]
    exact he
  have hc (a : T) : f a ∈ (IsScalarTower.toAlgHom K C E).fieldRange := ⟨g a, rfl⟩
  exact marked_column_denominator hd htop hX f hfg hf htf hunit _ hc U hu hu' u l hn hw

end ParameterCurve
