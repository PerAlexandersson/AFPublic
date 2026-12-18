/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.BranchDenominator
public import AFPublic.Shared.RingTheory.Derivation.MarkedField
public import AFPublic.Shared.RingTheory.Derivation.LiftedRatio
public import AFPublic.Shared.RingTheory.Derivation.RegularFraction

/-! # Denominators of lifted column ratios at a marked branch -/

public section

namespace ParameterCurve

open Derivation.LineFrame

variable {B T K F E : Type} [Field B] [Field T] [Field K] [Field F] [Field E]
  [Algebra B K] [Algebra B F] [Algebra K F] [IsScalarTower B K F]
  [Algebra B T] [Algebra T K] [Algebra T F] [IsScalarTower B T K] [IsScalarTower T K F]
  [Algebra F E] {P : Subring E} {ρ : P →+* F}
  [Algebra K E] [CharZero B] [CharZero T] [IsAlgClosed K]

/-- Lift a ratio that is regular at a branch. Its new denominator at the
mark still avoids the prescribed subspace of the normalization. -/
theorem marked_branch {L : IntermediateField B F} (hd : L.LinearDisjoint K)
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
    (J : Submodule K F) (u v : P) (hn : ρ v ≠ 0)
    (huv : (u : E) ∈ Subfield.closure ((algebraMap F E '' (L : Set F)) ∪ Set.range g))
    (hvv : (v : E) ∈ Subfield.closure ((algebraMap F E '' (L : Set F)) ∪ Set.range g))
    (a : F) (ha : IsIntegral (Algebra.adjoin K X) a)
    (hb : IsIntegral (Algebra.adjoin K X) (a * (ρ u / ρ v))) (hj : a ∉ J) :
    let A := (integralClosure (Algebra.adjoin K X) F).restrictScalars K
    ∃ b : P, (b : E) ∈ chart A U.toSubring ∧ ρ b ∉ J ∧
      (b : E) * ((u : E) / (v : E)) ∈ chart A U.toSubring := by
  intro A
  let H := Subfield.closure ((algebraMap F E '' (L : Set F)) ∪ Set.range g)
  let S := {z : F | z ∈ L ∧ IsIntegral (Algebra.adjoin K X) z}
  obtain ⟨h₀, hfix⟩ := marked_field L hd g hg hf ht hunit
  have hx (τ : F ≃+* F) (hT : ∀ a : T, τ (algebraMap T F a) = algebraMap T F a)
      (hL : ∀ z ∈ L, τ z = z) : τ (ρ u / ρ v) = ρ u / ρ v := by
    rw [map_div₀, hfix τ hT hL u huv, hfix τ hT hL v hvv]
  have hden := branch_denominator hd htop hX _ hx J a ha hb hj
  refine lifted_ratio J hu' h₀ ?_ u v huv hvv hn hden
  apply parameter_lift (S := S) (A := A) (H := H) (fun _ hz ↦ hz.2) hf
    (fun z hz ↦ Subfield.subset_closure (Or.inl ⟨z, hz.1, rfl⟩))
  intro t
  obtain ⟨y, hy, he⟩ := ht t
  have hy' : (y : E) ∈ H := by
    rw [hy]
    exact Subfield.subset_closure (Or.inr ⟨t, rfl⟩)
  exact ⟨y, hy', he, regular_fraction C U ρ hu y (by rw [hy]; exact hc t)⟩

end ParameterCurve
