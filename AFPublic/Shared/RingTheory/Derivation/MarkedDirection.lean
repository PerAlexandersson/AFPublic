/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ProjectedForms
public import AFPublic.Shared.RingTheory.Derivation.CoefficientSplit
public import AFPublic.Shared.RingTheory.Derivation.MarkedColumn
import AFPublic.Shared.RingTheory.Derivation.EmbeddedParameter
import AFPublic.Shared.RingTheory.Derivation.EvaluateChart
import Mathlib.Algebra.CharP.Algebra

/-! # The marked curve and regular forms of one coefficient direction -/

public section

namespace ParameterCurve

variable {B K F : Type} [Field B] [Field K] [Field F] [Algebra B F]
  [Algebra K F] {I : Type} [Fintype I]

/-- The parameter field has two embeddings, one into the constants for evaluation
and the other into the function field for differentiation. -/
@[expose] def HasMovingModel {k : Type} [Field k] [Algebra k K] (T : IntermediateField k K)
    (L : IntermediateField B F) (x : K) (w : I → F) (Z : Derivation ℤ F F) : Prop :=
  ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (_ : Algebra K C)
    (_ : IsScalarTower k K C) (g : T →ₐ[k] C),
    g.fieldRange.LinearDisjoint K ∧ IntermediateField.adjoin K (Set.range g) = ⊤ ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E) (_ : Algebra C E)
      (_ : IsScalarTower K F E) (_ : IsScalarTower K C E),
      let A := (IsScalarTower.toAlgHom K C E).fieldRange
      A.LinearDisjoint F ∧ IntermediateField.adjoin F (A : Set E) = ⊤ ∧
      ∃ (_ : Algebra (RatFunc K) A) (t : A),
        IsScalarTower K (RatFunc K) A ∧ Module.Finite (RatFunc K) A ∧ Transcendental K t ∧
        ∃ (P : Subring E) (ρ : P →+* F) (δ : Derivation F E E),
          IsDedekindDomain P ∧ IsFractionRing P E ∧
          (∀ y : P, ρ y ≠ 0 → IsUnit y) ∧ (∀ y ∈ P, δ y ∈ P) ∧
          (∀ z : F, ∃ y : P, (y : E) = algebraMap F E z ∧ ρ y = z) ∧
          (∀ a : T, ∃ y : P, (y : E) = algebraMap C E (g a) ∧
            ρ y = algebraMap K F (a : K)) ∧
          (∃ y : P, (y : E) = (t : E) ∧ ρ y = algebraMap K F x) ∧ δ (t : E) = 1 ∧
          (∀ a ∈ ((integralClosure (Algebra.adjoin K {t}) A).restrictScalars K).map A.val,
            ∃ y : P, (y : E) = a ∧ ∃ c : K, ρ y = algebraMap K F c) ∧
          ∃ (u v : I → P), (∃ j, (u j : E) ≠ 0) ∧
            (∀ j, (u j : E) ∈ Subfield.closure ((algebraMap F E '' (L : Set F)) ∪
              Set.range (algebraMap C E ∘ g)) ∧
              ρ (u j) = w j ∧ δ (u j : E) = (v j : E) ∧ ρ (v j) = Z (w j)) ∧
            HasProjectedForms (F := F) A t (fun j ↦ (u j : E))

private theorem moving_model {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CharZero K] [IsAlgClosed K] [Algebra k K] [Algebra k F] [IsScalarTower k K F]
    (T : IntermediateField k K) [Algebra (RatFunc k) T] [IsScalarTower k (RatFunc k) T]
    [Module.Finite (RatFunc k) T] (L : IntermediateField B F)
    {S : Set K} (hS : S ⊆ T) {x : K} (hx : (algebraMap (RatFunc k) T RatFunc.X : K) = x)
    (Y : Derivation ℤ K K) (hy : Y ∈ Derivation.relative k K) (hi : Y x = 1)
    (hT : ∀ a ∈ T, Y a ∈ T)
    (Z : Derivation ℤ F F) (hz : ∀ x ∈ L, Z x = 0)
    (hc : ∀ a, Z (algebraMap K F a) = algebraMap K F (Y a))
    (w : I → F) (hne : w ≠ 0)
    (hw : ∀ j, w j ∈ IntermediateField.adjoin L (algebraMap K F '' S)) :
    HasMovingModel T L x w Z := by
  obtain ⟨C, _, _, _, _, g, hd, ht, E, _, _, _, _, _, _, he, he', r, t, hr, hm, htr, ht'⟩ :=
    exists_embedded_parameter k T K F
  let A := (IsScalarTower.toAlgHom K C E).fieldRange
  obtain ⟨P, ρ, δ, hdP, hfP, hu, hs, hf, ha, u, v, hne', huv⟩ :=
    marked_column T g hd ht he he' Y hy hT L Z hz hc hS w hne hw
  let z := algebraMap (RatFunc k) T RatFunc.X
  obtain ⟨y, h₁, h₂, h₃⟩ := ha z
  have hty : (y : E) = (t : E) := h₁.trans ht'.symm
  have hmark : ∃ y : P, (y : E) = (t : E) ∧ ρ y = algebraMap K F x :=
    ⟨y, hty, h₂.trans (congrArg (algebraMap K F) hx)⟩
  have hδ : δ (t : E) = 1 := by
    have h1 : (⟨Y z, hT z z.property⟩ : T) = 1 := Subtype.ext ((congrArg Y hx).trans hi)
    rw [← hty, h₃, h1, map_one, map_one]
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, g,
    hd, ht, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, he, he', r, t, hr, hm, htr, P, ρ, δ, hdP, hfP, hu, hs, hf,
    fun a ↦ (ha a).imp fun _ h ↦ ⟨h.1, h.2.1⟩, hmark, hδ, evaluate_chart A t P ρ hf x hmark, u, v,
    hne', huv, projected_forms A he he' t htr (fun j ↦ (u j : E)) hne'⟩

variable [Algebra B K]

/-- A realization of a coefficient velocity on a curve. The smaller field `T`
controls the coefficients of the moving column, while the independent curve
over `K` supplies the two affine charts for the connection calculation. -/
@[expose] def HasMarkedDirection (L : IntermediateField B F) (x : K) (w : I → F)
    (Z : Derivation ℤ F F) : Prop :=
  ∃ (k : IntermediateField B K) (T : IntermediateField k K),
    IsAlgClosed k ∧ Transcendental k x ∧
    HasMovingModel T L x w Z

/-- The derivative of the moving parameter is one, and evaluating the entire
normalized affine chart at the mark gives constants in the ground field. -/
theorem marked_direction [CharZero B] [IsAlgClosed K] (L : IntermediateField B F)
    {S s : Set K} {i : s} {Y : Derivation ℤ K K} (h : IsParameterDirection B S s i Y)
    (Z : Derivation ℤ F F) (hz : ∀ x ∈ L, Z x = 0)
    (hc : ∀ a, Z (algebraMap K F a) = algebraMap K F (Y a))
    (w : I → F) (hne : w ≠ 0)
    (hw : ∀ j, w j ∈ IntermediateField.adjoin L (algebraMap K F '' S)) :
    HasMarkedDirection L i.val w Z := by
  obtain ⟨k, hk, hxi, _, hy, hi, T, hS, hT, _, _, _, hx⟩ := h
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap B K).injective
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap B k).injective
  exact ⟨k, T, hk, hxi, moving_model T L hS hx Y hy hi hT Z hz hc w hne hw⟩

end ParameterCurve
