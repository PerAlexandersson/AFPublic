/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.MarkedTensor
public import Mathlib.FieldTheory.LinearDisjoint
import AFPublic.Shared.RingTheory.Derivation.MarkedFraction
public import AFPublic.Shared.RingTheory.Derivation.MarkedLocalization
public import AFPublic.Shared.RingTheory.CurveFunctionField
import AFPublic.Shared.RingTheory.DedekindTransport
import AFPublic.Shared.RingTheory.Derivation.MovingTensor

/-! # The tangent direction at the marked copy of a parameter curve -/

public section

open scoped TensorProduct

namespace ParameterCurve

variable {k K C F E : Type} [Field k] [Field K] [Field C] [Field F] [Field E]
  [Algebra k K] [Algebra k C] [Algebra K C] [IsScalarTower k K C]
  [Algebra K F] [Algebra k F] [IsScalarTower k K F]
  [Algebra K E] [Algebra C E] [Algebra F E] [IsScalarTower K C E] [IsScalarTower K F E]

private theorem moving_tensor_map {T : Type} [Field T] [Algebra k T] (g : T →ₐ[k] C)
    (hd : g.fieldRange.LinearDisjoint K)
    (he : (IsScalarTower.toAlgHom K C E).fieldRange.LinearDisjoint F) :
    ∃ j : (F ⊗[k] T) →ₐ[F] E, Function.Injective j ∧
      ∀ t : T, j (1 ⊗ₜ[k] t) = algebraMap C E (g t) := by
  let : Algebra T C := g.toRingHom.toAlgebra
  have : IsScalarTower k T C := IsScalarTower.of_algHom g
  exact moving_tensor (T := T) (k := k) hd he

/-- The fixed field evaluates identically. On the independent parameter field the
tangent agrees with the prescribed derivation before evaluation. -/
theorem marked_tangent
    [CharZero k] (T : IntermediateField k K) [Algebra (RatFunc k) T]
    [IsScalarTower k (RatFunc k) T] [Module.Finite (RatFunc k) T] (g : T →ₐ[k] C)
    (hd : g.fieldRange.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (Set.range g) = ⊤)
    (he : (IsScalarTower.toAlgHom K C E).fieldRange.LinearDisjoint F)
    (he' : IntermediateField.adjoin F (Set.range (algebraMap C E)) = ⊤)
    (Y : Derivation ℤ K K) (hy : Y ∈ Derivation.relative k K) (hT : ∀ a ∈ T, Y a ∈ T) :
    ∃ (P : Subring E) (ρ : P →+* F) (δ : Derivation F E E),
      IsDedekindDomain P ∧ IsFractionRing P E ∧
      (∀ y : P, ρ y ≠ 0 → IsUnit y) ∧ (∀ y ∈ P, δ y ∈ P) ∧
      (∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x) ∧
      ∀ a : T, ∃ y : P, (y : E) = algebraMap C E (g a) ∧
        ρ y = algebraMap K F (a : K) ∧
        δ (y : E) = algebraMap C E (g (⟨Y a, hT a a.property⟩ : T)) := by
  obtain ⟨j, hj, hjt⟩ := moving_tensor_map g hd he
  let A := F ⊗[k] T
  let : Algebra A E := j.toRingHom.toAlgebra
  have : IsDomain A := Function.Injective.isDomain j hj
  let e := (Algebra.TensorProduct.comm k T F).toRingEquiv
  have : IsDomain (T ⊗[k] F) := e.isDomain_iff.mpr ‹IsDomain A›
  have : IsDedekindDomain (T ⊗[k] F) :=
    Algebra.TensorProduct.isDedekindDomain_of_functionField k T F
  have : IsDedekindDomain A := e.dedekindDomain
  have : IsScalarTower F A E := IsScalarTower.of_algHom j
  have : IsFractionRing A E := fraction_of_generators j hj (algebraMap C E ∘ g)
    (fun t ↦ ⟨_, hjt t⟩) (moving_generators g ht he')
  obtain ⟨r, D, hr⟩ := marked_tensor (F := F) T Y hy hT
  obtain ⟨P, ρ, δ, hdP, hfP, h, hu, hs, hδ⟩ := marked_localization (E := E) r D
  refine ⟨P, ρ, δ, hdP, hfP, hu, hs, fun x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨y, h₁, h₂⟩ := h (algebraMap F A x)
    exact ⟨y, h₁.trans (IsScalarTower.algebraMap_apply F A E x).symm,
      h₂.trans (r.commutes x)⟩
  · obtain ⟨y, h₁, h₂⟩ := h (1 ⊗ₜ[k] a)
    refine ⟨y, h₁.trans (hjt a), h₂.trans (hr a).1, ?_⟩
    rw [h₁, hδ, (hr a).2]
    exact hjt _

end ParameterCurve
