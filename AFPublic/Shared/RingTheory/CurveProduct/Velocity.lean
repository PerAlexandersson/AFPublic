/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.SplitVelocities
import AFPublic.Shared.RingTheory.Derivation.FieldLift
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Transporting a marked curve velocity to the product field -/

public section

namespace Derivation.LineFrame

/-- A velocity extends along a field embedding and retains its action on the affine
charts and at the marked point. -/
theorem CurveVelocity.transport {K E D k : Type} [Field K] [Field E] [Field D] [Field k]
    [Algebra K E] [Algebra K D] [Algebra k K] [CharZero k]
    {U V : Subalgebra K E} {t : E} {p : U →ₐ[K] K} {X : Derivation k K K}
    {Y : Derivation ℤ E E} (h : CurveVelocity U V p t X Y)
    (η : E →ₐ[K] D) (q : U.map η →ₐ[K] K)
    (hq : ∀ a : U, q ⟨_, a, a.property, rfl⟩ = p a) :
    ∃ Z : Derivation ℤ D D, (∀ x, Z (η x) = η (Y x)) ∧
      CurveVelocity (U.map η) (V.map η) q (η t) X Z := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let Y' : Derivation ℚ E E :=
    { toLinearMap := Y.toLinearMap.toAddMonoidHom.toRatLinearMap
      map_one_eq_zero' := Y.map_one_eq_zero
      leibniz' := Y.leibniz }
  let : Algebra E D := η.toRingHom.toAlgebra
  obtain ⟨Z, hZ⟩ := Derivation.field_lift (E := D) Y'
  have he (x : E) : Z (η x) = η (Y x) := hZ x
  have hU (z : D) (hz : z ∈ U.map η) : Z z ∈ U.map η := by
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨Y a, h.first a ha, (he a).symm⟩
  refine ⟨Z, he, ⟨?_, ?_, hU, ?_, ?_⟩⟩
  · intro a
    rw [← η.commutes a, he, h.scalars, η.commutes]
  · rw [he, h.parameter, map_zero]
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨Y a, h.second a ha, (he a).symm⟩
  · intro z
    obtain ⟨a, ha, hza⟩ := z.property
    let a' : U := ⟨a, ha⟩
    let b' : U := ⟨Y a, h.first a ha⟩
    have hz : (⟨_, a', a'.property, rfl⟩ : U.map η) = z := Subtype.ext hza
    have hb : (⟨_, b', b'.property, rfl⟩ : U.map η) = ⟨Z (z : D), hU _ z.property⟩ := by
      apply Subtype.ext
      change η (Y a) = Z (z : D)
      exact (he a).symm.trans (congrArg Z hza)
    calc
      q ⟨Z (z : D), hU _ z.property⟩ = p b' := (congrArg q hb.symm).trans (hq b')
      _ = X (p a') := h.marked a'
      _ = X (q z) := congrArg X ((hq a').symm.trans (congrArg q hz))

end Derivation.LineFrame
