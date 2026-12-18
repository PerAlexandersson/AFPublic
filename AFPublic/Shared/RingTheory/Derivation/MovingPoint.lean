/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.ProductConnection
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import AFPublic.Shared.RingTheory.Derivation.VelocityLocalization

/-! # The restriction of a lifted velocity to a moving point -/

public section

namespace Derivation.LineFrame

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- A point of the first affine open at which the coordinate difference is a uniformizer. -/
structure MovingPoint (U : Subalgebra K E) (t : E) (x : K) where
  R : Subalgebra K E
  dvr : IsDiscreteValuationRing R
  inc : U ≤ R
  frac : ∀ z ∈ R, ∃ b ∈ U, b ≠ 0 ∧ b⁻¹ ∈ R ∧ b * z ∈ U
  ρ : R →ₐ[K] K
  unit : ∀ z : R, ρ z ≠ 0 → IsUnit z
  π : R
  uniformizer : Irreducible π
  value : ρ π = 0
  coord : (π : E) = t - algebraMap K E x

attribute [instance] MovingPoint.dvr

variable {U V : Subalgebra K E} {t : E} {x : K} {A : LineFrame E}

/-- The operator in the local dual coordinate has scalar correction regular at
the moving point. The residue of the derivative of the uniformizer is prescribed. -/
theorem MovingPoint.action (P : MovingPoint U t x) (g : A.Compatible A U.toSubring)
    (i : Fin A.n) (hi : A.z i * A.w i ≠ 0) (hu : (A.z i * A.w i)⁻¹ ∈ P.R)
    {k : Type} [Field k] [Algebra k K] {p : U →ₐ[K] K} {X : Derivation k K K}
    {Y : Derivation ℤ E E} (hY : CurveVelocity U V p t X Y)
    {c : E} (hc : c - A.theta Y ∈ U) :
    ∃ (δ : Derivation ℤ P.R P.R) (r : P.R), P.ρ (δ P.π) = -X x ∧
      ∀ (s : E) (a : P.R), (a : E) = A.z i * s →
        A.z i * (Y s - c * s) = (δ a + r * a : P.R) := by
  obtain ⟨δ, he⟩ := velocity_localization P.inc P.frac Y hY.first
  have hδ (z : E) (hz : z ∈ P.R) : Y z ∈ P.R := by
    rw [← show (δ ⟨z, hz⟩ : E) = Y z from he ⟨z, hz⟩]
    exact (δ _).property
  have ga : A.Compatible A P.R.toSubring :=
    ⟨fun a b ↦ P.inc (g.1 a b), fun b a ↦ P.inc (g.2 b a)⟩
  obtain ⟨r, hr, h⟩ := local_connection ga hδ (P.inc hc) i hi hu
  refine ⟨δ, ⟨r, hr⟩, ?_, ?_⟩
  · have hπ : δ P.π = -algebraMap K P.R (X x) := by
      apply Subtype.ext
      change (δ P.π : E) = -algebraMap K E (X x)
      rw [he, P.coord, map_sub, hY.parameter, hY.scalars, zero_sub]
    rw [hπ, map_neg, P.ρ.commutes]
    rfl
  intro s a ha
  change _ = (δ a : E) + r * (a : E)
  rw [h, he, ha]

end Derivation.LineFrame
