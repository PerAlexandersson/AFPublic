/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.FrameSpread
public import AFPublic.Shared.RingTheory.Branch.BranchCover
public import AFPublic.Shared.RingTheory.CurveSections.LaurentBounds
public import AFPublic.Shared.RingTheory.Derivation.MovingPoint
public import AFPublic.Shared.RingTheory.Derivation.ProjectedForms
import AFPublic.Shared.RingTheory.Derivation.RegularFraction

/-! # The common curve data of one marked direction -/

public section

namespace ParameterCurve

open Derivation Derivation.LineFrame KaehlerDifferential

variable {K F E I : Type} [Field K] [Field F] [Algebra K F] [Field E]
  [Algebra K E] [Algebra F E]

/-- A curve, marked stalk and pair of frames. The fixed evaluation proof
uses only these data and chooses its own sample after the twist. -/
structure MarkedFrames (K : Type) [Field K] [Algebra K F] (w : I → F) (Z : Derivation ℤ F F)
    (E : Type) [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E] where
  T : IntermediateField K E
  disjoint : T.LinearDisjoint F
  compositum : IntermediateField.adjoin F (T : Set E) = ⊤
  U : Subalgebra K E
  V : Subalgebra K E
  W : Subalgebra K E
  t : E
  first : U.FG
  second : V.FG
  overlap : W ≤ T.toSubalgebra
  frac : ∀ x ∈ T, ∃ d ∈ U.toSubring, d ≠ 0 ∧ d * x ∈ U.toSubring
  bounds : ReciprocalBounds U V W t
  inverse : ReciprocalBounds V U W t⁻¹
  P : Subring E
  ρ : P →+* F
  δ : Derivation F E E
  unit : ∀ y : P, ρ y ≠ 0 → IsUnit y
  stable : ∀ x ∈ P, δ x ∈ P
  constant : ∀ x ∈ T, δ x ∈ T
  scalars : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x
  mark : U.toSubring ≤ P
  residue : ∀ y : P, (y : E) ∈ T → ∃ a : K, ρ y = algebraMap K F a
  u : I → P
  value : ∀ i, ρ (u i) = w i
  velocity : ∀ i, ∃ v : P, δ (u i : E) = (v : E) ∧ ρ v = Z (w i)
  A : LineFrame E
  B : LineFrame E
  e : I ≃ Fin A.n
  column : ∀ i, A.w (e i) = (u i : E)
  D : Derivation ℤ F F → Derivation ℤ E E
  extend : ∀ X ∈ relative K F, ∀ z, D X (algebraMap F E z) = algebraMap F E (X z)
  fixed : ∀ X ∈ relative K F, ∀ z ∈ T, D X z = 0
  projected : ∀ q : E →ₗ[K] K, (∀ a ∈ U, q a = 0) → (∀ b ∈ V, q b = 0) →
    ∃ (p : E →ₗ[F] F) (θ : KaehlerDifferential K F),
      (∀ z ∈ T, p z = algebraMap K F (q z)) ∧ ValuativelyRegular θ ∧ TensorClosed θ ∧
      ∀ X ∈ relative K F, kaehlerEval K F θ X = p (B.theta (D X) - A.theta (D X))

/-- The same denominator controls the original column and the prescribed
extension on the base chart. -/
@[expose] def MarkedFrames.Good [IsScalarTower K F E] {w : I → F} {Z : Derivation ℤ F F}
    (M : MarkedFrames K w Z E)
    (l : I) (L : Subalgebra K F) : Prop :=
  ∃ d : M.P, M.ρ d ≠ 0 ∧ FrameData M.A M.B (M.e l) M.U.toSubring M.V.toSubring
    M.W.toSubring (d : E) (M.ρ d) L

/-- The extension field, constant curve and generic frames stay fixed while
we choose a generator separately on each base chart. -/
structure MovingFrames (K : Type) [Field K] [Algebra K F] (w : I → F) (Z : Derivation ℤ F F)
    (E : Type) [Field E] [Algebra K E] [Algebra F E] [IsScalarTower K F E] where
  T : IntermediateField K E
  disjoint : T.LinearDisjoint F
  compositum : IntermediateField.adjoin F (T : Set E) = ⊤
  U : Subalgebra K E
  V : Subalgebra K E
  W : Subalgebra K E
  t : E
  first : U.FG
  second : V.FG
  overlap : W ≤ T.toSubalgebra
  frac : ∀ x ∈ T, ∃ d ∈ U.toSubring, d ≠ 0 ∧ d * x ∈ U.toSubring
  bounds : ReciprocalBounds U V W t
  inverse : ReciprocalBounds V U W t⁻¹
  points : ∃ s : Set K, s.Finite ∧ ∀ x ∉ s, Nonempty (MovingPoint U t x)
  P : Subring E
  ρ : P →+* F
  δ : Derivation F E E
  unit : ∀ y : P, ρ y ≠ 0 → IsUnit y
  stable : ∀ x ∈ P, δ x ∈ P
  constant : ∀ x ∈ T, δ x ∈ T
  scalars : ∀ x : F, ∃ y : P, (y : E) = algebraMap F E x ∧ ρ y = x
  mark : U.toSubring ≤ P
  residue : ∀ y : P, (y : E) ∈ T → ∃ a : K, ρ y = algebraMap K F a
  u : I → P
  value : ∀ i, ρ (u i) = w i
  velocity : ∀ i, ∃ v : P, δ (u i : E) = (v : E) ∧ ρ v = Z (w i)
  A : LineFrame E
  B : LineFrame E
  e : I ≃ Fin A.n
  column : ∀ i, A.w (e i) = (u i : E)
  D : Derivation ℤ F F → Derivation ℤ E E
  extend : ∀ X ∈ relative K F, ∀ z, D X (algebraMap F E z) = algebraMap F E (X z)
  fixed : ∀ X ∈ relative K F, ∀ z ∈ T, D X z = 0
  projected : ∀ q : E →ₗ[K] K, (∀ a ∈ U, q a = 0) → (∀ b ∈ V, q b = 0) →
    ∃ (p : E →ₗ[F] F) (θ : KaehlerDifferential K F),
      (∀ z ∈ T, p z = algebraMap K F (q z)) ∧ ValuativelyRegular θ ∧ TensorClosed θ ∧
      ∀ X ∈ relative K F, kaehlerEval K F θ X = p (B.theta (D X) - A.theta (D X))

/-- The same denominator controls the original column and the prescribed
extension on the base chart. -/
@[expose] def MovingFrames.Good [IsScalarTower K F E] {w : I → F} {Z : Derivation ℤ F F}
    (M : MovingFrames K w Z E)
    (l : I) (L : Subalgebra K F) : Prop :=
  ∃ d : M.P, M.ρ d ≠ 0 ∧ FrameData M.A M.B (M.e l) M.U.toSubring M.V.toSubring
    M.W.toSubring (d : E) (M.ρ d) L

/-- Forget the moving evaluations when working with jets or fixed points. -/
@[expose] def MovingFrames.marked [IsScalarTower K F E] {w : I → F} {Z : Derivation ℤ F F}
    (M : MovingFrames K w Z E) : MarkedFrames K w Z E :=
  ⟨M.T, M.disjoint, M.compositum, M.U, M.V, M.W, M.t, M.first, M.second, M.overlap,
    M.frac, M.bounds, M.inverse, M.P, M.ρ, M.δ, M.unit, M.stable, M.constant, M.scalars,
    M.mark, M.residue, M.u, M.value, M.velocity, M.A, M.B, M.e, M.column, M.D, M.extend,
    M.fixed, M.projected⟩

/-- Supply the additional evaluations for the moving-zero interpolation argument. -/
@[expose] def MarkedFrames.withPoints [IsScalarTower K F E] {w : I → F} {Z : Derivation ℤ F F}
    (M : MarkedFrames K w Z E)
    (points : ∃ s : Set K, s.Finite ∧ ∀ x ∉ s, Nonempty (MovingPoint M.U M.t x)) :
    MovingFrames K w Z E :=
  ⟨M.T, M.disjoint, M.compositum, M.U, M.V, M.W, M.t, M.first, M.second, M.overlap,
    M.frac, M.bounds, M.inverse, points, M.P, M.ρ, M.δ, M.unit, M.stable, M.constant,
    M.scalars, M.mark, M.residue, M.u, M.value, M.velocity, M.A, M.B, M.e, M.column, M.D,
    M.extend, M.fixed, M.projected⟩

omit [Algebra F E] in
/-- All functions of the constant curve regular at the mark evaluate to constants. -/
theorem curve_residue (T : IntermediateField K E) (U : Subalgebra K E) [IsDedekindDomain U]
    [Algebra U T] [IsScalarTower U T E] [IsFractionRing U T]
    {P : Subring E} (ρ : P →+* F) (hu : U.toSubring ≤ P)
    (he : ∀ y : P, (y : E) ∈ U → ∃ a : K, ρ y = algebraMap K F a)
    (y : P) (hy : (y : E) ∈ T) : ∃ a : K, ρ y = algebraMap K F a := by
  obtain ⟨d, hd, hn, hdy⟩ := regular_fraction T U ρ hu y hy
  obtain ⟨a, ha⟩ := he (d * y) hdy
  obtain ⟨b, hb⟩ := he d hd
  refine ⟨a / b, ?_⟩
  rw [map_div₀, ← ha, ← hb, map_mul, mul_div_cancel_left₀ _ hn]

end ParameterCurve
