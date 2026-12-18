/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.MovingFrames
public import AFPublic.Shared.RingTheory.Derivation.ProductInterpolation

/-! # The interpolation problem for a single marked curve -/

public section

namespace CechCube

open Matrix KaehlerDifferential ParameterCurve

variable {F R J : Type} [Field F] [Algebra ℂ F] [Field R] [Algebra ℂ R] {n m N : ℕ}

/-- An interpolation system over the point of a product chart. Its correction
is one scalar, independent of the product chart and the point. -/
@[expose] def CurveSystemAt {k : Type} [Field k] [Algebra k ℂ]
    (A : J → Subalgebra ℂ F) (e : Fin n → F →ₐ[ℂ] R) (h : J → F)
    (ω : ∀ j, Fin m → KaehlerDifferential ℤ (A j)) (x : Fin N → ℂ) (t : R) : Prop :=
  ∀ (u : Fin n → J) (B : Subalgebra ℂ R) [IsFractionRing B R] (ρ : B →ₐ[ℂ] ℂ)
    (y : ∀ r, A (u r) →ₐ[ℂ] ℂ), (∀ r, ρ r ≠ 0 → IsUnit r) →
    (∀ i (a : A (u i)), ∃ b : B, (b : R) = e i a ∧ ρ b = y i a) →
    ∀ (d : ℕ) (β : Derivation k ℂ ℂ →ₗ[ℂ] (Fin d → ℂ)),
      (∀ X : Derivation k ℂ ℂ, β X = 0 →
        ∀ l, (∑ r, pointEvaluation k (y r) (ω (u r) l) X) = 0) →
      ∃ φ : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ), HasLocalFrames β x φ ∧
        (Function.Injective φ →
          ∃ (M : Matrix (Fin N) (Fin N) B) (b : Fin N → B),
            (∀ v, M.map ρ *ᵥ v = φ v) ∧
            ∀ w : Fin N → B, M *ᵥ w = b → t - ∑ r, e r (h (u r)) ∈ B)

/-- Fix the rank, the projected equations and a field of definition before
choosing the moving points. -/
@[expose] def CurveSystem (A : J → Subalgebra ℂ F) (e : Fin n → F →ₐ[ℂ] R)
    (h : J → F) : Prop :=
  ∃ (N m : ℕ) (ω : ∀ j, Fin m → KaehlerDifferential ℤ (A j))
    (θ : Fin m → regularClosed ℂ F) (s : Set ℂ),
    s.Finite ∧
    (∀ i l, KaehlerDifferential.map ℂ ℂ (A i) F
      (KaehlerDifferential.map ℤ ℂ (A i) (A i) (ω i l)) = (θ l).val) ∧
    ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ], s ⊆ Set.range (algebraMap k ℂ) →
      ∀ x : Fin N → ℂ, AlgebraicIndependent k x →
        ∃ t, CurveSystemAt (k := k) A e h ω x t

/-- The remaining one-curve assertion for the proof of the LR rank bound. -/
@[expose] def CurveInterpolation : Prop :=
  ∀ (F E : Type) [Field F] [Algebra ℂ F] [Field E] [Algebra ℂ E] [Algebra F E]
    [IsScalarTower ℂ F E] (I : Type) [Fintype I] (w : I → F) (Z : Derivation ℤ F F)
    (M : MovingFrames ℂ w Z E) (J : Type) [Finite J] [Nonempty J]
    (A : J → Subalgebra ℂ F) (l : J → I), (∀ j, w (l j) ≠ 0) →
    (∀ j, M.Good (l j) (A j)) →
    ∀ (R : Type) [Field R] [Algebra ℂ R] (n : ℕ) [NeZero n] (e : Fin n → F →ₐ[ℂ] R),
      CurveSystem A e (fun j ↦ -(Z (w (l j)) / w (l j)))

end CechCube
