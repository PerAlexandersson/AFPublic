/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import AFPublic.Shared.RingTheory.Derivation.LocalInterpolation
public import AFPublic.Shared.RingTheory.Kaehler.BasisConstraints
public import AFPublic.Shared.LinearAlgebra.CechCubePoints
import AFPublic.Shared.LinearAlgebra.CechCubeField
import AFPublic.Shared.FieldTheory.SmallConstants
import AFPublic.Shared.AlgebraicGeometry.AffineVariety.IndependentPoints
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Finite.Sigma

/-! # The product interpolation test with specified connection forms -/

public section

namespace CechCube

open Matrix KaehlerDifferential

variable {F I J L P : Type} [Field F] [Algebra ℂ F] {n d : ℕ} {N : J → ℕ}

/-- The interpolation matrices and the local correction formula on a product chart.
Each evaluation on the base ring restricts to the prescribed tuple on the factors.
The connection only has to act for derivations annihilating the summed forms.
The correction formulas are needed only on tuples with injective evaluation. -/
@[expose] def HasInterpolationSystems {k R : Type} [Field k] [Algebra k ℂ]
    [Field R] [Algebra ℂ R] (A : I → Subalgebra ℂ F) (h : I → Fin n → F)
    (ω : ∀ i, L → KaehlerDifferential ℤ (A i))
    (x : Fin (d + 1) → (j : J) → Fin (N j) → ℂ) (e : Fin n → F →ₐ[ℂ] R)
    (t : Fin (d + 1) → Fin n → R) : Prop :=
  ∀ (u : Fin n → I) (B : Subalgebra ℂ R) (ρ : B →ₐ[ℂ] ℂ)
    (y : ∀ r, A (u r) →ₐ[ℂ] ℂ), (∀ r, ρ r ≠ 0 → IsUnit r) →
    (∀ i (a : A (u i)), ∃ b : B, (b : R) = e i a ∧ ρ b = y i a) →
    ∀ β : Derivation k ℂ ℂ →ₗ[ℂ] (Fin d → ℂ),
      (∀ X : Derivation k ℂ ℂ, β X = 0 →
        ∀ l, (∑ r, pointEvaluation k (y r) (ω (u r) l) X) = 0) →
      ∃ φ : Fin (d + 1) → (j : J) → (Fin (N j) → ℂ) →ₗ[ℂ] (Fin (N j) → ℂ),
        (∀ a j, HasLocalFrames β (x a j) (φ a j)) ∧
        ∀ a, (∀ j, Function.Injective (φ a j)) →
          ∃ (M : (j : J) → Matrix (Fin (N j)) (Fin (N j)) B)
          (b : (j : J) → Fin (N j) → B),
          (∀ j v, (M j).map ρ *ᵥ v = φ a j v) ∧
          ∀ w : (j : J) → Fin (N j) → B, (∀ j, M j *ᵥ w j = b j) →
            ∀ i, t a i - ∑ r, e r (h (u r) i) ∈ B

variable [Finite I] [Nonempty I] [Finite J]

private theorem cover_of_constraints
    (S : P → Subring F) (z : P → Fin n → F) (A : I → Subalgebra ℂ F)
    [∀ i, Algebra.FiniteType ℂ (A i)] (h : I → Fin n → F)
    (ha : ∀ p, ∀ m : Ideal (S p), m.IsMaximal → ∃ i : I,
      (∀ a ∈ A i, ∃ b : S p, b ∉ m ∧ (b : F) * a ∈ S p) ∧
        ∀ j, ∃ b : S p, b ∉ m ∧ (b : F) * (z p j - h i j) ∈ S p)
    (ω : ∀ i, L → KaehlerDifferential ℤ (A i))
    {k : Type} [Field k] [CharZero k] [Algebra k ℂ]
    (hc : ∀ (u : Fin n → I) (y : ∀ r, A (u r) →ₐ[ℂ] ℂ),
      ∃ β : Derivation k ℂ ℂ →ₗ[ℂ] (Fin d → ℂ),
        ∀ X : Derivation k ℂ ℂ, β X = 0 →
          ∀ l, (∑ r, pointEvaluation k (y r) (ω (u r) l) X) = 0)
    (x : Fin (d + 1) → (j : J) → Fin (N j) → ℂ)
    (hx : AlgebraicIndependent k
      (fun p : Σ _ : Fin (d + 1), Σ j, Fin (N j) ↦ x p.1 p.2.1 p.2.2))
    {R : Type} [Field R] [Algebra ℂ R] (e : Fin n → F →ₐ[ℂ] R)
    (he : Function.Injective (tensorMap e)) (t : Fin (d + 1) → Fin n → R)
    (hd : HasInterpolationSystems (k := k) A h ω x e t) : HasLocalCover ℂ S z d := by
  apply hasLocalCover_of_local_frames x hx S z A h ha e he t
  intro u m hm
  let : ∀ r, Algebra.FiniteType ℂ ((A ∘ u) r) := fun r ↦ inferInstanceAs
    (Algebra.FiniteType ℂ (A (u r)))
  obtain ⟨B, ρ, y, hB, hρ, hy⟩ := product_point e (A ∘ u) m hm
  obtain ⟨β, hβ⟩ := hc u y
  obtain ⟨φ, hφ, ht⟩ := hd u B ρ y hρ hy β hβ
  exact ⟨B.toSubring, ρ.toRingHom, hB, hρ, β, φ, hφ, ht⟩

/-- For a fixed ambient field and independent embeddings, the chart forms give the
constraints for interpolation at algebraically independent points. -/
theorem hasLocalCover_of_fixed_product [Finite L]
    (S : P → Subring F) (z : P → Fin n → F) (A : I → Subalgebra ℂ F)
    [∀ i, Algebra.FiniteType ℂ (A i)] (h : I → Fin n → F)
    (ha : ∀ p, ∀ m : Ideal (S p), m.IsMaximal → ∃ i : I,
      (∀ a ∈ A i, ∃ b : S p, b ∉ m ∧ (b : F) * a ∈ S p) ∧
        ∀ j, ∃ b : S p, b ∉ m ∧ (b : F) * (z p j - h i j) ∈ S p)
    (ω : ∀ i, L → KaehlerDifferential ℤ (A i))
    [∀ i, Algebra.FormallySmooth ℂ (A i)] [∀ i, IsFractionRing (A i) F]
    (B : Module.Basis (Fin d) ℂ (regularClosed ℂ F)) (θ : L → regularClosed ℂ F)
    (hω : ∀ i l, KaehlerDifferential.map ℂ ℂ (A i) F
      (KaehlerDifferential.map ℤ ℂ (A i) (A i) (ω i l)) = (θ l).val)
    (N : J → ℕ) (s : Set ℂ) (hs : s.Countable)
    {R : Type} [Field R] [Algebra ℂ R] (e : Fin n → F →ₐ[ℂ] R)
    (he : Function.Injective (tensorMap e))
    (hd : ∀ (k : Type) [Field k] [CharZero k] [Countable k] [IsAlgClosed k] [Algebra k ℂ],
      s ⊆ Set.range (algebraMap k ℂ) →
      ∀ (x : Fin (d + 1) → (j : J) → Fin (N j) → ℂ),
        AlgebraicIndependent k
          (fun p : Σ _ : Fin (d + 1), Σ j, Fin (N j) ↦ x p.1 p.2.1 p.2.2) →
        ∃ t, HasInterpolationSystems (k := k) A h ω x e t) :
    HasLocalCover ℂ S z d := by
  obtain ⟨v, hv, hc⟩ := basis_constraints (fun i ↦ ↥(A i)) B ω θ hω
  obtain ⟨k, hk, ha', hm⟩ := IntermediateField.small_constants (s ∪ v) (hs.union hv.countable)
  have h₁ : s ⊆ Set.range (algebraMap k ℂ) := fun a h ↦ ⟨⟨a, hm (.inl h)⟩, rfl⟩
  have h₂ : v ⊆ Set.range (algebraMap k ℂ) := fun a h ↦ ⟨⟨a, hm (.inr h)⟩, rfl⟩
  obtain ⟨X, hX⟩ := ParameterCurve.independent_points k
    (Σ _ : Fin (d + 1), Σ j, Fin (N j))
  let x (a : Fin (d + 1)) (j : J) (i : Fin (N j)) := X ⟨a, j, i⟩
  obtain ⟨t, ht⟩ := hd k h₁ x hX
  exact cover_of_constraints S z A h ha ω (hc k h₂ n) x hX e he t ht

/-- To obtain the cover it suffices to realize the interpolation systems at
independent points. The ambient field, local evaluations, and the constraint
maps on the product follow from the chart forms. -/
theorem hasLocalCover_of_product_data [Finite L]
    (S : P → Subring F) (z : P → Fin n → F) (A : I → Subalgebra ℂ F)
    [∀ i, Algebra.FiniteType ℂ (A i)] (h : I → Fin n → F)
    (ha : ∀ p, ∀ m : Ideal (S p), m.IsMaximal → ∃ i : I,
      (∀ a ∈ A i, ∃ b : S p, b ∉ m ∧ (b : F) * a ∈ S p) ∧
        ∀ j, ∃ b : S p, b ∉ m ∧ (b : F) * (z p j - h i j) ∈ S p)
    (ω : ∀ i, L → KaehlerDifferential ℤ (A i))
    [∀ i, Algebra.FormallySmooth ℂ (A i)] [∀ i, IsFractionRing (A i) F]
    (B : Module.Basis (Fin d) ℂ (regularClosed ℂ F)) (θ : L → regularClosed ℂ F)
    (hω : ∀ i l, KaehlerDifferential.map ℂ ℂ (A i) F
      (KaehlerDifferential.map ℤ ℂ (A i) (A i) (ω i l)) = (θ l).val)
    (N : J → ℕ) (s : Set ℂ) (hs : s.Countable)
    (hd : ∀ (k : Type) [Field k] [CharZero k] [Countable k] [IsAlgClosed k] [Algebra k ℂ],
      s ⊆ Set.range (algebraMap k ℂ) →
      ∀ (x : Fin (d + 1) → (j : J) → Fin (N j) → ℂ),
        AlgebraicIndependent k
          (fun p : Σ _ : Fin (d + 1), Σ j, Fin (N j) ↦ x p.1 p.2.1 p.2.2) →
        ∀ (R : Type) [Field R] [Algebra ℂ R] (e : Fin n → F →ₐ[ℂ] R),
          Function.Injective (tensorMap e) →
          ∃ t, HasInterpolationSystems (k := k) A h ω x e t) :
    HasLocalCover ℂ S z d := by
  obtain ⟨R, _, _, e, he⟩ := product_field ℂ F n
  exact hasLocalCover_of_fixed_product S z A h ha ω B θ hω N s hs e he
    (fun k _ _ _ _ _ hk x hx ↦ hd k hk x hx R e he)

end CechCube
