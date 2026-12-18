/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.VelocityRows
public import AFPublic.Shared.RingTheory.Derivation.LocalSectionRows
public import AFPublic.Shared.LinearAlgebra.ChartInterpolation
public import AFPublic.Shared.LinearAlgebra.CechLocalCover

/-! # Constructing local corrections using only discrete valuation rings -/

public section

namespace CechCube

open Matrix

variable {k K J : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Finite J]
  {d n : ℕ} {N : J → ℕ} {R F I P : Type} [Field R] [Field F] [Algebra K F] [Algebra K R]

/-- At each evaluation point we use a local frame for the line and a uniformizer.
The section produced by differentiating must be common to all the points. -/
@[expose] def HasLocalFrames {m : ℕ} (β : Derivation k K K →ₗ[K] (Fin d → K))
    (x : Fin m → K) (φ : (Fin m → K) →ₗ[K] (Fin m → K)) : Prop :=
  ∃ (A : Fin m → Type) (_ : ∀ i, CommRing (A i)) (_ : ∀ i, IsDomain (A i))
    (_ : ∀ i, IsDiscreteValuationRing (A i)) (_ : ∀ i, Algebra K (A i))
    (ρ : ∀ i, A i →ₐ[K] K) (π : ∀ i, A i) (f : ∀ i, (Fin m → K) →ₗ[K] A i),
    (∀ i, Irreducible (π i)) ∧ (∀ i, ρ i (π i) = 0) ∧
    (∀ i, Function.Injective (f i)) ∧ (∀ v i, φ v i = ρ i (f i v)) ∧
    ∀ D : Derivation k K K, β D = 0 → ∀ v, ∃ w, ∀ i,
      ∃ (δ : Derivation ℤ (A i) (A i)) (r : A i),
        ρ i (δ (π i)) = -D (x i) ∧ f i w = δ (f i v) + r * f i v

/-- One tuple solves all the interpolation systems over the local base ring.
Only the evaluations and first-order action on the fiber are needed. -/
theorem local_interpolation_injective {B : Type} [CommRing B]
    (ρ : B →+* K) (hρ : ∀ b : B, ρ b ≠ 0 → IsUnit b)
    (x : Fin (d + 1) → (i : J) → Fin (N i) → K)
    (hx : AlgebraicIndependent k
      (fun p : Σ _ : Fin (d + 1), Σ i, Fin (N i) ↦ x p.1 p.2.1 p.2.2))
    (β : Derivation k K K →ₗ[K] (Fin d → K))
    (φ : Fin (d + 1) → (i : J) → (Fin (N i) → K) →ₗ[K] (Fin (N i) → K))
    (h : ∀ a i, HasLocalFrames β (x a i) (φ a i)) :
    ∃ a, (∀ i, Function.Injective (φ a i)) ∧
      ∀ (M : (i : J) → Matrix (Fin (N i)) (Fin (N i)) B)
      (b : (i : J) → Fin (N i) → B), (∀ i v, (M i).map ρ *ᵥ v = φ a i v) →
        ∃ w : (i : J) → Fin (N i) → B, ∀ i, M i *ᵥ w i = b i := by
  obtain ⟨a, ha⟩ := Derivation.simultaneous_rows x hx β φ (by
    intro a i
    obtain ⟨A, _, _, _, _, e, π, f, hp, hπ, hi, hf, hd⟩ := h a i
    exact Derivation.local_section_rows β (x a i) (φ a i) A e π hp hπ f hi hf hd)
  refine ⟨a, ?_, fun M b he ↦ ?_⟩
  · intro i v w hvw
    exact sub_eq_zero.mp (ha i (v - w) (by rw [map_sub, hvw, sub_self]))
  have hw (i : J) : ∃ w, M i *ᵥ w = b i :=
    interpolate_of_specialization ρ hρ _ (fun v hv ↦ ha i v ((he i v).symm.trans hv)) _
  exact Classical.axiomOfChoice hw

/-- One tuple solves all the interpolation systems over the local base ring.
Only the evaluations and first-order action on the fiber are needed. -/
theorem local_interpolation {B : Type} [CommRing B]
    (ρ : B →+* K) (hρ : ∀ b : B, ρ b ≠ 0 → IsUnit b)
    (x : Fin (d + 1) → (i : J) → Fin (N i) → K)
    (hx : AlgebraicIndependent k
      (fun p : Σ _ : Fin (d + 1), Σ i, Fin (N i) ↦ x p.1 p.2.1 p.2.2))
    (β : Derivation k K K →ₗ[K] (Fin d → K))
    (φ : Fin (d + 1) → (i : J) → (Fin (N i) → K) →ₗ[K] (Fin (N i) → K))
    (h : ∀ a i, HasLocalFrames β (x a i) (φ a i)) :
    ∃ a, ∀ (M : (i : J) → Matrix (Fin (N i)) (Fin (N i)) B)
      (b : (i : J) → Fin (N i) → B), (∀ i v, (M i).map ρ *ᵥ v = φ a i v) →
        ∃ w : (i : J) → Fin (N i) → B, ∀ i, M i *ᵥ w i = b i := by
  obtain ⟨a, _, ha⟩ := local_interpolation_injective ρ hρ x hx β φ h
  exact ⟨a, ha⟩

/-- The product test uses only local frames at the evaluation points and a formula
for corrections on tuples where every specialized evaluation map is injective. -/
theorem hasLocalCover_of_local_frames [Finite I] [Nonempty I]
    (x : Fin (d + 1) → (i : J) → Fin (N i) → K)
    (hx : AlgebraicIndependent k
      (fun p : Σ _ : Fin (d + 1), Σ i, Fin (N i) ↦ x p.1 p.2.1 p.2.2))
    (S : P → Subring F) (u : P → Fin n → F) (A : I → Subalgebra K F) (h : I → Fin n → F)
    (ha : ∀ p, ∀ m : Ideal (S p), m.IsMaximal → ∃ i : I,
      (∀ z ∈ A i, ∃ b : S p, b ∉ m ∧ (b : F) * z ∈ S p) ∧
        ∀ j, ∃ b : S p, b ∉ m ∧ (b : F) * (u p j - h i j) ∈ S p)
    (e : Fin n → F →ₐ[K] R) (he : Function.Injective (tensorMap e))
    (t : Fin (d + 1) → Fin n → R)
    (hloc : ∀ y : Fin n → I, ∀ m : Ideal (productChart e (A ∘ y)), m.IsMaximal →
      ∃ (B : Subring R) (ρ : B →+* K),
        (∀ r : B, ∃ b : productChart e (A ∘ y), b ∉ m ∧
          (b : R) * (r : R) ∈ productChart e (A ∘ y)) ∧
        (∀ r, ρ r ≠ 0 → IsUnit r) ∧
        ∃ (β : Derivation k K K →ₗ[K] (Fin d → K))
          (φ : Fin (d + 1) → (i : J) → (Fin (N i) → K) →ₗ[K] (Fin (N i) → K)),
          (∀ a i, HasLocalFrames β (x a i) (φ a i)) ∧
          ∀ a, (∀ i, Function.Injective (φ a i)) →
            ∃ (M : (i : J) → Matrix (Fin (N i)) (Fin (N i)) B)
            (b : (i : J) → Fin (N i) → B),
            (∀ i v, (M i).map ρ *ᵥ v = φ a i v) ∧
            ∀ w : (i : J) → Fin (N i) → B, (∀ i, M i *ᵥ w i = b i) →
              ∀ j, t a j - ∑ l, e l (h (y l) j) ∈ B) :
    HasLocalCover K S u d := by
  classical
  refine ⟨I, inferInstance, inferInstance, A, h, ha, R, inferInstance, inferInstance,
    e, he, t, ?_⟩
  intro y m hm
  obtain ⟨B, ρ, hB, hρ, β, φ, hf, ht⟩ := hloc y m hm
  obtain ⟨a, hi, ha'⟩ := local_interpolation_injective ρ hρ x hx β φ hf
  obtain ⟨M, b, heval, hc⟩ := ht a hi
  obtain ⟨w, hw⟩ := ha' M b heval
  exact ⟨a, fun j ↦ hB ⟨_, hc w hw j⟩⟩

end CechCube
