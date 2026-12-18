/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Derivation.LocalMovingZero

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Choose

/-! # Rows detecting parameter velocities at a vanishing section -/

public section

namespace Derivation

/-- A nonzero section vanishing at all the local points gives linear rows that recover
the parameter velocities of every derivation in the kernel of `β`. -/
theorem local_section_rows {k K V I : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] {d : ℕ} (β : Derivation k K K →ₗ[K] (Fin d → K))
    (x : I → K) (φ : V →ₗ[K] (I → K)) (A : I → Type) [∀ i, CommRing (A i)]
    [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)] [∀ i, Algebra K (A i)]
    (ρ : ∀ i, A i →ₐ[K] K) (π : ∀ i, A i) (hp : ∀ i, Irreducible (π i))
    (hπ : ∀ i, ρ i (π i) = 0) (f : ∀ i, V →ₗ[K] A i)
    (hi : ∀ i, Function.Injective (f i)) (hf : ∀ v i, φ v i = ρ i (f i v))
    (h : ∀ D : Derivation k K K, β D = 0 → ∀ v, ∃ w, ∀ i,
      ∃ (δ : Derivation ℤ (A i) (A i)) (r : A i),
        ρ i (δ (π i)) = -D (x i) ∧ f i w = δ (f i v) + r * f i v)
    (v : V) (hne : v ≠ 0) (hv : φ v = 0) :
    ∃ q : V →ₗ[K] (I → K), q v = 0 ∧
      ∀ D : Derivation k K K, β D = 0 → ∃ w, ∀ i, q w i = D (x i) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hrow (i : I) := local_moving_zero (ρ i) (π i) (hp i) (hπ i) (f i v)
    (fun hz ↦ hne (hi i (hz.trans (map_zero (f i)).symm)))
    ((hf v i).symm.trans (congrFun hv i))
  choose q hq hmove using hrow
  refine ⟨LinearMap.pi (fun i ↦ (q i).comp (f i)), ?_, ?_⟩
  · funext i
    exact hq i
  · intro D hD
    obtain ⟨w, hw⟩ := h D hD v
    refine ⟨w, fun i ↦ ?_⟩
    obtain ⟨δ, r, hδ, he⟩ := hw i
    change q i (f i w) = D (x i)
    rw [he, hmove i δ r, hδ, neg_neg]

end Derivation
