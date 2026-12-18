/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RingTheory.Branch.MarkedSpread
import Mathlib.Tactic.Choose

/-! # A single finite smooth cover carrying all the marked directions -/

public section

namespace MvPolynomial

open ParameterCurve

variable {K F I : Type} [Field K] [Field F] [Algebra K F]

/-- Every direction has one generic pair of frames on its parameter curve.
The same branch cover and the same column generator on each open work for
all those directions. -/
theorem simultaneous_marked_cover {σ k P : Type} [Fintype I] [Finite σ] [Field k] [CharZero k]
    [CharZero K]
    [IsAlgClosed K] [Algebra k K] [Algebra k F] [IsScalarTower k K F] [Nonempty P]
    (f : MvPolynomial σ K) (hf : f ≠ 0)
    (φ : MvPolynomial σ K →+* F) (hC : ∀ a, φ (C a) = algebraMap K F a)
    (hker : ∀ a, φ a = 0 ↔ f ∣ a) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (S : P → Subring F)
    (hS : ∀ p, ∃ J : Ideal (MvPolynomial σ K), J.IsPrime ∧ J.height ≤ 2 ∧ f ∈ J ∧
      ∀ x, x ∈ S p ↔ ∃ u ∉ J, ∃ y, φ u * x = φ y)
    (w : I → F) (c : P → F)
    (hc : ∀ p, c p ≠ 0 ∧ (∀ i, IsIntegral (S p) (c p * w i)) ∧
      ∃ r : I → F, (∀ i, IsIntegral (S p) (r i)) ∧ ∑ i, r i * (c p * w i) = 1)
    (L : IntermediateField k F) (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤)
    (hX : Set.range (fun i ↦ φ (X i)) ⊆ L)
    {n : ℕ} (δ : Fin n → Derivation ℤ F F) (b : Fin n → Derivation ℤ K K)
    (hz : ∀ j, ∀ x ∈ L, δ j x = 0)
    (he : ∀ j x, δ j (algebraMap K F x) = algebraMap K F (b j x))
    {H : Type} [Finite H] (x : H → K) (Z : H → Derivation ℤ F F)
    (h : ∀ i, HasMarkedDirection L (x i) w (Z i)) :
    let D := fun p ↦ (integralClosure (S p) F).toSubring
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (B : J → Subalgebra K F) (l : J → I),
      (∀ j, Algebra.FiniteType K (B j)) ∧ (∀ j, Algebra.FormallySmooth K (B j)) ∧
      (∀ j, IsFractionRing (B j) F) ∧ (∀ j, w (l j) ≠ 0) ∧
      (∀ i, ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E)
        (_ : IsScalarTower K F E) (M : MarkedFrames K w (Z i) E),
          M.Normalized ∧ ∀ j, M.Good (l j) (B j)) ∧
      ∀ p, ∀ m : Ideal (D p), m.IsMaximal → ∃ j : J,
        (∀ z ∈ B j, ∃ a : D p, a ∉ m ∧ (a : F) * z ∈ D p) ∧
        ∀ i, ∃ a : D p, a ∉ m ∧
          (a : F) * (δ i (c p) / c p - -(δ i (w (l j)) / w (l j))) ∈ D p := by
  classical
  intro D
  obtain ⟨_, _, _⟩ := φ.affine_model hC hφ
  choose E _ _ _ _ M hn hm using fun i ↦ (h i).marked_frames hd ht hX
  let Good (l : I) (B : Subalgebra K F) := ∀ i, (M i).Good l B
  obtain ⟨J, hJ, hne, B, l, ft, sm, fr, good, hl, hcov⟩ :=
    branch_cover f hf φ hC hker hφ S hS w c hc L hd ht hX δ b hz he Good
      (fun q _ l hl hr V hv hV hi ↦
        Subalgebra.Spreads.all fun i ↦ hm i q l hl hr V hv hV hi)
  exact ⟨J, hJ, hne, B, l, ft, sm, fr, hl, fun i ↦
    ⟨E i, inferInstance, inferInstance, inferInstance, inferInstance, M i, hn i,
      fun j ↦ good j i⟩, hcov⟩

/-- The moving-point version follows by applying normalization on each curve. -/
theorem simultaneous_cover {σ k P : Type} [Fintype I] [Finite σ] [Field k] [CharZero k] [CharZero K]
    [IsAlgClosed K] [Algebra k K] [Algebra k F] [IsScalarTower k K F] [Nonempty P]
    (f : MvPolynomial σ K) (hf : f ≠ 0)
    (φ : MvPolynomial σ K →+* F) (hC : ∀ a, φ (C a) = algebraMap K F a)
    (hker : ∀ a, φ a = 0 ↔ f ∣ a) (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (S : P → Subring F)
    (hS : ∀ p, ∃ J : Ideal (MvPolynomial σ K), J.IsPrime ∧ J.height ≤ 2 ∧ f ∈ J ∧
      ∀ x, x ∈ S p ↔ ∃ u ∉ J, ∃ y, φ u * x = φ y)
    (w : I → F) (c : P → F)
    (hc : ∀ p, c p ≠ 0 ∧ (∀ i, IsIntegral (S p) (c p * w i)) ∧
      ∃ r : I → F, (∀ i, IsIntegral (S p) (r i)) ∧ ∑ i, r i * (c p * w i) = 1)
    (L : IntermediateField k F) (hd : L.LinearDisjoint K)
    (ht : IntermediateField.adjoin K (L : Set F) = ⊤)
    (hX : Set.range (fun i ↦ φ (X i)) ⊆ L)
    {n : ℕ} (δ : Fin n → Derivation ℤ F F) (b : Fin n → Derivation ℤ K K)
    (hz : ∀ j, ∀ x ∈ L, δ j x = 0)
    (he : ∀ j x, δ j (algebraMap K F x) = algebraMap K F (b j x))
    {H : Type} [Finite H] (x : H → K) (Z : H → Derivation ℤ F F)
    (h : ∀ i, HasMarkedDirection L (x i) w (Z i)) :
    let D := fun p ↦ (integralClosure (S p) F).toSubring
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (B : J → Subalgebra K F) (l : J → I),
      (∀ j, Algebra.FiniteType K (B j)) ∧ (∀ j, Algebra.FormallySmooth K (B j)) ∧
      (∀ j, IsFractionRing (B j) F) ∧ (∀ j, w (l j) ≠ 0) ∧
      (∀ i, ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra F E)
        (_ : IsScalarTower K F E) (M : MovingFrames K w (Z i) E), ∀ j, M.Good (l j) (B j)) ∧
      ∀ p, ∀ m : Ideal (D p), m.IsMaximal → ∃ j : J,
        (∀ z ∈ B j, ∃ a : D p, a ∉ m ∧ (a : F) * z ∈ D p) ∧
        ∀ i, ∃ a : D p, a ∉ m ∧
          (a : F) * (δ i (c p) / c p - -(δ i (w (l j)) / w (l j))) ∈ D p := by
  obtain ⟨J, _, _, B, l, ft, sm, fr, hl, hM, ha⟩ :=
    simultaneous_marked_cover f hf φ hC hker hφ S hS w c hc L hd ht hX δ b hz he x Z h
  refine ⟨J, inferInstance, inferInstance, B, l, ft, sm, fr, hl, fun i ↦ ?_, ha⟩
  obtain ⟨E, _, _, _, _, M, hn, hgood⟩ := hM i
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, M.withPoints hn.points,
    hgood⟩

end MvPolynomial
