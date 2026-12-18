/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import AFPublic.Shared.RingTheory.Branch.AffineModel
import AFPublic.Shared.RingTheory.Branch.LocalModel
import AFPublic.Shared.RingTheory.Branch.LocalNormalization
import AFPublic.Shared.RingTheory.Derivation.ConstantModel
import AFPublic.Shared.RingTheory.NormalizationDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The logarithmic representative at a branch -/

public section

namespace Derivation

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A derivation preserving the affine normalization also preserves its
localization, by clearing a denominator that becomes a unit. -/
theorem local_velocity (δ : Derivation ℤ F F)
    (A : Subalgebra K F) (D : Subring F) (g : A →+* D)
    (hg : ∀ a, (g a : F) = a) (hc : ∀ z : D, ∃ d : A, IsUnit (g d) ∧ (d : F) * z ∈ A)
    (hδ : ∀ x ∈ A, δ x ∈ A) (z : F) (hz : z ∈ D) : δ z ∈ D := by
  have hi : A.toSubring ≤ D := fun x hx ↦
    (show (g ⟨x, hx⟩ : F) = x from hg ⟨x, hx⟩) ▸ (g ⟨x, hx⟩).property
  obtain ⟨d, hd, he⟩ := hc ⟨z, hz⟩
  have hm : (d : F) * δ z ∈ D := by
    have h := D.sub_mem (hi (hδ _ he)) (D.mul_mem hz (hi (hδ _ d.property)))
    change δ ((d : F) * z) - z * δ (d : F) ∈ D at h
    rwa [leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at h
  obtain ⟨u, hu⟩ := hd
  have heq : (((u⁻¹ : Dˣ) : D) : F) * (d : F) = 1 := by
    rw [← hg d, ← hu]
    exact congrArg Subtype.val (Units.inv_mul u)
  have := D.mul_mem (↑(u⁻¹) : D).property hm
  rwa [← mul_assoc, heq, one_mul] at this

/-- Where the chosen component of the primitive column is a unit, the
negative logarithmic derivative of its unscaled entry gives the local class. -/
theorem branch_representative (δ : Derivation ℤ F F)
    (D : Subring F) (hδ : ∀ x ∈ D, δ x ∈ D) (m : Ideal D)
    {c x : F} (hc : c ≠ 0) (hx : x ≠ 0)
    (h : ∃ z : D, (z : F) = c * x ∧ z ∉ m) :
    ∃ b ∉ m, (b : F) * (δ c / c - -(δ x / x)) ∈ D := by
  obtain ⟨z, hz, hm⟩ := h
  refine ⟨z, hm, ?_⟩
  have he : c * x * (δ c / c - -(δ x / x)) = δ (c * x) := by
    rw [leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hz, he, ← hz]
  exact hδ z z.property

open MvPolynomial in
/-- Derivations fixing the affine coordinates preserve every localized
normalization. Descend once to the constants, then clear a denominator. -/
theorem local_coefficient_velocity {σ : Type} [Finite σ] [CharZero K] [IsAlgClosed K]
    (φ : MvPolynomial σ K →+* F) (hC : ∀ a, φ (C a) = algebraMap K F a)
    (hφ : ∀ x : F, ∃ a b, φ b ≠ 0 ∧ φ b * x = φ a)
    (δ : Derivation ℤ F F) (hx : ∀ i, δ (φ (X i)) = 0)
    (d : Derivation ℤ K K) (he : ∀ x, δ (algebraMap K F x) = algebraMap K F (d x))
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] (S : Subring F)
    (hS : ∀ x, x ∈ S ↔ ∃ u ∉ P, ∃ y, φ u * x = φ y)
    (hk : ∀ x, φ x = 0 → x ∈ P) :
    ∀ x : F, IsIntegral S x → IsIntegral S (δ x) := by
  let X₀ := Set.range fun i ↦ φ (X i)
  let R := Algebra.adjoin K X₀
  obtain ⟨ft, fr, π, hs, hπ⟩ := φ.affine_model hC hφ
  have hp : RingHom.ker π ≤ P :=
    fun x h ↦ hk x ((hπ x).symm.trans (congrArg Subtype.val (RingHom.mem_ker.mp h)))
  obtain ⟨q, _, _, _, _, _⟩ := π.affine_localization hs P hp S (by simp only [hπ, hS, implies_true])
  obtain ⟨g, hg, hc⟩ := R.local_normalization S q
  obtain ⟨B, _, _, _, hd, hz, ht⟩ := exists_constant_model (fun _ : Unit ↦ δ) φ hC hφ
    (fun _ ↦ ⟨hx, d, he⟩)
  let L := IntermediateField.adjoin B X₀
  have hX : X₀ ⊆ L := IntermediateField.subset_adjoin _ _
  have htop : IntermediateField.adjoin K (L : Set F) = ⊤ :=
    top_unique (ht ▸ IntermediateField.adjoin.mono K _ _ hX)
  exact δ.local_velocity _ _ g hg hc
    (Subalgebra.normalization_derivation hd htop hX δ d he (hz ()))

end Derivation
