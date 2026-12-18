/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedHomInvariants
import AFPublic.Shared.RepresentationTheory.Quiver.Spanning.MixedContractions
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharZero.Infinite

/-!
# Reducing the exact mixed FFT to its two volume-orbit polynomial families

## Main declarations

* `volumeTensorDegree_cases`: arithmetic transport to one of the two canonical arities.
* `mixedTensorFFTInput_of_volume_images`: the conditional reduction for the exact frozen input.

The hypotheses are explicit polynomial-span memberships for the concrete volume maps.
They are remaining coordinate identities, not postulated external results. No witness
of `MixedTensorFFTInput` is claimed without proofs of those two hypotheses.

Worksheet A3 in issue144-7594089647.md and issue144-7597811277.md.
Reference: Schofield--Van den Bergh, arXiv:math/9907174v1, Section 2.
-/

public section

noncomputable section

namespace Quiver.RepSpace.Spanning

open scoped TensorProduct

/-- Integer central balance places the arities in one of the two canonical volume degrees. -/
theorem volumeTensorDegree_cases {n p q : ℕ} (h : (n : ℤ) ∣ (p : ℤ) - (q : ℤ)) :
    (∃ m : ℕ, p = volumeTensorDegree n q m) ∨
      ∃ m : ℕ, q = volumeTensorDegree n p m := by
  obtain ⟨z, hz⟩ := h
  by_cases hz0 : 0 ≤ z
  · left
    refine ⟨z.toNat, ?_⟩
    rw [volumeTensorDegree_eq]
    have he : (p : ℤ) = (q : ℤ) + (n : ℤ) * (z.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hz0]
      lia
    exact_mod_cast he
  · right
    refine ⟨(-z).toNat, ?_⟩
    rw [volumeTensorDegree_eq]
    have hz0' : 0 ≤ -z := by lia
    have he : (q : ℤ) = (p : ℤ) + (n : ℤ) * ((-z).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hz0', mul_neg]
      lia
    exact_mod_cast he

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- The exact frozen FFT follows once the two concrete volume-orbit families are
identified with the contraction span. This is a conditional reduction, not an FFT witness. -/
theorem mixedTensorFFTInput_of_volume_images
    (hpos : ∀ (n : ℕ), 0 < n → ∀ (q m : ℕ)
      (σ : Equiv.Perm (Fin (volumeTensorDegree n q m))),
      homMixedPolynomial k n (volumeTensorDegree n q m) q
        ((TauCeti.permTensorAction k n (volumeTensorDegree n q m) σ).comp
          (repeatedVolumeInsertion k n q m)) ∈
        mixedContractionSpan (k := k) n (volumeTensorDegree n q m) q)
    (hneg : ∀ (n : ℕ), 0 < n → ∀ (p m : ℕ)
      (σ : Equiv.Perm (Fin (volumeTensorDegree n p m))),
      homMixedPolynomial k n p (volumeTensorDegree n p m)
        ((repeatedVolumeContraction k n p m).comp
          (TauCeti.permTensorAction k n (volumeTensorDegree n p m) σ)) ∈
        mixedContractionSpan (k := k) n p (volumeTensorDegree n p m)) :
    MixedTensorFFTInput k := by
  apply (mixedTensorFFTInput_iff_spanning (k := k)).mpr
  intro n hn p q P hP
  obtain ⟨hf, hd⟩ := hP
  by_cases h0 : P = 0
  · subst P
    exact Submodule.zero_mem _
  have hb := mixedInvariant_degree_balance k n p q hn hf hd h0
  obtain (⟨m, hp⟩ | ⟨m, hq⟩) := volumeTensorDegree_cases hb
  · subst p
    have hs : P ∈ mixedInvariantSpace n (volumeTensorDegree n q m) q ⊓
        MvPolynomial.weightedHomogeneousSubmodule k mixedSlotWeight
          (squarefreeExponent (Fin (volumeTensorDegree n q m) ⊕ Fin q)) := ⟨hf, hd⟩
    rw [mixedInvariant_eq_span_volume_insertions k n q hn m] at hs
    apply Submodule.span_le.mpr _ hs
    rintro _ ⟨σ, rfl⟩
    exact hpos n hn q m σ
  · subst q
    have hs : P ∈ mixedInvariantSpace n p (volumeTensorDegree n p m) ⊓
        MvPolynomial.weightedHomogeneousSubmodule k mixedSlotWeight
          (squarefreeExponent (Fin p ⊕ Fin (volumeTensorDegree n p m))) := ⟨hf, hd⟩
    rw [mixedInvariant_eq_span_volume_contractions k n p hn m] at hs
    apply Submodule.span_le.mpr _ hs
    rintro _ ⟨σ, rfl⟩
    exact hneg n hn p m σ

end Quiver.RepSpace.Spanning
