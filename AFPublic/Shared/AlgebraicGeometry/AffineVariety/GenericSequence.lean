/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import AFPublic.Shared.AlgebraicGeometry.AffineVariety.AffineZariski
public import Mathlib.Topology.KrullDimension

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Dimension upper bound for affine Zariski space

## Main declarations

* `AlgebraicGeometry.topologicalKrullDim_affineZariski_le`: affine dimension is bounded
  by the number of coordinates, over any field.

Adapted from PaperLib `PaperLib/AlgebraicGeometry/Variety/GenericSequence.lean`, commit
`73c76b4` (google-deepmind/formal-papers, Apache-2.0); changes: imports rewritten;
retained only the dimension upper bound, omitting generic sequences, countable-subfield
and unbounded-height arguments, Noetherianity, and witnesses. This is part of the affine
layer for the companion's §prelim and DW Theorems 2.7 and 2.19 (arXiv v2).
-/

public section

open Set Topology TopologicalSpace

namespace AlgebraicGeometry

variable {K σ : Type*} [Field K]

/-- For a finite coordinate type `σ`, the topological Krull dimension of `affineZariskiTopology K σ`
is at most `Nat.card σ`. -/
theorem topologicalKrullDim_affineZariski_le [Finite σ] :
    @topologicalKrullDim (σ → K) (affineZariskiTopology K σ) ≤ (Nat.card σ : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let emb : IrreducibleCloseds (σ → K) → (PrimeSpectrum (MvPolynomial σ K))ᵒᵈ :=
    fun Z ↦ OrderDual.toDual ⟨MvPolynomial.vanishingIdeal K (Z : Set (σ → K)),
      isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 Z.isIrreducible⟩
  have hemb : StrictMono emb := by
    intro Z₁ Z₂ hlt
    change (⟨MvPolynomial.vanishingIdeal K (Z₂ : Set (σ → K)), _⟩ :
        PrimeSpectrum (MvPolynomial σ K)) <
      ⟨MvPolynomial.vanishingIdeal K (Z₁ : Set (σ → K)), _⟩
    change MvPolynomial.vanishingIdeal K (Z₂ : Set (σ → K)) <
      MvPolynomial.vanishingIdeal K (Z₁ : Set (σ → K))
    refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hlt.le) fun heq ↦ hlt.ne ?_
    apply IrreducibleCloseds.ext
    have h1 : MvPolynomial.zariskiClosure K (Z₁ : Set (σ → K)) = (Z₁ : Set (σ → K)) :=
      isClosed_affineZariski_iff_zariskiClosure.1 Z₁.isClosed
    have h2 : MvPolynomial.zariskiClosure K (Z₂ : Set (σ → K)) = (Z₂ : Set (σ → K)) :=
      isClosed_affineZariski_iff_zariskiClosure.1 Z₂.isClosed
    rw [← h1, ← h2, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply, heq]
  have hle : topologicalKrullDim (σ → K) ≤ ringKrullDim (MvPolynomial σ K) := by
    rw [topologicalKrullDim]
    calc
      Order.krullDim (IrreducibleCloseds (σ → K))
          ≤ Order.krullDim (PrimeSpectrum (MvPolynomial σ K))ᵒᵈ :=
        Order.krullDim_le_of_strictMono emb hemb
      _ = Order.krullDim (PrimeSpectrum (MvPolynomial σ K)) := Order.krullDim_orderDual
      _ = ringKrullDim (MvPolynomial σ K) := rfl
  refine hle.trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field K,
    zero_add]

end AlgebraicGeometry
